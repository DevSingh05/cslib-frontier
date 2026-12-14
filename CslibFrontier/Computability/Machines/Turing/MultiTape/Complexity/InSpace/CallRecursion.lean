/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.FrameRecursion

/-!
# Recursion with linear scratch space

A recursion in which the body works in space linear in what it reads: the frame in control, the
waiting frames and the shared state, and the logarithm of the length of the input. Then only the
frames that wait are charged along a chain of calls. The scratch space is charged once, with a
constant that depends on neither the depth nor the number of calls.

## Main definitions

* `Turing.MultiTapeTM.Calls`: the runs of a body, with the length of the saved frames.

## Main results

* `Turing.MultiTapeTM.ComputableInSpace.recWithCalls`: the value and the final state of a recursion
  with linear scratch space.
* `Turing.MultiTapeTM.Calls.map_of_return_remaining`: a translated run, in which a return may be
  replaced by a run that uses the whole budget remaining at its point.
-/

public section

namespace Turing.MultiTapeTM

open ComputableInSpace CallStack

variable {α φ β σ : Type}

/-- Above the waiting frames `l`, control with the frame, returned value and state `c` returns
`r`. The control frames and states have length at most `W`, the frames waiting above `l` cost
at most `n`, and every return satisfies `AnswerOk`. -/
inductive Calls (body : (((φ × Option β) × List φ) × σ) × α → ((φ × φ) ⊕ β) × σ)
    (encF : φ ↪ List Bool) (encS : σ ↪ List Bool) (a : α) (W : ℕ) :
    List φ → (φ × Option β) × σ → ℕ → β × σ → (AnswerOk : β → Prop := fun _ => True) → Prop
  /-- The body returns an admitted value. -/
  | ret {l : List φ} {c : φ × Option β} {s s' : σ} {v : β} {n : ℕ} {AnswerOk : β → Prop}
      (hbody : body (((c, l), s), a) = (.inr v, s'))
      (hf : (encF c.1).length ≤ W) (hs : (encS s).length ≤ W)
      (hv : AnswerOk v := by trivial) :
      Calls body encF encS a W l (c, s) n (v, s') AnswerOk
  /-- The body calls `child`, and `saved` resumes with its value. -/
  | call {l : List φ} {c : φ × Option β} {s s' : σ} {saved child : φ} {n n₁ n₂ : ℕ}
      {r₁ r₂ : β × σ} {AnswerOk : β → Prop} :
    body (((c, l), s), a) = (.inl (saved, child), s') → (encF c.1).length ≤ W →
    (encS s).length ≤ W → Calls body encF encS a W (saved :: l) ((child, none), s') n₁ r₁ AnswerOk →
    Calls body encF encS a W l ((saved, some r₁.1), r₁.2) n₂ r₂ AnswerOk →
    (encF saved).length + 1 + n₁ ≤ n → n₂ ≤ n →
    Calls body encF encS a W l (c, s) n r₂ AnswerOk

namespace Calls

variable {body : (((φ × Option β) × List φ) × σ) × α → ((φ × φ) ⊕ β) × σ}
  {encF : φ ↪ List Bool} {encB : β ↪ List Bool} {encS : σ ↪ List Bool} {a : α} {W : ℕ}
  {l : List φ} {c : (φ × Option β) × σ} {n : ℕ} {r : β × σ} {AnswerOk : β → Prop}

/-- The final result is admitted by the same predicate as the child returns. -/
theorem answer_ok (h : Calls body encF encS a W l c n r AnswerOk) : AnswerOk r.1 := by
  induction h with
  | ret _ _ _ hv => exact hv
  | call _ _ _ _ _ _ _ _ ih => exact ih

/-- Increasing the waiting-frame budget preserves a certified call. -/
theorem weaken_budget (h : Calls body encF encS a W l c n r AnswerOk) {n' : ℕ} (hn : n ≤ n') :
    Calls body encF encS a W l c n' r AnswerOk := by
  cases h with
  | ret hbody hf hs hv => exact .ret hbody hf hs hv
  | call hb hf hs hchild hnext h₁ h₂ =>
    exact .call hb hf hs hchild hnext (h₁.trans hn) (h₂.trans hn)

/-- Translate a controller's current frame and its resumptions, with a different
translation for the calls it makes. The caller supplies the translated runs of
its immediate children. -/
theorem map_root_frame {φ' β' σ' : Type}
    {body' : (((φ' × Option β') × List φ') × σ') × α → ((φ' × φ') ⊕ β') × σ'}
    {encF' : φ' ↪ List Bool} {encS' : σ' ↪ List Bool} {W' D : ℕ}
    (root child : φ → φ') (answer : β → β') (state : σ → σ')
    (waiting : List φ') (Active : φ → Prop) {AnswerOk' : β' → Prop}
    (step : ∀ (c : φ × Option β) s, Active c.1 →
      body' ((((root c.1, c.2.map answer), waiting), state s), a) =
        (body (((c, l), s), a)).map (Sum.map (Prod.map root child) answer) state)
    (resume : ∀ {c s saved sub s'}, Active c.1 →
      body (((c, l), s), a) = (.inl (saved, sub), s') → Active saved)
    (execute : ∀ {c s saved sub s' fuel out}, Active c.1 →
      body (((c, l), s), a) = (.inl (saved, sub), s') →
      Calls body encF encS a W (saved :: l) ((sub, none), s') fuel out AnswerOk →
      Calls body' encF' encS' a W' (root saved :: waiting) ((child sub, none), state s')
        (D * fuel) (out.map answer state) AnswerOk')
    (size : ∀ f, Active f → (encF' (root f)).length + 1 ≤ D * ((encF f).length + 1))
    (width : D * (W + 1) ≤ W')
    (stateWidth : ∀ s, (encS s).length ≤ W → (encS' (state s)).length ≤ W')
    (valid : ∀ b, AnswerOk b → AnswerOk' (answer b))
    (run : Calls body encF encS a W l c n r AnswerOk) (active : Active c.1.1) :
    Calls body' encF' encS' a W' waiting ((root c.1.1, c.1.2.map answer), state c.2)
      (D * n) (r.map answer state) AnswerOk' := by
  have fits (f : φ) (ok : Active f) (small : (encF f).length ≤ W) :
      (encF' (root f)).length ≤ W' :=
    (Nat.le_succ _).trans ((size f ok).trans ((Nat.mul_le_mul_left _ (Nat.succ_le_succ small)).trans
      width))
  induction run with
  | ret hb hf hs hv =>
    exact .ret ((step _ _ active).trans (congrArg
      (fun r => r.map (Sum.map (Prod.map root child) answer) state) hb))
      (fits _ active hf) (stateWidth _ hs) (valid _ hv)
  | @call l c s s' saved sub n n₁ n₂ r₁ r₂ ok hb hf hs hsub hrest h₁ h₂ ihSub ihRest =>
    have savedActive := resume active hb
    have paid : (encF' (root saved)).length + 1 + D * n₁ ≤ D * n := by
      calc
        _ ≤ D * ((encF saved).length + 1) + D * n₁ :=
          Nat.add_le_add_right (size saved savedActive) _
        _ = D * ((encF saved).length + 1 + n₁) := (Nat.mul_add ..).symm
        _ ≤ D * n := Nat.mul_le_mul_left _ h₁
    refine .call ((step c s active).trans (congrArg
      (fun r => r.map (Sum.map (Prod.map root child) answer) state) hb))
      (fits _ active hf) (stateWidth _ hs) (execute active hb hsub) ?_ paid
      (Nat.mul_le_mul_left _ h₂)
    exact ihRest step resume execute valid savedActive

/-- Translate a run while allowing the target to implement a source return by a
subroutine that receives the remaining budget. Above the waiting frames `l`, the translated run
has the budget `D * (N - cost encF l) + H`: the frames that wait above the start are charged from
`N`, and a replacement at a return above the waiting frames `l` may use all of
`D * (N - cost encF l) + H`, not only `H`. -/
theorem map_of_return_remaining {φ' β' σ' : Type}
    {body' : (((φ' × Option β') × List φ') × σ') × α → ((φ' × φ') ⊕ β') × σ'}
    {encF' : φ' ↪ List Bool} {encS' : σ' ↪ List Bool} {W' D H N : ℕ}
    (frame : φ → φ') (answer : β → β') (state : σ → σ')
    (Related : List φ → List φ' → Prop)
    (hpush : ∀ {l l' c s saved child s'}, Related l l' →
      body (((c, l), s), a) = (.inl (saved, child), s') →
      Related (saved :: l) (frame saved :: l'))
    {AnswerOk' : β' → Prop}
    (hret : ∀ {l l' c s v s'}, Related l l' → body (((c, l), s), a) = (.inr v, s') →
      (encF c.1).length ≤ W → (encS s).length ≤ W → AnswerOk v → cost encF l ≤ N →
      Calls body' encF' encS' a W' l' ((frame c.1, c.2.map answer), state s)
        (D * (N - cost encF l) + H) (answer v, state s') AnswerOk')
    (hcall : ∀ {l l' c s saved child s'}, Related l l' →
      body (((c, l), s), a) = (.inl (saved, child), s') →
      body' ((((frame c.1, c.2.map answer), l'), state s), a) =
        (.inl (frame saved, frame child), state s'))
    (hsize : ∀ f, (encF' (frame f)).length + 1 ≤ D * ((encF f).length + 1))
    (hW : D * (W + 1) ≤ W')
    (hstate : ∀ s, (encS s).length ≤ W → (encS' (state s)).length ≤ W')
    (h : Calls body encF encS a W l c n r AnswerOk) (hn : cost encF l + n ≤ N)
    {tail : List φ'} (htail : Related l tail) :
    Calls body' encF' encS' a W' tail
      (c.map (Prod.map frame (Option.map answer)) state) (D * (N - cost encF l) + H)
      (r.map answer state) AnswerOk' := by
  have fits (f : φ) (hf : (encF f).length ≤ W) : (encF' (frame f)).length ≤ W' :=
    (Nat.le_succ _).trans ((hsize f).trans ((Nat.mul_le_mul_left _
      (Nat.succ_le_succ hf)).trans hW))
  induction h generalizing tail with
  | ret hb hf hs hv => exact hret htail hb hf hs hv (by omega)
  | @call l c s s' saved child n n₁ n₂ r₁ r₂ ok hb hf hs _ _ hn₁ hn₂ ih₁ ih₂ =>
    have hpush' := hpush htail hb
    have hcost : cost encF (saved :: l) = (encF saved).length + 1 + cost encF l :=
      cost_cons encF saved l
    refine .call (hcall htail hb) (fits _ hf) (hstate _ hs)
      (ih₁ hret (by omega) hpush') (ih₂ hret (by omega) htail) ?_ le_rfl
    have hsaved := hsize saved
    have split : N - cost encF l = ((encF saved).length + 1) + (N - cost encF (saved :: l)) := by
      omega
    rw [split, Nat.mul_add]
    have := Nat.mul_le_mul_left D (Nat.le_refl ((encF saved).length + 1))
    omega

/-- Translate a run while allowing the target to implement a source return by a
subroutine. The return budget is shared by every branch, since those calls occur
at the ends of the translated paths and their frames do not overlap one another. -/
theorem map_of_return {φ' β' σ' : Type}
    {body' : (((φ' × Option β') × List φ') × σ') × α → ((φ' × φ') ⊕ β') × σ'}
    {encF' : φ' ↪ List Bool} {encS' : σ' ↪ List Bool} {W' D H : ℕ}
    (frame : φ → φ') (answer : β → β') (state : σ → σ')
    (Related : List φ → List φ' → Prop)
    (hpush : ∀ {l l' c s saved child s'}, Related l l' →
      body (((c, l), s), a) = (.inl (saved, child), s') →
      Related (saved :: l) (frame saved :: l'))
    {AnswerOk' : β' → Prop}
    (hret : ∀ {l l' c s v s'}, Related l l' → body (((c, l), s), a) = (.inr v, s') →
      (encF c.1).length ≤ W → (encS s).length ≤ W → AnswerOk v →
      Calls body' encF' encS' a W' l' ((frame c.1, c.2.map answer), state s)
        H (answer v, state s') AnswerOk')
    (hcall : ∀ {l l' c s saved child s'}, Related l l' →
      body (((c, l), s), a) = (.inl (saved, child), s') →
      body' ((((frame c.1, c.2.map answer), l'), state s), a) =
        (.inl (frame saved, frame child), state s'))
    (hsize : ∀ f, (encF' (frame f)).length + 1 ≤ D * ((encF f).length + 1))
    (hW : D * (W + 1) ≤ W')
    (hstate : ∀ s, (encS s).length ≤ W → (encS' (state s)).length ≤ W')
    (h : Calls body encF encS a W l c n r AnswerOk)
    {tail : List φ'} (htail : Related l tail) :
    Calls body' encF' encS' a W' tail
      (c.map (Prod.map frame (Option.map answer)) state) (D * n + H)
      (r.map answer state) AnswerOk' := by
  have h := h.map_of_return_remaining (N := cost encF l + n) frame answer state Related hpush
    (fun rel hb hf hs hv _ => (hret rel hb hf hs hv).weaken_budget (Nat.le_add_left _ _))
    hcall hsize hW hstate le_rfl htail
  rwa [Nat.add_sub_cancel_left] at h

/-- Lift a call run through consistent translations of frames, answers, and state.
The waiting stacks may use different representations if pushing translated frames
preserves their relation at each request that actually saves it. A uniform factor bounds the
cost of each translated frame including its delimiter. -/
theorem map_of_call {φ' β' σ' : Type}
    {body' : (((φ' × Option β') × List φ') × σ') × α → ((φ' × φ') ⊕ β') × σ'}
    {encF' : φ' ↪ List Bool} {encS' : σ' ↪ List Bool} {W' D : ℕ}
    (frame : φ → φ') (answer : β → β') (state : σ → σ')
    (Related : List φ → List φ' → Prop)
    (hpush : ∀ {l l' c s saved child s'}, Related l l' →
      body (((c, l), s), a) = (.inl (saved, child), s') →
      Related (saved :: l) (frame saved :: l'))
    (hstep : ∀ {l l'}, Related l l' → ∀ (c : φ × Option β) s,
      body' ((((frame c.1, c.2.map answer), l'), state s), a) =
        (body (((c, l), s), a)).map (Sum.map (Prod.map frame frame) answer) state)
    (hsize : ∀ f, (encF' (frame f)).length + 1 ≤ D * ((encF f).length + 1))
    (hW : D * (W + 1) ≤ W')
    (hstate : ∀ s, (encS s).length ≤ W → (encS' (state s)).length ≤ W')
    {AnswerOk' : β' → Prop} (hanswer : ∀ b, AnswerOk b → AnswerOk' (answer b))
    (h : Calls body encF encS a W l c n r AnswerOk)
    {tail : List φ'} (htail : Related l tail) :
    Calls body' encF' encS' a W' tail
      (c.map (Prod.map frame (Option.map answer)) state) (D * n)
      (r.map answer state) AnswerOk' := by
  have fits (f : φ) (hf : (encF f).length ≤ W) : (encF' (frame f)).length ≤ W' :=
    (Nat.le_succ _).trans ((hsize f).trans ((Nat.mul_le_mul_left _
      (Nat.succ_le_succ hf)).trans hW))
  have lift := map_of_return (H := 0) frame answer state Related hpush
    (fun {_ _ c s _ _} rel hb hf hs hv => by
      exact .ret ((hstep rel c s).trans (congrArg
        (fun r => r.map (Sum.map (Prod.map frame frame) answer) state) hb))
        (fits _ hf) (hstate _ hs) (hanswer _ hv))
    (fun {_ _ c s _ _ _} rel hb => by rw [hstep rel c s, hb]; rfl)
    hsize hW hstate h htail
  simpa only [Nat.add_zero] using lift

/-- Lift a call run through consistent translations of frames, answers, and state.
The waiting stacks may use different representations if pushing translated frames
preserves their relation. A uniform factor bounds the cost of each translated frame
including its delimiter. -/
theorem map {φ' β' σ' : Type}
    {body' : (((φ' × Option β') × List φ') × σ') × α → ((φ' × φ') ⊕ β') × σ'}
    {encF' : φ' ↪ List Bool} {encS' : σ' ↪ List Bool} {W' D : ℕ}
    (frame : φ → φ') (answer : β → β') (state : σ → σ')
    (Related : List φ → List φ' → Prop)
    (hpush : ∀ {l l'}, Related l l' → ∀ f, Related (f :: l) (frame f :: l'))
    (hstep : ∀ {l l'}, Related l l' → ∀ (c : φ × Option β) s,
      body' ((((frame c.1, c.2.map answer), l'), state s), a) =
        (body (((c, l), s), a)).map (Sum.map (Prod.map frame frame) answer) state)
    (hsize : ∀ f, (encF' (frame f)).length + 1 ≤ D * ((encF f).length + 1))
    (hW : D * (W + 1) ≤ W')
    (hstate : ∀ s, (encS s).length ≤ W → (encS' (state s)).length ≤ W')
    {AnswerOk' : β' → Prop} (hanswer : ∀ b, AnswerOk b → AnswerOk' (answer b))
    (h : Calls body encF encS a W l c n r AnswerOk)
    {tail : List φ'} (htail : Related l tail) :
    Calls body' encF' encS' a W' tail
      (c.map (Prod.map frame (Option.map answer)) state) (D * n)
      (r.map answer state) AnswerOk' :=
  h.map_of_call frame answer state Related (fun related _ => hpush related _)
    hstep hsize hW hstate hanswer htail

private theorem runs {A : ℕ} {T : (((φ × Option β) × List φ) × σ) × α → ℕ} {b N : ℕ}
    (hT : ∀ q, T (q, a) = (encPair (encPair (encPair encF (encOption encB)) (encList encF))
      encS q).length + A) (hb : ∀ v, AnswerOk v → (encB v).length ≤ b)
    (h : Calls body encF encS a W l c n r AnswerOk) (hc : ∀ v ∈ c.1.2, AnswerOk v)
    (hN : cost encF l + n ≤ N) :
    Runs body T encF a l c (n + (20 * W + 20 * b + 20 * N + A + 40)) r := by
  have hfit {l : List φ} {f : φ} {o : Option β} {s : σ} {n : ℕ} {ok : β → Prop}
      (bound : ∀ v, ok v → (encB v).length ≤ b) (hf : (encF f).length ≤ W)
      (hs : (encS s).length ≤ W) (ho : ∀ v ∈ o, ok v) (hl : cost encF l + n ≤ N) :
      T ((((f, o), l), s), a) ≤ n + (20 * W + 20 * b + 20 * N + A + 40) + cost encF l := by
    have hl' := CallStack.length_encList_le encF l
    have hb' : (encOption encB o).length ≤ b + 1 := by
      rcases o with _ | v
      · simp
      · simpa using bound v (ho v (by simp))
    rw [hT]
    simp only [length_encPair]
    omega
  induction h with
  | ret hbody hf hs _ => exact .ret hbody (hfit hb hf hs hc hN)
  | @call l c s s' saved child n n₁ n₂ r₁ r₂ ok hbody hf hs hchild _ hn₁ hn₂ ih₁ ih₂ =>
    have hnone : ∀ v ∈ (none : Option β), ok v := by simp
    have hsome : ∀ v ∈ some r₁.1, ok v := by simpa using hchild.answer_ok
    exact .call hbody (hfit hb hf hs hc hN)
      (ih₁ hb hnone (by rw [cost_cons]; omega)) (ih₂ hb hsome (by omega)) (by omega) (by omega)

end Calls

namespace ComputableInSpace

variable {encA : α ↪ List Bool} {encF : φ ↪ List Bool} {encB : β ↪ List Bool}
  {encS : σ ↪ List Bool}

/-- **Recursion with linear scratch space.** The body takes a frame, the value that a call has just
returned to it, if any, the waiting frames, the innermost first, the shared state and the input.
It is computable in space linear in those registers and logarithmic in the input. On input `a`,
the run uses control frames and states of length at most `W a` and waiting frames of cost at most
`B a`. Only the answers admitted by the run predicate need an encoding bound `b a`. -/
theorem recWithCalls {body : (((φ × Option β) × List φ) × σ) × α → ((φ × φ) ⊕ β) × σ}
    {init : α → φ × σ} {f : α → β × σ} {S W B b : α → ℕ} {AnswerOk : α → β → Prop}
    (hinit : ComputableInSpace init encA (encPair encF encS) S)
    (hbody : ComputableInSpace body
      (encPair (encPair (encPair (encPair encF (encOption encB)) (encList encF)) encS) encA)
      (encPair (encSum (encPair encF encF) encB) encS) fun p =>
        (encPair (encPair (encPair encF (encOption encB)) (encList encF)) encS p.1).length +
          Nat.log2 (encA p.2).length)
    (hb : ∀ a v, AnswerOk a v → (encB v).length ≤ b a)
    (h : ∀ a, Calls body encF encS a (W a) [] (((init a).1, none), (init a).2) (B a) (f a)
      (AnswerOk a)) :
    ComputableInSpace f encA (encPair encB encS)
      fun a => S a + W a + B a + b a + Nat.log2 (encA a).length := by
  refine (recWithRuns hinit hbody fun a => (h a).runs (A := Nat.log2 (encA a).length)
    (fun _ => rfl) (hb a) (by simp) (N := B a) (by simp)).weaken ⟨100, fun a => ?_⟩
  dsimp only
  omega

end ComputableInSpace

end Turing.MultiTapeTM
