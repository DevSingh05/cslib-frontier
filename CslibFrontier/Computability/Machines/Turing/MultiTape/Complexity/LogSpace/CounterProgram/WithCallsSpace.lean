/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.CallRecursion
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.WithCalls
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.Context
import CslibFrontier.Tactic.Space
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.BinarySizeFacts
import Mathlib.Data.List.GetD

/-!
# Running counter programs with calls in small space

The value of a procedure of a counter program with calls is computable in space linear in the
width of its registers and in the budget of its waiting registers, and logarithmic in the length
of the input.

## Main results

* `Turing.CounterProgram.WithCalls.computableInSpace`: the value of a procedure in small space.
* `Turing.CounterProgram.write_inSpace`: writing a fixed register in linear space.

## Implementation notes

One recursion `Turing.MultiTapeTM.ComputableInSpace.recWithCalls` runs every program. Its shared
state is the registers of the running procedure. A frame is a statement, as its position in a
fixed table of the statements of the program, a phase, and the registers of the caller saved at a
call; every procedure has the same frames. A statement with parts calls them in turn, so the body
of the recursion is one step of one statement. Calls of procedures save the registers of the
caller, and the frames of statements in between have constant length.
-/

public section

namespace Turing.CounterProgram

open MultiTapeTM ComputableInSpace

/-- Writing a fixed register takes space linear in the registers and the value. -/
theorem write_inSpace (i : ℕ) :
    ComputableInSpace (fun p : List ℕ × ℕ => write p.1 i p.2) (encProd (encList encNat) encNat)
      (encList encNat) fun p => (encProd (encList encNat) encNat p).length := by
  induction i with
  | zero => exact budget_cons (snd _ _) (budget_tail (fst _ _))
  | succ i ih =>
    exact budget_cons (budget_headD 0 (fst _ _))
      (budget_comp_linear ih (budget_prod (budget_tail (fst _ _)) (snd _ _)))

namespace WithCalls

/-! ### The table of statements -/

/-- A statement and the statements in it. -/
private def Stmt.subs : Stmt → List Stmt
  | .seq s t => .seq s t :: (s.subs ++ t.subs)
  | .ite a b s t => .ite a b s t :: (s.subs ++ t.subs)
  | .loop a b s => .loop a b s :: s.subs
  | s => [s]

/-- The nesting depth of a statement. -/
private def Stmt.height : Stmt → ℕ
  | .seq s t => max s.height t.height + 1
  | .ite _ _ s t => max s.height t.height + 1
  | .loop _ _ s => s.height + 1
  | _ => 0

private theorem Stmt.mem_subs_self (s : Stmt) : s ∈ s.subs := by
  cases s <;> simp [Stmt.subs]

private theorem Stmt.subs_subset {s t : Stmt} (h : t ∈ s.subs) : t.subs ⊆ s.subs := by
  induction s with
  | seq s₁ s₂ ih₁ ih₂ =>
    simp only [Stmt.subs, List.mem_cons, List.mem_append] at h
    rcases h with rfl | h | h
    · exact List.Subset.refl _
    · exact fun x hx => by simp [Stmt.subs, ih₁ h hx]
    · exact fun x hx => by simp [Stmt.subs, ih₂ h hx]
  | ite a b s₁ s₂ ih₁ ih₂ =>
    simp only [Stmt.subs, List.mem_cons, List.mem_append] at h
    rcases h with rfl | h | h
    · exact List.Subset.refl _
    · exact fun x hx => by simp [Stmt.subs, ih₁ h hx]
    · exact fun x hx => by simp [Stmt.subs, ih₂ h hx]
  | loop a b s₁ ih =>
    simp only [Stmt.subs, List.mem_cons] at h
    rcases h with rfl | h
    · exact List.Subset.refl _
    · exact fun x hx => by simp [Stmt.subs, ih h hx]
  | _ =>
    simp only [Stmt.subs, List.mem_singleton] at h
    subst h
    exact List.Subset.refl _

/-- The statements of a program, with repetitions. -/
private def table (P : WithCalls) : List Stmt := (Stmt.skip :: P.procs).flatMap Stmt.subs

/-- The statement at a position of the table. -/
private def node (P : WithCalls) (k : ℕ) : Stmt := P.table.getD k .skip

/-- The position of a statement in the table. -/
private def idx (P : WithCalls) (s : Stmt) : ℕ := P.table.idxOf s

variable {P : WithCalls}

private theorem mem_table_of_mem_subs {s t : Stmt} (hs : s ∈ P.table) (ht : t ∈ s.subs) :
    t ∈ P.table := by
  obtain ⟨q, hq, hsq⟩ := List.mem_flatMap.mp hs
  exact List.mem_flatMap.mpr ⟨q, hq, Stmt.subs_subset hsq ht⟩

private theorem body_mem_table (p : ℕ) : P.body p ∈ P.table := by
  refine List.mem_flatMap.mpr ⟨P.body p, ?_, Stmt.mem_subs_self _⟩
  rw [body]
  rcases lt_or_ge p P.procs.length with h | h
  · rw [List.getD_eq_getElem _ _ h]
    exact List.mem_cons_of_mem _ (List.getElem_mem h)
  · rw [List.getD_eq_default _ _ h]
    exact List.mem_cons_self

private theorem idx_lt {s : Stmt} (hs : s ∈ P.table) : P.idx s < P.table.length :=
  List.idxOf_lt_length_of_mem hs

private theorem node_idx {s : Stmt} (hs : s ∈ P.table) : P.node (P.idx s) = s := by
  rw [node, List.getD_eq_getElem _ _ (idx_lt hs)]
  exact List.getElem_idxOf (idx_lt hs)

/-! ### One step of a statement -/

/-- A frame: the position of a statement in the table, its phase, and the registers of the caller
saved at a call. -/
private abbrev Frame : Type := ℕ × ℕ × List ℕ

/-- The encoding of frames, the same for every procedure. -/
private abbrev encFrame : Frame ↪ List Bool := encProd encNat (encProd encNat (encList encNat))

/-- The encoding of a frame and the registers, with the input bit that a read asks for. -/
private abbrev encStepIn : (Frame × List ℕ) × Option Bool ↪ List Bool :=
  encProd (encProd encFrame (encList encNat)) (encSilentOption encBool)

/-- The encoding of the answer of a step: a call or a return, and the registers. -/
private abbrev encStepOut : ((Frame × Frame) ⊕ Unit) × List ℕ ↪ List Bool :=
  encProd (encSum (encProd encFrame encFrame) encUnit) (encList encNat)

/-- The values of a list of expressions. -/
private theorem evalArgs_inSpace (args : List Expr) :
    ComputableInSpace (fun r => args.map (·.eval r)) (encList encNat) (encList encNat)
      fun r => (encList encNat r).length := by
  induction args with
  | nil => exact budget_const []
  | cons e args ih => exact budget_cons e.eval_inSpace ih

/-- One step of statement `s` on a frame and the registers, with the input bit that a read asks
for: a call of a part, saving the frame to resume, or the end of the statement. -/
private def step (P : WithCalls) (s : Stmt) (y : (Frame × List ℕ) × Option Bool) :
    ((Frame × Frame) ⊕ Unit) × List ℕ :=
  match s with
  | .skip => (.inr (), y.1.2)
  | .assign i e => (.inr (), write y.1.2 i (e.eval y.1.2))
  | .read i _ => (.inr (), write y.1.2 i (readCode y.2))
  | .seq s t =>
    if y.1.1.2.1 = 0 then (.inl ((y.1.1.1, 1, []), (P.idx s, 0, [])), y.1.2)
    else if y.1.1.2.1 = 1 then (.inl ((y.1.1.1, 2, []), (P.idx t, 0, [])), y.1.2)
    else (.inr (), y.1.2)
  | .ite a b s t =>
    if y.1.1.2.1 = 0 then
      (.inl ((y.1.1.1, 1, []), (if a.eval y.1.2 < b.eval y.1.2 then P.idx s else P.idx t, 0, [])),
        y.1.2)
    else (.inr (), y.1.2)
  | .loop a b s =>
    if a.eval y.1.2 < b.eval y.1.2 then (.inl ((y.1.1.1, 0, []), (P.idx s, 0, [])), y.1.2)
    else (.inr (), y.1.2)
  | .call i p args =>
    if y.1.1.2.1 = 0 then
      (.inl ((y.1.1.1, 1, y.1.2), (P.idx (P.body p), 0, [])), args.map (·.eval y.1.2))
    else (.inr (), write y.1.1.2.2 i (y.1.2.getD 0 0))

/-- The position of the input that statement `s` reads, `0` if it reads none. -/
private def readPos (s : Stmt) (z : Frame × List ℕ) : ℕ :=
  match s with
  | .read _ e => e.eval z.2
  | _ => 0

private theorem step_stmt_inSpace (P : WithCalls) (s : Stmt) :
    ComputableInSpace (P.step s) encStepIn encStepOut fun y => (encStepIn y).length := by
  have hr : ComputableInSpace (fun y : (Frame × List ℕ) × Option Bool => y.1.2) encStepIn
      (encList encNat) fun y => (encStepIn y).length := by space
  cases s with
  | skip => space [step]
  | assign i e =>
    have := budget_comp_linear e.eval_inSpace hr
    have hw := write_inSpace i
    space [step]
  | read i e =>
    have hw := write_inSpace i
    space [step, readCode]
  | seq s t => space [step]
  | ite a b s t =>
    have := budget_comp_linear a.eval_inSpace hr
    have := budget_comp_linear b.eval_inSpace hr
    space [step]
  | loop a b s =>
    have := budget_comp_linear a.eval_inSpace hr
    have := budget_comp_linear b.eval_inSpace hr
    space [step]
  | call i p args =>
    have := budget_comp_linear (evalArgs_inSpace args) hr
    have hw := write_inSpace i
    space [step]

private theorem step_inSpace (P : WithCalls) :
    ComputableInSpace (fun y => P.step (P.node y.1.1.1) y) encStepIn encStepOut
      fun y => (encStepIn y).length :=
  dispatch P.table .skip P.step (fun s _ => step_stmt_inSpace P s) (by space)

private theorem readPos_inSpace (P : WithCalls) :
    ComputableInSpace (fun z : Frame × List ℕ => readPos (P.node z.1.1) z)
      (encProd encFrame (encList encNat)) encNat
      fun z => (encProd encFrame (encList encNat) z).length := by
  refine dispatch P.table .skip readPos (fun s _ => ?_) (by space)
  cases s with
  | read i e =>
    have := budget_comp_linear e.eval_inSpace
      (snd encFrame (encList encNat))
    space [readPos]
  | _ => space [readPos]

variable {α : Type}

/-- The body of the recursion that runs a program: one step of the statement in control. -/
private def stepBody (P : WithCalls) (encA : α ↪ List Bool)
    (x : (((Frame × Option Unit) × List Frame) × List ℕ) × α) :
    ((Frame × Frame) ⊕ Unit) × List ℕ :=
  P.step (P.node x.1.1.1.1.1)
    ((x.1.1.1.1, x.1.2), (encA x.2)[readPos (P.node x.1.1.1.1.1) (x.1.1.1.1, x.1.2)]?)

/-- The encoding of the part of the input of the body other than the input of the program. -/
private abbrev encRec : ((Frame × Option Unit) × List Frame) × List ℕ ↪ List Bool :=
  encProd (encProd (encProd encFrame (encSilentOption encUnit)) (encList encFrame))
    (encList encNat)

private theorem stepBody_inSpace (P : WithCalls) (encA : α ↪ List Bool) :
    ComputableInSpace (P.stepBody encA) (encProd encRec encA) encStepOut
      fun p => (encRec p.1).length + Nat.log2 (encA p.2).length := by
  have h : CoversContext encRec encA fun p => (encRec p.1).length + Nat.log2 (encA p.2).length :=
    .refl _
  have hproj : ComputableInSpace
      (fun q : ((Frame × Option Unit) × List Frame) × List ℕ => (q.1.1.1, q.2)) encRec
      (encProd encFrame (encList encNat)) fun q => (encRec q).length := by space
  have hcore := budget_comp_linear hproj (budget_registers h)
  have hbit := budget_inputBit (budget_comp_linear (readPos_inSpace P) hcore) h
  have hb := budget_comp_linear (step_inSpace P) (budget_prod hcore hbit)
  exact hb

/-! ### Runs as calls of the recursion -/

/-- A bound on the frames without saved registers. -/
private abbrev frameCost (P : WithCalls) : ℕ :=
  2 * (encNat P.table.length).length + 2 * (encNat 2).length + 2

/-- The largest nesting depth of a statement of the program. -/
private abbrev maxHeight (P : WithCalls) : ℕ := listMax Stmt.height P.table

private theorem length_encFrame_le {k ph : ℕ} (hk : k ≤ P.table.length) (hph : ph ≤ 2)
    (saved : List ℕ) : (encFrame (k, ph, saved)).length ≤ P.frameCost + width saved := by
  have h₁ := length_encNat_mono hk
  have h₂ := length_encNat_mono hph
  simp only [length_encProd, frameCost, width]
  omega

private theorem stepBody_eq {encA : α ↪ List Bool} {s : Stmt} (hs : s ∈ P.table) (ph : ℕ)
    (saved : List ℕ) (o : Option Unit) (l : List Frame) (r : List ℕ) (a : α) :
    P.stepBody encA (((((P.idx s, ph, saved), o), l), r), a) =
      P.step s (((P.idx s, ph, saved), r), (encA a)[readPos s ((P.idx s, ph, saved), r)]?) := by
  simp only [stepBody, node_idx hs]

private theorem mul_charge {M n w m : ℕ} (h : w + 1 + m ≤ n) : M * (w + 1) + M * m ≤ M * n := by
  rw [← Nat.mul_add]
  exact Nat.mul_le_mul_left _ (by omega)

/-- **A run is a call of the recursion**: its frames cost at most the program's constants times
the budget of the run. -/
private theorem calls_of_runs {encA : α ↪ List Bool} {a : α} {W : ℕ} {s : Stmt}
    {r r' : List ℕ} {n : ℕ} (h : P.Runs (encA a) W s r n r') (hs : s ∈ P.table)
    (o : Option Unit) (l : List Frame) :
    Calls (P.stepBody encA) encFrame (encList encNat) a (W + P.frameCost) l
      (((P.idx s, 0, []), o), r)
      (P.frameCost.succ * (P.maxHeight + 1) * n + P.frameCost.succ * s.height) ((), r') := by
  have hk {t : Stmt} (ht : t ∈ P.table) : P.idx t ≤ P.table.length := (idx_lt ht).le
  have hf {t : Stmt} (ht : t ∈ P.table) {ph : ℕ} (hph : ph ≤ 2) :
      (encFrame (P.idx t, ph, [])).length ≤ W + P.frameCost := by
    have := length_encFrame_le (P := P) (hk ht) hph []
    simp only [width, encList_nil, List.length_nil] at this
    omega
  have hst {x : List ℕ} (hx : width x ≤ W) : width x ≤ W + P.frameCost :=
    hx.trans (Nat.le_add_right _ _)
  induction h generalizing o l with
  | skip hr =>
    exact .ret (by rw [stepBody_eq hs]; rfl) (hf hs (by omega)) (hst hr)
  | assign hr _ =>
    exact .ret (by rw [stepBody_eq hs]; rfl) (hf hs (by omega)) (hst hr)
  | read hr _ =>
    exact .ret (by rw [stepBody_eq hs]; rfl) (hf hs (by omega)) (hst hr)
  | @seq s t r r₁ r₂ n hs₁ ht₂ ih₁ ih₂ =>
    have hms : s ∈ P.table := mem_table_of_mem_subs hs (by simp [Stmt.subs, Stmt.mem_subs_self])
    have hmt : t ∈ P.table := mem_table_of_mem_subs hs (by simp [Stmt.subs, Stmt.mem_subs_self])
    have hc₁ := length_encFrame_le (P := P) (hk hs) (show 1 ≤ 2 by omega) []
    have hc₂ := length_encFrame_le (P := P) (hk hs) (show 2 ≤ 2 by omega) []
    simp only [width, encList_nil, List.length_nil, add_zero] at hc₁ hc₂
    have hW₁ := hs₁.width_start
    have hW₂ := ht₂.width_start
    have hW₃ := ht₂.width_end
    have hsh : s.height + 1 ≤ (Stmt.seq s t).height := by simp [Stmt.height]
    have hth : t.height + 1 ≤ (Stmt.seq s t).height := by simp [Stmt.height]
    refine .call (saved := (P.idx (.seq s t), 1, [])) (child := (P.idx s, 0, []))
      (by rw [stepBody_eq hs]; rfl) (hf hs (by omega)) (hst hW₁) (ih₁ hms none _)
      (.call (saved := (P.idx (.seq s t), 2, [])) (child := (P.idx t, 0, []))
        (by rw [stepBody_eq hs]; rfl) (hf hs (by omega)) (hst hW₂) (ih₂ hmt none _)
        (.ret (by rw [stepBody_eq hs]; rfl) (hf hs (by omega)) (hst hW₃)) ?_ le_rfl)
      ?_ le_rfl
    · have := Nat.mul_le_mul_left P.frameCost.succ hth
      rw [Nat.mul_add] at this
      omega
    · have := Nat.mul_le_mul_left P.frameCost.succ hsh
      rw [Nat.mul_add] at this
      omega
  | @ite_lt e₁ e₂ s t r r' n hlt hs₁ ih =>
    have hms : s ∈ P.table := mem_table_of_mem_subs hs (by simp [Stmt.subs, Stmt.mem_subs_self])
    have hc₁ := length_encFrame_le (P := P) (hk hs) (show 1 ≤ 2 by omega) []
    simp only [width, encList_nil, List.length_nil, add_zero] at hc₁
    have hW₁ := hs₁.width_start
    have hW₂ := hs₁.width_end
    have hsh : s.height + 1 ≤ (Stmt.ite e₁ e₂ s t).height := by simp [Stmt.height]
    refine .call (saved := (P.idx (.ite e₁ e₂ s t), 1, [])) (child := (P.idx s, 0, []))
      (by rw [stepBody_eq hs]; simp [step, hlt]) (hf hs (by omega)) (hst hW₁) (ih hms none _)
      (.ret (by rw [stepBody_eq hs]; rfl) (hf hs (by omega)) (hst hW₂)) ?_ le_rfl
    have := Nat.mul_le_mul_left P.frameCost.succ hsh
    rw [Nat.mul_add] at this
    omega
  | @ite_ge e₁ e₂ s t r r' n hge ht₁ ih =>
    have hmt : t ∈ P.table := mem_table_of_mem_subs hs (by simp [Stmt.subs, Stmt.mem_subs_self])
    have hc₁ := length_encFrame_le (P := P) (hk hs) (show 1 ≤ 2 by omega) []
    simp only [width, encList_nil, List.length_nil, add_zero] at hc₁
    have hW₁ := ht₁.width_start
    have hW₂ := ht₁.width_end
    have hth : t.height + 1 ≤ (Stmt.ite e₁ e₂ s t).height := by simp [Stmt.height]
    refine .call (saved := (P.idx (.ite e₁ e₂ s t), 1, [])) (child := (P.idx t, 0, []))
      (by rw [stepBody_eq hs]; simp [step, Nat.not_lt.mpr hge]) (hf hs (by omega)) (hst hW₁)
      (ih hmt none _) (.ret (by rw [stepBody_eq hs]; rfl) (hf hs (by omega)) (hst hW₂)) ?_ le_rfl
    have := Nat.mul_le_mul_left P.frameCost.succ hth
    rw [Nat.mul_add] at this
    omega
  | loop_ge hr hge =>
    exact .ret (by rw [stepBody_eq hs]; simp [step, Nat.not_lt.mpr hge]) (hf hs (by omega))
      (hst hr)
  | @loop_lt e₁ e₂ s r r₁ r₂ n hlt hs₁ _ ih₁ ih₂ =>
    have hms : s ∈ P.table := mem_table_of_mem_subs hs (by simp [Stmt.subs, Stmt.mem_subs_self])
    have hc₀ := length_encFrame_le (P := P) (hk hs) (show 0 ≤ 2 by omega) []
    simp only [width, encList_nil, List.length_nil, add_zero] at hc₀
    have hW₁ := hs₁.width_start
    have hsh : s.height + 1 ≤ (Stmt.loop e₁ e₂ s).height := by simp [Stmt.height]
    refine .call (saved := (P.idx (.loop e₁ e₂ s), 0, [])) (child := (P.idx s, 0, []))
      (by rw [stepBody_eq hs]; simp [step, hlt]) (hf hs (by omega)) (hst hW₁) (ih₁ hms none _)
      (ih₂ hs (some ()) l) ?_ le_rfl
    have := Nat.mul_le_mul_left P.frameCost.succ hsh
    rw [Nat.mul_add] at this
    omega
  | @call i p args r r' n n₁ hr hbody hw hn ih =>
    have hmb := body_mem_table (P := P) p
    have hc := length_encFrame_le (P := P) (hk hs) (show 1 ≤ 2 by omega) r
    have hW₁ := hbody.width_start
    have hW₂ := hbody.width_end
    have hH : (P.body p).height ≤ P.maxHeight := le_listMax hmb
    refine .call (saved := (P.idx (.call i p args), 1, r)) (child := (P.idx (P.body p), 0, []))
      (by rw [stepBody_eq hs]; rfl) (hf hs (by omega)) (hst hr) (ih hmb none _)
      (.ret (by rw [stepBody_eq hs]; rfl) (by simp only [width] at hc hr ⊢; omega) (hst hW₂))
      ?_ le_rfl
    have hm := mul_charge (M := P.frameCost.succ * (P.maxHeight + 1)) hn
    have h₁ : width r + 1 + P.frameCost + P.frameCost.succ * P.maxHeight ≤
        P.frameCost.succ * (P.maxHeight + 1) * (width r + 1) := by
      have : P.frameCost.succ * (P.maxHeight + 1) * (width r + 1) =
          P.frameCost.succ * (P.maxHeight + 1) * width r + P.frameCost.succ * P.maxHeight +
            P.frameCost.succ := by ring
      have : width r ≤ P.frameCost.succ * (P.maxHeight + 1) * width r :=
        Nat.le_mul_of_pos_left _ (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _))
      omega
    have h₂ := Nat.mul_le_mul_left P.frameCost.succ hH
    simp only [Stmt.height, Nat.mul_zero, Nat.add_zero]
    omega

/-- **Running counter programs with calls.** If procedure `p` of `P` returns `f a` on the
arguments `args a` within width `W a` and budget `B a`, then `f` is computable within space
`O(S + W + B + log n)` on inputs of length `n`, where `S` bounds the space of the arguments. -/
theorem computableInSpace (P : WithCalls) (p : ℕ) {encA : α ↪ List Bool} {args : α → List ℕ}
    {f : α → ℕ} {S W B : α → ℕ} (hargs : ComputableInSpace args encA (encList encNat) S)
    (h : ∀ a, P.Returns (encA a) (W a) p (args a) (B a) (f a)) :
    ComputableInSpace f encA encNat fun a => S a + W a + B a + Nat.log2 (encA a).length := by
  choose rf hrf using h
  have hinit : ComputableInSpace (fun a => ((P.idx (P.body p), 0, ([] : List ℕ)), args a)) encA
      (encProd encFrame (encList encNat)) S :=
    budget_prod (budget_const _) hargs
  have hrec := recWithCalls (encB := encUnit) (b := fun _ => (encUnit ()).length)
    (AnswerOk := fun _ _ => True)
    (W := fun a => W a + P.frameCost)
    (B := fun a => P.frameCost.succ * (P.maxHeight + 1) * B a +
      P.frameCost.succ * (P.body p).height)
    (f := fun a => ((), rf a)) hinit (stepBody_inSpace P encA) (fun _ _ _ => le_rfl)
    fun a => calls_of_runs (hrf a).1 (body_mem_table p) none []
  have hget : ComputableInSpace (fun x : Unit × List ℕ => x.2.getD 0 0)
      (encProd encUnit (encList encNat)) encNat
      fun x => (encProd encUnit (encList encNat) x).length := by space
  have hf : f = fun a => (rf a).getD 0 0 := funext fun a => (hrf a).2.symm
  subst hf
  have hK₁ : 0 < P.frameCost.succ * (P.maxHeight + 1) :=
    Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  have hK : P.frameCost.succ ≤ P.frameCost.succ * (P.maxHeight + 1) :=
    Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  refine (budget_comp_linear hget hrec).weaken ⟨P.frameCost.succ * (P.maxHeight + 1) *
    (P.frameCost + (P.body p).height + (encUnit ()).length + 1), fun a => ?_⟩
  dsimp only
  generalize P.frameCost.succ * (P.maxHeight + 1) = K at hK hK₁ ⊢
  generalize P.frameCost = c at hK ⊢
  generalize (P.body p).height = h
  generalize (encUnit ()).length = u
  generalize Nat.log2 (encA a).length = g
  have hX : K ≤ K * (c + h + u + 1) := Nat.le_mul_of_pos_right _ (by omega)
  have hXG := Nat.mul_le_mul_right (S a + W a + B a + g) hX
  have hR : K * (c + h + u + 1) * (S a + W a + B a + g + 1) =
      K * (c + h + u + 1) * (S a + W a + B a + g) + (K * c + K * h + K * u + K) := by ring
  have hG : K * (S a + W a + B a + g) = K * S a + K * W a + K * B a + K * g := by ring
  have h₄ := Nat.mul_le_mul_right h hK
  have h₅ := Nat.le_mul_of_pos_left (S a) hK₁
  have h₆ := Nat.le_mul_of_pos_left (W a) hK₁
  have h₇ := Nat.le_mul_of_pos_left g hK₁
  have h₈ := Nat.le_mul_of_pos_left c hK₁
  have h₉ := Nat.le_mul_of_pos_left u hK₁
  rw [hR]
  omega

end WithCalls

end Turing.CounterProgram
