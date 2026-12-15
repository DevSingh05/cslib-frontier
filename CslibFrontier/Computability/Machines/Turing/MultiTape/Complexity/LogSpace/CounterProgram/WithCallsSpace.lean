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
state is the global registers and the local registers of the running procedure. A frame is a
statement, as its position in a fixed table of the statements of the program, a phase, and the
local registers of the caller saved at a call; every procedure has the same frames. A statement
with parts calls them in turn, so the body of the recursion is one step of one statement. Calls of
procedures save the local registers of the caller, and the frames of statements in between have
constant length. The one value that a step asks of the input, the bit of a read or the value of a
primitive, is computed next to the registers, without storing the input.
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

/-- The registers: the global ones and the local ones of the running procedure. -/
private abbrev Regs : Type := List ℕ × List ℕ

/-- The encoding of the registers. -/
private abbrev encRegs : Regs ↪ List Bool := encProd (encList encNat) (encList encNat)

/-- The encoding of a frame and the registers, with the value that a read or a primitive asks
for. -/
private abbrev encStepIn : (Frame × Regs) × ℕ ↪ List Bool :=
  encProd (encProd encFrame encRegs) encNat

/-- The encoding of the answer of a step: a call or a return, and the registers. -/
private abbrev encStepOut : ((Frame × Frame) ⊕ Unit) × Regs ↪ List Bool :=
  encProd (encSum (encProd encFrame encFrame) encUnit) encRegs

/-- The values of a list of expressions. -/
private theorem evalArgs_inSpace (args : List Expr) :
    ComputableInSpace (fun r => args.map (·.eval r)) (encList encNat) (encList encNat)
      fun r => (encList encNat r).length := by
  induction args with
  | nil => exact budget_const []
  | cons e args ih => exact budget_cons e.eval_inSpace ih

/-- One step of statement `s` on a frame and the registers `(g, r)`, with the value `v` that a
read or a primitive asks for: a call of a part, saving the frame to resume, or the end of the
statement. -/
private def step (P : WithCalls) (s : Stmt) (y : (Frame × Regs) × ℕ) :
    ((Frame × Frame) ⊕ Unit) × Regs :=
  match s with
  | .skip => (.inr (), y.1.2)
  | .assign i e => (.inr (), (y.1.2.1, write y.1.2.2 i (e.eval y.1.2.2)))
  | .read i _ => (.inr (), (y.1.2.1, write y.1.2.2 i y.2))
  | .load i j => (.inr (), (y.1.2.1, write y.1.2.2 i (y.1.2.1.getD j 0)))
  | .store j e => (.inr (), (write y.1.2.1 j (e.eval y.1.2.2), y.1.2.2))
  | .prim i _ _ => (.inr (), (y.1.2.1, write y.1.2.2 i y.2))
  | .seq s t =>
    if y.1.1.2.1 = 0 then (.inl ((y.1.1.1, 1, []), (P.idx s, 0, [])), y.1.2)
    else if y.1.1.2.1 = 1 then (.inl ((y.1.1.1, 2, []), (P.idx t, 0, [])), y.1.2)
    else (.inr (), y.1.2)
  | .ite a b s t =>
    if y.1.1.2.1 = 0 then
      (.inl ((y.1.1.1, 1, []),
        (if a.eval y.1.2.2 < b.eval y.1.2.2 then P.idx s else P.idx t, 0, [])), y.1.2)
    else (.inr (), y.1.2)
  | .loop a b s =>
    if a.eval y.1.2.2 < b.eval y.1.2.2 then (.inl ((y.1.1.1, 0, []), (P.idx s, 0, [])), y.1.2)
    else (.inr (), y.1.2)
  | .call i p args =>
    if y.1.1.2.1 = 0 then
      (.inl ((y.1.1.1, 1, y.1.2.2), (P.idx (P.body p), 0, [])),
        (y.1.2.1, args.map (·.eval y.1.2.2)))
    else (.inr (), (y.1.2.1, write y.1.1.2.2 i (y.1.2.2.getD 0 0)))

private theorem step_stmt_inSpace (P : WithCalls) (s : Stmt) :
    ComputableInSpace (P.step s) encStepIn encStepOut fun y => (encStepIn y).length := by
  have hr : ComputableInSpace (fun y : (Frame × Regs) × ℕ => y.1.2.2) encStepIn
      (encList encNat) fun y => (encStepIn y).length := by space
  have hg : ComputableInSpace (fun y : (Frame × Regs) × ℕ => y.1.2.1) encStepIn
      (encList encNat) fun y => (encStepIn y).length := by space
  cases s with
  | skip => space [step]
  | assign i e =>
    have := budget_comp_linear e.eval_inSpace hr
    have hw := write_inSpace i
    space [step]
  | read i e =>
    have hw := write_inSpace i
    space [step]
  | load i j =>
    have hw := write_inSpace i
    space [step]
  | store j e =>
    have := budget_comp_linear e.eval_inSpace hr
    have hw := write_inSpace j
    space [step]
  | prim i k args =>
    have hw := write_inSpace i
    space [step]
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

/-- **Dispatching within a budget** on the element of a fixed list at a computed index. -/
private theorem budget_dispatch {β γ κ : Type} {encIn : β ↪ List Bool} {encC : γ ↪ List Bool}
    {Bs : β → ℕ} (l : List κ) (d : κ) (F : κ → β → γ)
    (hF : ∀ x, ComputableInSpace (F x) encIn encC Bs) {i : β → ℕ}
    (hi : ComputableInSpace i encIn encNat Bs) :
    ComputableInSpace (fun b => F (l.getD (i b) d) b) encIn encC Bs := by
  induction l generalizing i with
  | nil => simpa using hF d
  | cons x l ih =>
    refine (budget_ite (budget_natIsZero hi) (hF x) (ih (budget_natPred hi))).of_enc_eq
      fun b => ?_
    rcases i b with _ | c <;> simp

variable {α : Type}

/-- A primitive applied to arguments and the input, next to stored registers. -/
private theorem Prim.inSpace_context (q : Prim) (encA : α ↪ List Bool) :
    ComputableInSpace (fun z : List ℕ × α => q.f (z.1, encA z.2))
      (encProd (encList encNat) encA) encNat
      fun z => (encList encNat z.1).length + Nat.log2 (encA z.2).length :=
  (q.inSpace.comp_logSpace (f := fun z : List ℕ × α => (z.1, encA z.2))
    (.pair (.fst _ _) ((ComputableInLogSpace.of_eq (encMid := encBits) fun _ => rfl).comp'
      (.snd _ _)))).weaken ⟨3, fun z => by
        have := log2_length_encProd_le (encList encNat) encA z
        dsimp only
        omega⟩

/-- The encoding of the part of the input of the body other than the input of the program. -/
private abbrev encRec : ((Frame × Option Unit) × List Frame) × Regs ↪ List Bool :=
  encProd (encProd (encProd encFrame (encSilentOption encUnit)) (encList encFrame)) encRegs

/-- The value that statement `s` asks of the input: the code of the bit that a read asks for,
and the value of a primitive. -/
private def answer (P : WithCalls) (encA : α ↪ List Bool) (s : Stmt)
    (x : (((Frame × Option Unit) × List Frame) × Regs) × α) : ℕ :=
  match s with
  | .read _ e => readCode (encA x.2)[e.eval x.1.2.2]?
  | .prim _ k args => (P.prim k).f (args.map (·.eval x.1.2.2), encA x.2)
  | _ => 0

/-- The body of the recursion that runs a program: one step of the statement in control. -/
private def stepBody (P : WithCalls) (encA : α ↪ List Bool)
    (x : (((Frame × Option Unit) × List Frame) × Regs) × α) :
    ((Frame × Frame) ⊕ Unit) × Regs :=
  P.step (P.node x.1.1.1.1.1) ((x.1.1.1.1, x.1.2), P.answer encA (P.node x.1.1.1.1.1) x)

private theorem stepBody_inSpace (P : WithCalls) (encA : α ↪ List Bool) :
    ComputableInSpace (P.stepBody encA) (encProd encRec encA) encStepOut
      fun p => (encRec p.1).length + Nat.log2 (encA p.2).length := by
  have h : CoversContext encRec encA fun p => (encRec p.1).length + Nat.log2 (encA p.2).length :=
    .refl _
  have hreg := budget_registers h
  have hproj : ComputableInSpace
      (fun q : ((Frame × Option Unit) × List Frame) × Regs => (q.1.1.1, q.2)) encRec
      (encProd encFrame encRegs) fun q => (encRec q).length := by space
  have hcore := budget_comp_linear hproj hreg
  have hloc : ComputableInSpace (fun q : ((Frame × Option Unit) × List Frame) × Regs => q.2.2)
      encRec (encList encNat) fun q => (encRec q).length := by space
  have hr := budget_comp_linear hloc hreg
  have hk : ComputableInSpace (fun q : ((Frame × Option Unit) × List Frame) × Regs => q.1.1.1.1)
      encRec encNat fun q => (encRec q).length := by space
  have hans := budget_dispatch (encC := encNat) P.table .skip (P.answer encA) (fun s => ?_)
    (budget_comp_linear hk hreg)
  · have hb := budget_comp_linear (step_inSpace P) (budget_prod hcore hans)
    exact hb
  cases s with
  | read i e =>
    exact budget_finite readCode (budget_inputBit (budget_comp_linear e.eval_inSpace hr) h)
  | prim i k args =>
    have hargs := budget_comp_linear (evalArgs_inSpace args) hr
    have hl := budget_let (S := fun a => Nat.log2 (encA a).length)
      (f := fun p => args.map (·.eval p.1.2.2))
      (g := fun z : List ℕ × α => (P.prim k).f (z.1, encA z.2)) hargs
      ((P.prim k).inSpace_context encA) h
      (BigOLe.trans (.of_le fun _ => Nat.le_add_left _ _) h)
    exact hl
  | _ => exact budget_const 0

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
    (saved : List ℕ) (o : Option Unit) (l : List Frame) (x : Regs) (a : α) :
    P.stepBody encA (((((P.idx s, ph, saved), o), l), x), a) =
      P.step s (((P.idx s, ph, saved), x),
        P.answer encA s (((((P.idx s, ph, saved), o), l), x), a)) := by
  simp only [stepBody, node_idx hs]

private theorem mul_charge {M n w m : ℕ} (h : w + 1 + m ≤ n) : M * (w + 1) + M * m ≤ M * n := by
  rw [← Nat.mul_add]
  exact Nat.mul_le_mul_left _ (by omega)

/-- **A run is a call of the recursion**: its frames cost at most the program's constants times
the budget of the run. -/
private theorem calls_of_runs {encA : α ↪ List Bool} {a : α} {W G : ℕ} {s : Stmt} {x x' : Regs}
    {n : ℕ} (h : P.Runs (encA a) W G s x n x') (hs : s ∈ P.table) (o : Option Unit)
    (l : List Frame) :
    Calls (P.stepBody encA) encFrame encRegs a (W + (2 * G + 1) + P.frameCost) l
      (((P.idx s, 0, []), o), x)
      (P.frameCost.succ * (P.maxHeight + 1) * n + P.frameCost.succ * s.height) ((), x') := by
  have hk {t : Stmt} (ht : t ∈ P.table) : P.idx t ≤ P.table.length := (idx_lt ht).le
  have hf {t : Stmt} (ht : t ∈ P.table) {ph : ℕ} (hph : ph ≤ 2) :
      (encFrame (P.idx t, ph, [])).length ≤ W + (2 * G + 1) + P.frameCost := by
    have := length_encFrame_le (P := P) (hk ht) hph []
    simp only [width, encList_nil, List.length_nil] at this
    omega
  have hst {y : Regs} (hy : Fits W G y) : (encRegs y).length ≤ W + (2 * G + 1) + P.frameCost := by
    obtain ⟨hg, hr⟩ := hy
    simp only [length_encProd]
    simp only [width] at hg hr
    omega
  induction h generalizing o l with
  | skip hx =>
    exact .ret (by rw [stepBody_eq hs]; rfl) (hf hs (by omega)) (hst hx)
  | assign hx _ => exact .ret (by rw [stepBody_eq hs]; rfl) (hf hs (by omega)) (hst hx)
  | read hx _ => exact .ret (by rw [stepBody_eq hs]; rfl) (hf hs (by omega)) (hst hx)
  | load hx _ => exact .ret (by rw [stepBody_eq hs]; rfl) (hf hs (by omega)) (hst hx)
  | store hx _ => exact .ret (by rw [stepBody_eq hs]; rfl) (hf hs (by omega)) (hst hx)
  | prim hx _ => exact .ret (by rw [stepBody_eq hs]; rfl) (hf hs (by omega)) (hst hx)
  | @seq s t x x₁ x₂ n hs₁ ht₂ ih₁ ih₂ =>
    have hms : s ∈ P.table := mem_table_of_mem_subs hs (by simp [Stmt.subs, Stmt.mem_subs_self])
    have hmt : t ∈ P.table := mem_table_of_mem_subs hs (by simp [Stmt.subs, Stmt.mem_subs_self])
    have hc₁ := length_encFrame_le (P := P) (hk hs) (show 1 ≤ 2 by omega) []
    have hc₂ := length_encFrame_le (P := P) (hk hs) (show 2 ≤ 2 by omega) []
    simp only [width, encList_nil, List.length_nil, add_zero] at hc₁ hc₂
    have hsh : s.height + 1 ≤ (Stmt.seq s t).height := by simp [Stmt.height]
    have hth : t.height + 1 ≤ (Stmt.seq s t).height := by simp [Stmt.height]
    refine .call (saved := (P.idx (.seq s t), 1, [])) (child := (P.idx s, 0, []))
      (by rw [stepBody_eq hs]; rfl) (hf hs (by omega)) (hst hs₁.fits_start) (ih₁ hms none _)
      (.call (saved := (P.idx (.seq s t), 2, [])) (child := (P.idx t, 0, []))
        (by rw [stepBody_eq hs]; rfl) (hf hs (by omega)) (hst ht₂.fits_start) (ih₂ hmt none _)
        (.ret (by rw [stepBody_eq hs]; rfl) (hf hs (by omega)) (hst ht₂.fits_end)) ?_ le_rfl)
      ?_ le_rfl
    · have := Nat.mul_le_mul_left P.frameCost.succ hth
      rw [Nat.mul_add] at this
      omega
    · have := Nat.mul_le_mul_left P.frameCost.succ hsh
      rw [Nat.mul_add] at this
      omega
  | @ite_lt e₁ e₂ s t x x' n hlt hs₁ ih =>
    have hms : s ∈ P.table := mem_table_of_mem_subs hs (by simp [Stmt.subs, Stmt.mem_subs_self])
    have hc₁ := length_encFrame_le (P := P) (hk hs) (show 1 ≤ 2 by omega) []
    simp only [width, encList_nil, List.length_nil, add_zero] at hc₁
    have hsh : s.height + 1 ≤ (Stmt.ite e₁ e₂ s t).height := by simp [Stmt.height]
    refine .call (saved := (P.idx (.ite e₁ e₂ s t), 1, [])) (child := (P.idx s, 0, []))
      (by rw [stepBody_eq hs]; simp [step, hlt]) (hf hs (by omega)) (hst hs₁.fits_start)
      (ih hms none _) (.ret (by rw [stepBody_eq hs]; rfl) (hf hs (by omega)) (hst hs₁.fits_end))
      ?_ le_rfl
    have := Nat.mul_le_mul_left P.frameCost.succ hsh
    rw [Nat.mul_add] at this
    omega
  | @ite_ge e₁ e₂ s t x x' n hge ht₁ ih =>
    have hmt : t ∈ P.table := mem_table_of_mem_subs hs (by simp [Stmt.subs, Stmt.mem_subs_self])
    have hc₁ := length_encFrame_le (P := P) (hk hs) (show 1 ≤ 2 by omega) []
    simp only [width, encList_nil, List.length_nil, add_zero] at hc₁
    have hth : t.height + 1 ≤ (Stmt.ite e₁ e₂ s t).height := by simp [Stmt.height]
    refine .call (saved := (P.idx (.ite e₁ e₂ s t), 1, [])) (child := (P.idx t, 0, []))
      (by rw [stepBody_eq hs]; simp [step, Nat.not_lt.mpr hge]) (hf hs (by omega))
      (hst ht₁.fits_start) (ih hmt none _)
      (.ret (by rw [stepBody_eq hs]; rfl) (hf hs (by omega)) (hst ht₁.fits_end)) ?_ le_rfl
    have := Nat.mul_le_mul_left P.frameCost.succ hth
    rw [Nat.mul_add] at this
    omega
  | loop_ge hx hge =>
    exact .ret (by rw [stepBody_eq hs]; simp [step, Nat.not_lt.mpr hge]) (hf hs (by omega))
      (hst hx)
  | @loop_lt e₁ e₂ s x x₁ x₂ n hlt hs₁ _ ih₁ ih₂ =>
    have hms : s ∈ P.table := mem_table_of_mem_subs hs (by simp [Stmt.subs, Stmt.mem_subs_self])
    have hc₀ := length_encFrame_le (P := P) (hk hs) (show 0 ≤ 2 by omega) []
    simp only [width, encList_nil, List.length_nil, add_zero] at hc₀
    have hsh : s.height + 1 ≤ (Stmt.loop e₁ e₂ s).height := by simp [Stmt.height]
    refine .call (saved := (P.idx (.loop e₁ e₂ s), 0, [])) (child := (P.idx s, 0, []))
      (by rw [stepBody_eq hs]; simp [step, hlt]) (hf hs (by omega)) (hst hs₁.fits_start)
      (ih₁ hms none _) (ih₂ hs (some ()) l) ?_ le_rfl
    have := Nat.mul_le_mul_left P.frameCost.succ hsh
    rw [Nat.mul_add] at this
    omega
  | @call i p args g r g' r' n n₁ hx hbody hx' hn ih =>
    have hmb := body_mem_table (P := P) p
    have hc := length_encFrame_le (P := P) (hk hs) (show 1 ≤ 2 by omega) r
    have hH : (P.body p).height ≤ P.maxHeight := le_listMax hmb
    have hr : width r ≤ W := hx.2
    simp only [width] at hc hr
    refine .call (saved := (P.idx (.call i p args), 1, r)) (child := (P.idx (P.body p), 0, []))
      (by rw [stepBody_eq hs]; rfl) (hf hs (by omega)) (hst hx) (ih hmb none _)
      (.ret (by rw [stepBody_eq hs]; rfl)
        (show (encFrame (P.idx (.call i p args), 1, r)).length ≤ _ by omega)
        (hst hbody.fits_end)) ?_ le_rfl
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
    simp only [width] at h₁ hm
    omega

/-- **Running counter programs with calls.** If procedure `p` of `P` returns `f a` from the global
registers `glob a` and the arguments `args a` within widths `W a` and `G a` and budget `B a`, then
`f` is computable within space `O(S + W + G + B + log n)` on inputs of length `n`, where `S` bounds
the space of the global registers and the arguments. -/
theorem computableInSpace (P : WithCalls) (p : ℕ) {encA : α ↪ List Bool}
    {glob args : α → List ℕ} {f : α → ℕ} {S W G B : α → ℕ}
    (hglob : ComputableInSpace glob encA (encList encNat) S)
    (hargs : ComputableInSpace args encA (encList encNat) S)
    (h : ∀ a, P.Returns (encA a) (W a) (G a) p (glob a) (args a) (B a) (f a)) :
    ComputableInSpace f encA encNat fun a =>
      S a + W a + G a + B a + Nat.log2 (encA a).length := by
  choose rf hrf using h
  have hinit : ComputableInSpace (fun a => ((P.idx (P.body p), 0, ([] : List ℕ)),
      (glob a, args a))) encA (encProd encFrame encRegs) S :=
    budget_prod (budget_const _) (budget_prod hglob hargs)
  have hrec := recWithCalls (encB := encUnit) (b := fun _ => (encUnit ()).length)
    (AnswerOk := fun _ _ => True)
    (W := fun a => W a + (2 * G a + 1) + P.frameCost)
    (B := fun a => P.frameCost.succ * (P.maxHeight + 1) * B a +
      P.frameCost.succ * (P.body p).height)
    (f := fun a => ((), rf a)) hinit (stepBody_inSpace P encA) (fun _ _ _ => le_rfl)
    fun a => calls_of_runs (hrf a).1 (body_mem_table p) none []
  have hget : ComputableInSpace (fun x : Unit × Regs => x.2.2.getD 0 0)
      (encProd encUnit encRegs) encNat fun x => (encProd encUnit encRegs x).length := by space
  have hf : f = fun a => (rf a).2.getD 0 0 := funext fun a => (hrf a).2.symm
  subst hf
  have hK₁ : 0 < P.frameCost.succ * (P.maxHeight + 1) :=
    Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  have hK : P.frameCost.succ ≤ P.frameCost.succ * (P.maxHeight + 1) :=
    Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  refine (budget_comp_linear hget hrec).weaken ⟨P.frameCost.succ * (P.maxHeight + 1) *
    (P.frameCost + (P.body p).height + (encUnit ()).length + 3), fun a => ?_⟩
  dsimp only
  generalize P.frameCost.succ * (P.maxHeight + 1) = K at hK hK₁ ⊢
  generalize P.frameCost = c at hK ⊢
  generalize (P.body p).height = h
  generalize (encUnit ()).length = u
  generalize Nat.log2 (encA a).length = g
  have hX : 2 * K ≤ K * (c + h + u + 3) := by
    rw [Nat.mul_comm 2 K]
    exact Nat.mul_le_mul_left _ (by omega)
  have hXG := Nat.mul_le_mul_right (S a + W a + G a + B a + g) hX
  have hR : K * (c + h + u + 3) * (S a + W a + G a + B a + g + 1) =
      K * (c + h + u + 3) * (S a + W a + G a + B a + g) + (K * c + K * h + K * u + 3 * K) := by
    ring
  have hG : 2 * K * (S a + W a + G a + B a + g) =
      2 * (K * S a) + 2 * (K * W a) + 2 * (K * G a) + 2 * (K * B a) + 2 * (K * g) := by ring
  have h₄ := Nat.mul_le_mul_right h hK
  have h₅ := Nat.le_mul_of_pos_left (S a) hK₁
  have h₆ := Nat.le_mul_of_pos_left (W a) hK₁
  have h₇ := Nat.le_mul_of_pos_left g hK₁
  have h₈ := Nat.le_mul_of_pos_left c hK₁
  have h₉ := Nat.le_mul_of_pos_left u hK₁
  have h₁₀ := Nat.le_mul_of_pos_left (G a) hK₁
  rw [hR]
  omega

end WithCalls

end Turing.CounterProgram
