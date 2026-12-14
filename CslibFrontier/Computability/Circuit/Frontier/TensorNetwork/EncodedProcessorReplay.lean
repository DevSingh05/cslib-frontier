/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.ProcessorReplay
public import CslibFrontier.Foundations.Data.BitString.Basic
import Mathlib.Algebra.BigOperators.Pi

/-!
# Processor tapes for finite channel alphabets

Each shared wire transmits an injective bit encoding of its symbol. A processor sums
over its own compatible symbol assignments, including symbols on local loops. A common
assignment of link bits and compatible local symbols comes from exactly one global
symbol assignment. The Boolean processor replay theorem then bounds the physical link tape.

This is the finite-alphabet encoding step in [OpenAI][OpenAI2026MatrixExponentNineFourths],
accompanying module `OAI.LinearAlgebra.MatrixExponent.Diagonal.Physical`, lines 509–646
at commit `3344da59991ed94f9ba711217b29c1d760badfa6`. The construction works over
commutative semirings, with finite dependent alphabets and processor-local exterior
bits. The local view has `r * (n / (4 * r))` positions and fits in the source's `n / 4` width.
-/

public section

namespace Cslib.Circuits.Frontier

section

variable {E P : Type*} [DecidableEq P]
variable (src dst : E → P) (A : E → Type*) (width : E → ℕ)

/-- Symbol assignments visible to a processor, including its private loops. -/
abbrev ProcessorSymbols (p : P) := (e : {e // src e = p ∨ dst e = p}) → A e.val

/-- Only channels between distinct processors need to be transmitted. -/
private abbrev SharedChannelBits := Σ e : {e // src e ≠ dst e}, Fin (width e.val)

variable (encode : ∀ e, A e ↪ BitString (width e))

/-- The locally supplied symbols must agree with the shared wire bits at this processor. -/
private def ProcessorSymbols.Agree {p : P} (symbols : ProcessorSymbols src dst A p)
    (bits : SharedChannelBits src dst width → Bool) : Prop :=
  ∀ (e : {e // src e ≠ dst e}) (he : src e.val = p ∨ dst e.val = p) (j : Fin (width e.val)),
    encode e.val (symbols ⟨e.val, he⟩) j = bits ⟨e, j⟩

open scoped Classical in
/-- Private loops and the local decoding of shared symbols are summed inside each processor. -/
private noncomputable def sharedProcessor {R : Type*} [CommSemiring R] [Fintype E] [DecidableEq E]
    [∀ e, Fintype (A e)] (p : P) (run : ProcessorSymbols src dst A p → R)
    (bits : SharedChannelBits src dst width → Bool) : R :=
  ∑ symbols, if ProcessorSymbols.Agree src dst A width encode symbols bits then run symbols else 0

open scoped Classical in
/-- Isolate the shared communication bits without charging any bandwidth for loops.
Each globally coherent tuple of local symbols and shared bits has exactly one source assignment. -/
private theorem sum_prod_sharedProcessor {R : Type*} [CommSemiring R] [Fintype E] [DecidableEq E]
    [Fintype P] [∀ e, Fintype (A e)]
    (run : ∀ p : P, ProcessorSymbols src dst A p → R) :
    (∑ bits : SharedChannelBits src dst width → Bool,
      ∏ p : P, sharedProcessor src dst A width encode p (run p) bits) =
    ∑ symbols : (∀ e, A e), ∏ p : P, run p (fun e => symbols e.val) := by
  classical
  let State := (SharedChannelBits src dst width → Bool) × (∀ p, ProcessorSymbols src dst A p)
  let load : (∀ e, A e) ↪ State :=
    ⟨fun symbols => (fun b => encode b.1.val (symbols b.1.val) b.2, fun _ e => symbols e.val),
      fun x y h => funext fun e =>
        congrArg (fun s : State => s.2 (src e) ⟨e, .inl rfl⟩) h⟩
  have coherent (s : State) :
      (∀ p, ProcessorSymbols.Agree src dst A width encode (s.2 p) s.1) ↔
        s ∈ Set.range load := by
    constructor
    · intro h
      let x : ∀ e, A e := fun e => s.2 (src e) ⟨e, .inl rfl⟩
      refine ⟨x, Prod.ext ?_ ?_⟩
      · funext b
        obtain ⟨e, j⟩ := b
        exact h (src e.val) e (.inl rfl) j
      · funext p e
        obtain ⟨e, he⟩ := e
        by_cases hp : src e = p
        · subst p
          rfl
        · have distinct : src e ≠ dst e := fun eq => hp (eq.trans (he.resolve_left hp))
          apply (encode e).injective
          funext j
          exact (h (src e) ⟨e, distinct⟩ (.inl rfl) j).trans
            (h p ⟨e, distinct⟩ he j).symm
    · rintro ⟨x, rfl⟩ _ _ _ _
      rfl
  simp_rw [sharedProcessor, Fintype.prod_sum, Finset.prod_ite_zero, Finset.mem_univ, forall_const]
  let weight (s : State) := ∏ p, run p (s.2 p)
  calc
    _ = ∑ s : State, if s ∈ Set.range load then weight s else 0 := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun bits _ => Finset.sum_congr rfl fun locals _ => ?_
      exact if_congr (coherent (bits, locals)) rfl rfl
    _ = ∑ s ∈ Finset.univ.map load, weight s := by
      let : DecidablePred (fun s : State => s ∈ Set.range load) :=
        Fintype.decidableMemRangeFintype (⇑load)
      have hs : Finset.univ.filter (fun s : State => s ∈ Set.range load) =
          Finset.univ.map load := by
        ext s
        simp
      exact (Finset.sum_filter (p := fun s : State => s ∈ Set.range load)
        (s := Finset.univ) (f := weight)).symm.trans
          (congrArg (fun set => ∑ s ∈ set, weight s) hs)
    _ = _ := by
      rw [Finset.sum_map]
      rfl

end


section

variable {R I E : Type*} [CommSemiring R] [Finite I] [Fintype E] [DecidableEq E] {r n : ℕ}
    (src dst : E → Fin r) (site : I → Fin r) (A : E → Type*) [∀ e, Fintype (A e)]
    (width : E → ℕ) (encode : ∀ e, A e ↪ BitString (width e))
    (run : ∀ u : Fin r, ProcessorSymbols src dst A u → (I → Bool) → R)
    (localExterior : ∀ u symbols x y, (∀ i, site i = u → x i = y i) →
      run u symbols x = run u symbols y)

open scoped Classical in
private noncomputable def encodedNetwork :
    OpenBitNetwork R I (Fin r) (SharedChannelBits src dst width) where
  src b := src b.1.val
  tgt b := dst b.1.val
  site := site
  tensor u bits x := sharedProcessor src dst A width encode u (fun s => run u s x) bits
  tensor_congr u x y h := by
    funext tape
    unfold sharedProcessor
    refine Finset.sum_congr rfl fun s _ => if_congr ?_ rfl rfl
    unfold ProcessorSymbols.Agree
    apply forall_congr' fun e => forall_congr' fun he => forall_congr' fun j => ?_
    rw [h ⟨e, j⟩ he]
  exterior_congr u bits x y h := by
    unfold sharedProcessor
    refine Finset.sum_congr rfl fun s _ => if_congr Iff.rfl (localExterior u s x y h) rfl

omit [DecidableEq E] in
private theorem card_sharedChannelBits (u : Fin r) :
    Fintype.card {b : SharedChannelBits src dst width //
      src b.1.val = u ∨ dst b.1.val = u} =
    ∑ e ∈ Finset.univ.filter (fun e => src e ≠ dst e ∧ (src e = u ∨ dst e = u)), width e := by
  let T := {e // src e ≠ dst e ∧ (src e = u ∨ dst e = u)}
  let eq : {b : SharedChannelBits src dst width // src b.1.val = u ∨ dst b.1.val = u} ≃
      (Σ e : T, Fin (width e.val)) := {
    toFun b := ⟨⟨b.val.1.val, b.val.1.property, b.property⟩, b.val.2⟩
    invFun e := ⟨⟨⟨e.1.val, e.1.property.1⟩, e.2⟩, e.1.property.2⟩
    left_inv _ := rfl
    right_inv _ := rfl }
  rw [Fintype.card_congr eq, Fintype.card_sigma]
  simp only [Fintype.card_fin]
  exact (Finset.sum_subtype _ (by simp) width).symm

end

open scoped Classical in
/-- Replay the contraction of finite channel alphabets on a bounded bit tape. Only wires
joining distinct processors contribute to the width bound. -/
theorem exists_encodedProcessorReplay {R I E : Type*} [CommSemiring R] [Finite I]
    [Fintype E] [DecidableEq E] {r n : ℕ} (src dst : E → Fin r) (site : I → Fin r)
    (A : E → Type*) [∀ e, Fintype (A e)] (width : E → ℕ)
    (encode : ∀ e, A e ↪ BitString (width e))
    (run : ∀ u : Fin r, ProcessorSymbols src dst A u → (I → Bool) → R)
    (localExterior : ∀ u symbols x y, (∀ i, site i = u → x i = y i) →
      run u symbols x = run u symbols y)
    (degree : ∀ u, ∑ e ∈ Finset.univ.filter
      (fun e => src e ≠ dst e ∧ (src e = u ∨ dst e = u)), width e ≤ n / 64)
    (hn : 64 * r ^ 2 ≤ n) :
    ∃ replay : Fin r → (Fin (r * (n / (4 * r))) → Bool) → (I → Bool) → R,
      (∀ u view x y, (∀ i, site i = u → x i = y i) → replay u view x = replay u view y) ∧
      ∀ x, (∑ tape : ProcessorLink r × Fin (n / (4 * r)) → Bool,
        ∏ u : Fin r, replay u (ProcessorLink.view u tape) x) =
        ∑ symbols : (∀ e, A e), ∏ u : Fin r, run u (fun e => symbols e.val) x := by
  let N := encodedNetwork src dst site A width encode run localExterior
  have degreeN (u : Fin r) : Fintype.card {b // N.src b = u ∨ N.tgt b = u} ≤ n / 64 :=
    (card_sharedChannelBits src dst width u).le.trans (degree u)
  obtain ⟨eval, evalLocal, evalExact⟩ := N.exists_processorTapeReplay degreeN hn
  refine ⟨eval, evalLocal, fun x => (evalExact x).trans ?_⟩
  simpa only [N, TensorNetwork.contraction, Finset.sum_apply, Finset.prod_apply, encodedNetwork]
    using sum_prod_sharedProcessor src dst A width encode (fun u s => run u s x)

end Cslib.Circuits.Frontier

namespace Cslib.Circuits.Frontier

private def mixedDst (e : Bool) : Fin 2 := if e then 0 else 1
private def mixedAlphabet (e : Bool) := if e then Fin 2 else Fin 3
private def mixedWidth (e : Bool) : ℕ := if e then 5 else 2

private instance (e : Bool) : Fintype (mixedAlphabet e) := by
  cases e <;> exact inferInstanceAs (Fintype (Fin _))

private def mixedCode (e : Bool) : mixedAlphabet e ↪ BitString (mixedWidth e) := by
  cases e
  · exact (Fin.castLEEmb (by decide : 3 ≤ 2 ^ 2)).trans (BitString.equivFin 2).symm.toEmbedding
  · exact (Fin.castLEEmb (by decide : 2 ≤ 2 ^ 5)).trans (BitString.equivFin 5).symm.toEmbedding

-- The shared ternary wire uses two bits. The five-bit private loop fits because
-- it is summed locally, even though its encoding alone exceeds the four-bit budget.
open scoped Classical in
private example :
    ∃ replay : Fin 2 → (Fin (2 * (256 / (4 * 2))) → Bool) → (Empty → Bool) → ℕ,
      (∑ tape : ProcessorLink 2 × Fin (256 / (4 * 2)) → Bool,
        ∏ u : Fin 2, replay u (ProcessorLink.view u tape) Empty.elim) = 6 := by
  have degree (u : Fin 2) :
      ∑ e ∈ Finset.univ.filter (fun e => 0 ≠ mixedDst e ∧ (0 = u ∨ mixedDst e = u)),
        mixedWidth e ≤ 256 / 64 := by
    decide +revert
  obtain ⟨replay, _, exactReplay⟩ :=
    exists_encodedProcessorReplay (n := 256) (fun _ => 0) mixedDst Empty.elim mixedAlphabet
      mixedWidth mixedCode (fun _ _ _ => (1 : ℕ)) (fun _ _ _ _ _ => rfl) degree (by decide)
  refine ⟨replay, (exactReplay Empty.elim).trans ?_⟩
  simp only [Finset.prod_const_one, Finset.sum_const, nsmul_eq_mul, mul_one,
    Finset.card_univ, Fintype.card_pi, Fintype.prod_bool]
  decide

end Cslib.Circuits.Frontier
