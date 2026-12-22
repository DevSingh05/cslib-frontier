/-
Copyright (c) 2026 Dev Pratap Singh. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dev Pratap Singh
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.LinearAlgebra.Tensor.Value
public import CslibFrontier.Probability.Entropy

/-!
# The laser method without penalty, as a named statement

The *laser method* of [Coppersmith and Winograd][CoppersmithWinograd1990], in the form of
[Le Gall][LeGall2014], Theorem 4.1, bounds the value of a tensor with a tight block decomposition
from below by the values of its blocks. This file states its zero-penalty case as a proposition,
`Cslib.Circuits.Arithmetic.MatrixMultiplication.LaserMethodZeroPenalty K`, over a field `K`. It
is **not proved here**: results that use it take it as a hypothesis and carry `_of_laserMethod…`
in their names. Proving it is the remaining step of the formalization.

## The source statement

[Le Gall][LeGall2014], Theorem 4.1: *Let `t` be a trilinear form, and `D` be a decomposition of
`t` with tight support `S ⊆ ℤ × ℤ × ℤ` and component set `{t(s)}_{s ∈ S}`. Then, for any
`P ∈ D(S)` and any `ρ ∈ [2, 3]`,*
`log(V_ρ(t)) ≥ ∑_{ℓ=1}^{3} H(P_ℓ) / 3 + ∑_{s ∈ S} P(s) log(V_ρ(t(s))) − Γ_S(P).`
Here (§2.2, §3) a decomposition writes each of the three spaces as a direct sum `⊕_i U_i` over a
finite set of integers and `t = ∑ t(i, j, k)` with `t(i, j, k) ∈ U_i ⊗ V_j ⊗ W_k`; the support `S`
is the set of nonzero components; `S` is *tight* if `i + j + k` is constant on `S`
(Definition 3.1); `D(S)` is the set of probability distributions on `S`, `P_ℓ` are the marginals,
and `Γ_S(P) = max_Q H(Q) − H(P)` over all `Q ∈ D(S)` with the same three marginals as `P`
(Definition 3.3). The value `V_ρ` is Definition 2.1 (see `Cslib.Tensor.LeLogValue`).

## The formal statement

`LaserMethodZeroPenalty K` is Theorem 4.1 for the case `Γ_S(P) = 0`, for decompositions along the
bases of the three spaces:

* the parts of the three bases are the fibres of label functions `lx : X → I`, `ly : Y → J`,
  `lz : Z → L` into finite types, and the components are the blocks `Cslib.Tensor.levelBlock`;
* tightness (`Cslib.Circuits.Arithmetic.MatrixMultiplication.IsTight`) asks for injective maps
  `a`, `b`, `c` of the labels into `ℤ` with `a i + b j + c k = 0` on every nonzero coefficient.
  This is Le Gall's condition after relabelling: his labels are integers with `i + j + k = d`
  on `S`, so take `a = b = id` and `c = id − d`; conversely the images of `a`, `b`, `−c` are
  integer labels with constant sum `0`. It is also the original condition of
  [Coppersmith and Winograd][CoppersmithWinograd1990];
* `P` is a distribution on label triples whose support consists of nonzero blocks, and the
  hypothesis `Γ_S(P) = 0` is stated as: every distribution `Q` on nonzero blocks with the three
  marginals of `P` has `H(Q) ≤ H(P)` (entropy `Cslib.Probability.PMF.entropy`, in bits);
* the block values enter through lower bounds `v s ≤ log₂ V_ρ(t(s))`
  (`Cslib.Tensor.LeLogValue`) for the blocks of positive probability, and the conclusion is
  `(H(P₁) + H(P₂) + H(P₃)) / 3 + ∑ P(s) v(s) ≤ log₂ V_ρ(t)`.

Blocks of probability `0` contribute `0` to the source's sum, so only blocks with `P(s) > 0` need
a bound. The statement is a special case of Theorem 4.1 (bases instead of arbitrary direct-sum
decompositions, `Γ_S(P) = 0`, lower bounds for the values in place of the values themselves). It
also uses `Cslib.Tensor.LeLogValue`, the supremum of `log₂ V_{ρ,N}` over `N`, in place of
`log₂` of the limit `V_ρ`: by Fekete's lemma the limit equals the supremum, because witnesses
`e · ⟨m, m, m⟩` multiply under tensor products. With that identification, which is not
formalized, `LaserMethodZeroPenalty K` follows from Theorem 4.1 over `K`. The base of the
logarithm does not matter, since entropies and values scale together.

The positive cases of interest are the *product-form* distributions, which have `Γ_S(P) = 0` by
`Cslib.Probability.PMF.entropy_le_entropy_of_eq_mul_mul`; these include the Coppersmith–Winograd
analysis of the square of their tensor ([Coppersmith and Winograd][CoppersmithWinograd1990];
[Le Gall][LeGall2014], §5.1) and the `W`-tensor bounds of [Singh][Singh2026WRate], §5.

## Main definitions

* `Cslib.Circuits.Arithmetic.MatrixMultiplication.IsTight`: tightness of a block decomposition.
* `Cslib.Circuits.Arithmetic.MatrixMultiplication.LaserMethodZeroPenalty`: the zero-penalty laser
  method, [Le Gall][LeGall2014], Theorem 4.1 with `Γ_S(P) = 0`.

## References

* [F. Le Gall, *Powers of tensors and fast matrix multiplication*][LeGall2014], Definitions 2.1,
  3.1, 3.3 and Theorem 4.1
* [D. Coppersmith, S. Winograd, *Matrix multiplication via arithmetic
  progressions*][CoppersmithWinograd1990]
* [D. P. Singh, *The rate of conversion of W-tensors into matrix
  multiplication*][Singh2026WRate], §5
-/

public section

namespace Cslib.Circuits.Arithmetic.MatrixMultiplication

open Cslib.Tensor Cslib.Probability.PMF

/-- A block decomposition of `T` along the label functions `lx`, `ly`, `lz` is **tight** if
there are injective maps `a`, `b`, `c` of the labels into `ℤ` with `a i + b j + c k = 0` at every
nonzero coefficient of `T` ([Le Gall][LeGall2014], Definition 3.1, after relabelling;
[Coppersmith and Winograd][CoppersmithWinograd1990]). -/
@[expose] def IsTight {K X Y Z I J L : Type*} [Zero K] (lx : X → I) (ly : Y → J) (lz : Z → L)
    (T : Tensor K X Y Z) : Prop :=
  ∃ (a : I → ℤ) (b : J → ℤ) (c : L → ℤ), Function.Injective a ∧ Function.Injective b ∧
    Function.Injective c ∧ ∀ x y z, T x y z ≠ 0 → a (lx x) + b (ly y) + c (lz z) = 0

/-- **The laser method without penalty** ([Le Gall][LeGall2014], Theorem 4.1, in the case
`Γ_S(P) = 0`), over the field `K`, for decompositions along bases. For every tensor `T` with a
tight block decomposition along `lx`, `ly`, `lz`, every distribution `P` on label triples
supported on nonzero blocks such that every distribution `Q` on nonzero blocks with the same
three marginals has `H(Q) ≤ H(P)`, every `ρ ∈ [2, 3]`, and every family of lower bounds
`v s ≤ log₂ V_ρ(T_s)` for the blocks `T_s` with `P(s) > 0`:
`(H(P₁) + H(P₂) + H(P₃)) / 3 + ∑_s P(s) v(s) ≤ log₂ V_ρ(T)`.

This proposition is a hypothesis of the results that use it; it is not proved in the library.
See the module docstring for its relation to the source. -/
@[expose] def LaserMethodZeroPenalty (K : Type*) [Field K] : Prop :=
  ∀ ⦃X Y Z I J L : Type⦄ [Fintype X] [Fintype Y] [Fintype Z] [Fintype I] [Fintype J]
    [Fintype L] [DecidableEq I] [DecidableEq J] [DecidableEq L]
    (T : Tensor K X Y Z) (lx : X → I) (ly : Y → J) (lz : Z → L), IsTight lx ly lz T →
    ∀ P : PMF (I × J × L), (∀ s, P s ≠ 0 → levelBlock lx ly lz s T ≠ 0) →
      (∀ Q : PMF (I × J × L), (∀ s, Q s ≠ 0 → levelBlock lx ly lz s T ≠ 0) →
        Q.map Prod.fst = P.map Prod.fst →
        Q.map (Prod.fst ∘ Prod.snd) = P.map (Prod.fst ∘ Prod.snd) →
        Q.map (Prod.snd ∘ Prod.snd) = P.map (Prod.snd ∘ Prod.snd) → entropy Q ≤ entropy P) →
      ∀ ρ : ℝ, 2 ≤ ρ → ρ ≤ 3 → ∀ v : I × J × L → ℝ,
        (∀ s, P s ≠ 0 → LeLogValue ρ (levelBlock lx ly lz s T) (v s)) →
        LeLogValue ρ T ((entropy (P.map Prod.fst) + entropy (P.map (Prod.fst ∘ Prod.snd)) +
          entropy (P.map (Prod.snd ∘ Prod.snd))) / 3 + ∑ s, (P s).toReal * v s)

end Cslib.Circuits.Arithmetic.MatrixMultiplication
