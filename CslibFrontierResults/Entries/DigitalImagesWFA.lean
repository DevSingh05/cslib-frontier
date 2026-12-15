/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Automata.Weighted.Transducer
import CslibFrontier.Computability.Automata.Weighted.Hankel
import CslibFrontier.Computability.Automata.Weighted.DigitalImage
import CslibFrontier.Computability.Automata.Weighted.DigitalImage.Polynomial

/-!
# Collected results: Minimal Hankel-rank WFAs, transducers, and digital images
-/

register_result "culik-kari-wft-closure-and-composition" where
  title := "Closure of weighted finite automata under length-preserving weighted finite \
    transducers and transducer composition"
  topic := "automata theory"
  sources := [
    { paper := CulikKari1997,
      theorem := "Theorem 4.1 (epsilon-free WFT composition, sum and scalar product) and the \
        definition of applying an epsilon-free WFT to a WFA by Kronecker products",
      locator := "Section 4, pp. 611–613" }
  ]
  theorems := [
    Cslib.Automata.Weighted.Rep.applyRep_series,
    Cslib.Automata.Weighted.Rep.compTransducer_series,
    Cslib.Automata.Weighted.Rep.applySeries_compTransducer
  ]
  corollaries := [
    Cslib.Automata.Weighted.RatLe.applySeries,
    Cslib.Automata.Weighted.Rep.IsAveragePreserving.applyRep
  ]
  scope := "Length-preserving weighted finite transducers are modeled directly as linear \
    representations `Rep F (Σ × Γ) P` over a commutative ring `F`, acting on series by summing \
    `T(u, v) * f(u)` over equal-length input words `u`. Proves product-automaton closure \
    (`Rep.applyRep_series`, state space `P × Q`), transducer composition semantics \
    (`Rep.compTransducer_series`), operator compositionality (`Rep.applySeries_compTransducer`), \
    and preservation of `Rep.IsAveragePreserving` under output-balanced transducers between \
    equal-cardinality alphabets. CulikKari1997 (Handbook Vol. 3, Ch. 10) \
    defines the application `M(A)` of an ε-free WFT by Kronecker products (Section 4, p. 611) \
    and proves compositionality as Theorem 4.1 (p. 613); the average-preservation clause for \
    output-balanced transducers is not stated there."

register_result "culik-kari-multiresolution-digital-image-wfa" where
  title := "Multiresolution quadtree consistency and exact finite-grid WFA realization of \
    digital images"
  topic := "automata theory"
  sources := [
    { paper := CulikKari1997,
      theorem := "Equations (3.1)–(3.3): average-preserving multiresolution functions and WFA; \
        Section 2 bi-level images by finite automata",
      locator := "Sections 2–3, pp. 600–605" }
  ]
  theorems := [
    Cslib.Automata.Weighted.DigitalImage.sum_render_subsquare,
    Cslib.Automata.Weighted.DigitalImage.repOfGrid_isAveragePreserving,
    Cslib.Automata.Weighted.DigitalImage.render_repOfGrid_self,
    Cslib.Automata.Weighted.DigitalImage.render_repOfGrid_add,
    Cslib.Automata.Weighted.DigitalImage.render_repOfGrid_le,
    Cslib.Automata.Weighted.DigitalImage.render_repOfGrid_unique
  ]
  corollaries := [
    Cslib.Automata.Weighted.DigitalImage.sum_render_eq,
    Cslib.Automata.Weighted.DigitalImage.render_eq_of_le,
    Cslib.Automata.Weighted.DigitalImage.render_rampX,
    Cslib.Automata.Weighted.DigitalImage.render_shiftLeftX,
    Cslib.Automata.Weighted.DigitalImage.render_shiftHalfX,
    Cslib.Automata.Weighted.DigitalImage.render_sierpinskiDA
  ]
  scope := "Quadtree addressing over `Quadrant` (`sw, nw, se, ne`) bijects length-`k` words with \
    southwest-indexed `2 ^ k × 2 ^ k` pixel grids `Fin (2 ^ k) → Fin (2 ^ k) → F`. Over any \
    commutative ring `F`, average-preserving series preserve `2 ^ d × 2 ^ d` subsquare sums and \
    global pixel sums across resolutions. Over any field `K` with `NeZero (2 : K)`, every finite \
    `2 ^ k × 2 ^ k` picture `P` is realized by the average-preserving quadtree WFA `repOfGrid k P` \
    with exact agreement at resolution `k`, piecewise-constant upsampling at resolutions `k + d`, \
    block-average downsampling at coarser resolutions `j ≤ k`, and uniqueness of coarser \
    resolutions among average-preserving completions. Also verifies dihedral symmetries, 2-state \
    linear ramps, 2-state carry and half-shift WFTs, and the bi-level Sierpiński DFA via \
    `Rep.ofDA`. Deferred: lossy WFA inference/compression heuristics and continuous measure-limit \
    convergence on `[0, 1]²`. CulikKari1997 introduces quadtree \
    addressing and bi-level images by finite automata in Section 2 and average-preserving \
    multiresolution functions and WFA in Section 3, equations (3.1)–(3.3), pp. 603-605; the \
    finite-grid realization `repOfGrid` and its up/downsampling laws are local elaborations."

register_result "culik-kari-polynomial-digital-image-wfa" where
  title := "Arbitrary-degree bivariate polynomial weighted finite automata for digital images"
  topic := "automata theory"
  sources := [
    { paper := CulikKari1997,
      theorem := "Example 3.1 (two-state WFA for a linearly sloping grayness function) and \
        Example 3.2",
      locator := "Section 3, pp. 604–605 and 608" }
  ]
  theorems := [
    Cslib.Automata.Weighted.DigitalImage.card_polyState,
    Cslib.Automata.Weighted.DigitalImage.polyRep_isAveragePreserving,
    Cslib.Automata.Weighted.DigitalImage.polyRep_series,
    Cslib.Automata.Weighted.DigitalImage.render_polyRep
  ]
  corollaries := [
    Cslib.Automata.Weighted.DigitalImage.render_monomialRep,
    Cslib.Automata.Weighted.DigitalImage.render_monomialRep_const,
    Cslib.Automata.Weighted.DigitalImage.render_monomialRep_x_eq_render_rampX,
    Cslib.Automata.Weighted.DigitalImage.render_monomialRep_y_eq_render_rampY,
    Cslib.Automata.Weighted.DigitalImage.render_monomialRep_xy,
    Cslib.Automata.Weighted.DigitalImage.render_monomialRep_xSq,
    Cslib.Automata.Weighted.DigitalImage.render_monomialRep_ySq,
    Cslib.Automata.Weighted.DigitalImage.hankelRank_polyRep_le
  ]
  scope := "Over any field `K` of characteristic zero (`[Field K] [CharZero K]`) and any total \
    degree `d : ℕ`, constructs the explicit average-preserving WFA `polyRep d c` on the \
    `(d + 1) * (d + 2) / 2`-state space `PolyState d` (equivalent to `{(i, j) | i + j ≤ d}`) \
    whose rendering at every resolution `k` and pixel `(x, y)` equals the exact dyadic subsquare \
    average integral of `∑ c_{i,j} x^i y^j`. Recovers constants (`d = 0`), linear ramps (`rampX`, \
    `rampY` at `d = 1`), bilinear (`x * y`), and quadratic (`x²`, `y²`) closed forms, and bounds \
    the Hankel rank by `(d + 1) * (d + 2) / 2`. CulikKari1997 treats only the \
    degree-1 case (Examples 3.1–3.2, pp. 604–605, 608); the arbitrary-degree construction \
    generalizes it."

register_result "fliess-minimal-linear-representation" where
  title := "Fliess's minimal linear representation theorem from finite Hankel rank"
  topic := "automata theory"
  sources := [
    { paper := Fliess1974,
      theorem := unverified,
      locator := unverified },
    { paper := FijalkowLagardeOhlmann2018,
      theorem := unverified,
      locator := unverified }
  ]
  theorems := [
    Cslib.Automata.Weighted.Series.exists_minimal_rep,
    Cslib.Automata.Weighted.Series.hankelRank_ne_top_iff_exists_rep,
    Cslib.Automata.Weighted.Series.hankelRank_eq_finrank_hankelRowSpace
  ]
  corollaries := [
    Cslib.Automata.Weighted.Rep.hankelRank_le,
    Cslib.Automata.Weighted.Series.hankelRank_eq_finrank_of_finiteDimensional
  ]
  scope := "Completes Fliess's theorem (Fliess1974) over any field `K` and arbitrary alphabet `Ω` \
    (extending `Rep.cRank_hankel_le`): a series `f : List Ω → K` has finite Hankel rank `n` (in \
    `ℕ∞`, via `Matrix.eRank`) if and only if it is realized by a finite-state linear \
    representation, its Hankel row space (spanned by all left shifts) has finite dimension `n`, \
    and choosing a basis constructs an `n`-state minimal linear representation realizing `f` \
    whose state suffix series all belong to `f.hankelRowSpace`. FijalkowLagardeOhlmann2018 is \
    retained as a secondary expository source reflecting the proof structure. Primary PDFs for \
    Fliess1974 and FijalkowLagardeOhlmann2018 were not locally inspected in this change, so \
    internal theorem numbers and locators remain unverified."

register_result "culik-kari-minimal-hankel-digital-image-wfa" where
  title := "Minimal Hankel-rank average-preserving WFA realization for digital images and \
    picture-language bridge"
  topic := "automata theory"
  sources := [
    { paper := CulikKari1997,
      theorem := "Inference algorithm and the finite-dimension characterization of WFA-definable \
        images; Example 3.2",
      locator := "Section 3, pp. 607–608" }
  ]
  theorems := [
    Cslib.Automata.Weighted.DigitalImage.exists_minimal_averagePreserving_rep,
    Cslib.Automata.Weighted.DigitalImage.hankelRowSpace_gridSeries,
    Cslib.Automata.Weighted.DigitalImage.hankelRank_gridSeries_eq_finrank_subblocks,
    Cslib.Automata.Weighted.DigitalImage.exists_minimal_averagePreserving_rep_grid
  ]
  corollaries := [
    Cslib.Automata.Weighted.DigitalImage.hankelRank_gridSeries_const_eq_one,
    Cslib.Automata.Weighted.DigitalImage.hankelRank_rampX,
    Cslib.Automata.Weighted.DigitalImage.hankelRank_rampY,
    Cslib.Automata.Weighted.DigitalImage.card_gridState,
    Cslib.Automata.Weighted.DigitalImage.gridOfPicture_rectangleToPicture,
    Cslib.Automata.Weighted.DigitalImage.pictureOfGrid_render_pictureRep,
    Cslib.Automata.Weighted.DigitalImage.render_pictureRep_flipV,
    Cslib.Automata.Weighted.DigitalImage.pictureRep_series_eq_sum_indicator
  ]
  scope := "Applies Fliess's minimal linear representation theorem to average-preserving digital \
    images over a field `K`: shows that minimal Hankel-rank representations of average-preserving \
    series are automatically average-preserving (`exists_minimal_averagePreserving_rep`), \
    identifies the Hankel row space of `gridSeries k P` with the span of its quadtree subblock \
    shifts, and under `[NeZero (2 : K)]` yields a minimal-state average-preserving WFA realizing \
    every `2 ^ k × 2 ^ k` finite picture `P` (`exists_minimal_averagePreserving_rep_grid`) with \
    exact state count `hankelRank (gridSeries k P) ≤ Fintype.card (GridState k)`. Under \
    `[NeZero (2 : K)]`, proves exact Hankel rank `1` for nonzero constant images \
    (`hankelRank_gridSeries_const_eq_one`) and `2` for `rampX`/`rampY` (`hankelRank_rampX`, \
    `hankelRank_rampY`), strictly separating minimal WFAs from `repOfGrid` for `k ≥ 1`, and \
    establishes the exact coordinate-reversing bijection and indicator-WFA recovery bridge to \
    `Cslib.Picture` and `Cslib.WangTile.Rectangle` (`gridOfPicture_rectangleToPicture`). \
    CulikKari1997 states (Section 3, pp. 607–608, citing its references [7, 10]) that an image \
    is defined by a `d`-state WFA iff its zoomed subsquare images span a space of dimension \
    `d`, and that the inference algorithm yields a minimal ap-WFA; Example 3.2 gives the \
    2-state slope."
