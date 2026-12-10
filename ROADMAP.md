# Roadmap: toward a Mathlib valuation-theory submission

This file plans how the repository grows from the fundamental inequality into
a larger body of valuation theory intended for Mathlib. It is a plan, not a
record of finished work: Stages 1 and 2, and the equality part of Stage 3, are
done. The long-term target is the theory of the defect and of tame extensions,
following Kuhlmann's book.

Two rules hold for every stage.

- Everything is built on Mathlib's `ValuativeRel` / `ValuativeExtension` /
  `ValueGroupWithZero` API at the pin (Lean `v4.36.0-rc1`, Mathlib
  `7bb03b4c5313d552989ba5b1c6d3f0f436f65d73`). Nothing imports or restates
  Tau Ceti declarations. Where a Tau Ceti result covers a special case (for
  example `TauCeti.ramificationIndex_mul_inertiaDegree` for nonarchimedean local
  fields), the statement here is proved from Mathlib alone, in greater
  generality, and the overlap is noted rather than imported.
- Each stage builds on the pin, has no `sorry`, adds no axioms beyond
  `propext`, `Classical.choice` and `Quot.sound`, and leaves existing
  statements unchanged.

Declaration names follow the Mathlib-consistent names introduced in #5
(see "Naming and notation"). Until #5 merges, main uses the old names.

[`ROADMAP_NODE.md`](ROADMAP_NODE.md) remains the contract for Stage 1 (the
Tau Ceti node draft). Its scope boundary is the boundary of Stage 1; the
stages below are the work beyond it.

Paths below are relative to the Mathlib checkout at the pin. "Not found" means
a search of that checkout found no declaration with the stated content; it is
not a claim that the result is absent from every branch or open PR.

Difficulty: **S** (a few hundred lines), **M** (one substantial file),
**L** (several files, new API), **XL** (a project of its own).

## Overview

| Stage | Content | Status | Difficulty |
| --- | --- | --- | --- |
| 1 | `e`, `f`, towers, fundamental inequality; Artin–Schreier defect example for every prime | done | — |
| 2 | Contrast example `ℚ_p(√p)`: `e = 2`, `f = 1`, `e f = [L:K]` | done | M |
| 3 | Defectless equality `e f = [L:K]` over complete discretely valued fields | done (equality) | L |
| 4 | Henselian valued fields: uniqueness of extension, henselization (Kuhlmann §7.8, Ch. 9) | done (4A–4D) | XL |
| 5 | Ostrowski's sum `∑ eᵢ fᵢ ≤ [L:K]` over all extensions (Kuhlmann §7.9) | done | L |
| 6 | Defect: definition, defectless extensions and fields, Lemma of Ostrowski (Kuhlmann Ch. 11) | 6A done; 6B planned | L–XL |
| 7 | Ramification theory: decomposition, inertia, ramification fields (Kuhlmann Ch. 7) | 7A done; 7B §7.5 done, §7.7 partial (Lemma 7.32 pending) | XL |
| 8 | Tame and purely wild extensions, tame fields (Kuhlmann Ch. 13); long-term target | planned | XL |
| 9 | Upstreaming to Mathlib | planned, runs alongside 2–8 | — |

## Stage 1: the fundamental inequality (done)

- **Statement.** For a finite `ValuativeExtension K L` of fields,
  `ramificationIdx K L * inertiaDeg K L ≤ Module.finrank K L`
  (`ramificationIdx_mul_inertiaDeg_le_finrank`, alias `fundamental_inequality`;
  Kuhlmann, Lemma 6.13), with both invariants positive, multiplicative in
  towers (Lemma 6.16), and `e = f = 1` exactly for immediate extensions.
- **Where.** `FundamentalInequality.lean`; contract in `ROADMAP_NODE.md`.
- **Examples.** `Examples/ArtinSchreierDefect/` proves, for every prime `p`,
  that `X^p - X - t⁻¹` over the perfect hull of `𝔽_p((t))` gives an extension
  with `[L:K] = p`, a unique extension of the valuation, and `e = f = 1`: a
  defect extension with Ostrowski sum `1 < p`.
- **Bridge.** `Examples/Bridge/Completeness.lean` has
  `ValuativeRel.IsRankLeOne.of_finiteDimensional`,
  `ValuativeRel.IsNontrivial.of_valuativeExtension`,
  `unique_valuativeRel_of_complete` (over a complete nonarchimedean normed base,
  a compatible rank-at-most-one relation is the one given by the spectral norm),
  and Ostrowski-sum helpers for the unique-extension case (`Extensions`,
  `extensionWeight`, `sum_le_finrank_of_unique`).
- **Mathlib used.** `Mathlib/RingTheory/Valuation/ValuativeRel/Basic.lean`
  (`ValuativeRel`, `ValuativeExtension`, `ValueGroupWithZero`,
  `mapValueGroupWithZero`, `mapValueGroupWithZero_strictMono`, `IsRankLeOne`,
  `IsNontrivial`, `IsDiscrete`), `Mathlib/RingTheory/Valuation/Extension.lean`
  (`Valuation.HasExtension`), `Mathlib/Analysis/Normed/Unbundled/SpectralNorm.lean`
  (`spectralNorm_unique_field_norm_ext`), `Mathlib/RingTheory/Valuation/RankOne.lean`.

## Stage 2: the contrast example `ℚ_p(√p)` (done)

- **Statement.** For `L = ℚ_p(√p)`, i.e. `ℚ_[p]` adjoined a root of `X² - p`,
  with the valuation extending the `p`-adic one: `[L:K] = 2`, `e = 2`, `f = 1`,
  so `e f = [L:K]` and the extension has no defect.
- **Proof plan.** Irreducibility of `X² - p` from Eisenstein at `p`. The
  extended valuation is unique (Stage 1 bridge, via the spectral norm). Then
  `v(√p)² = v(p)` and `v(p)` generates `v(ℚ_pˣ)`, so `v(√p)` is not in the image
  and `e ≥ 2`. The fundamental inequality gives `e f ≤ 2`, hence `e = 2` and
  `f = 1`. No general equality theorem is imported or used.
- **Mathlib found.** `Mathlib/NumberTheory/Padics/ValuativeRel.lean`
  (`ValuativeRel`-compatible `ℚ_[p]` with `IsNontrivial`, `IsRankLeOne`,
  `IsValuativeTopology`), and `IsNonarchimedeanLocalField ℚ_[p]` in
  `Mathlib/NumberTheory/Padics/LocalField.lean`; `Polynomial.IsEisensteinAt.irreducible` in
  `Mathlib/RingTheory/Polynomial/Eisenstein/Basic.lean`;
  `Mathlib/RingTheory/Polynomial/Eisenstein/Criterion.lean`
  (`irreducible_of_eisenstein_criterion`); `IsDiscreteValuationRing ℤ_[p]` in
  `Mathlib/NumberTheory/Padics/PadicIntegers.lean`.
- **Implemented.** `Examples/PadicSqrtP/` builds the spectral `ValuativeRel`,
  proves uniqueness, and computes the two invariants from the fundamental
  inequality without a general equality theorem.
- **Difficulty.** M. Offered by Demetrios Chiuratto Agourakis.
- **Role.** First instance of Stage 3, and a test case that the Stage 3
  statement must reproduce.

## Stage 3: the defectless equality over complete discretely valued fields (done: equality)

- **Statement.** If `K` is complete for a discrete (rank-one, `IsDiscrete`)
  valuation and `L/K` is finite, then
  `ramificationIdx K L * inertiaDeg K L = Module.finrank K L`.
  No separability, local compactness, or finite residue field is assumed.
- **Proof plan.** The completeness argument of Serre, *Local Fields*,
  Ch. II §2: with `π` a
  uniformizer of `L` and `u₁, …, u_f` lifting a residue basis, the products
  `uⱼ πⁱ` (`0 ≤ i < e`) are linearly independent (Stage 1, Lemma 6.12) and span
  `𝒪[L]` over `𝒪[K]` by successive approximation, which uses completeness of
  `K`. Steps:
  1. The extension of the valuation to `L` is unique, and `L` is complete
     (Stage 1 bridge; spectral norm).
  2. `IsDiscrete K` and finite index give `IsDiscrete L`.
  3. Spanning by successive approximation, giving the equality.
  4. Bridge lemma: when `𝒪[K]` and `𝒪[L]` are DVRs, `ramificationIdx K L` and
     `inertiaDeg K L` agree with `Ideal.ramificationIdx` and
     `Ideal.inertiaDeg` of the maximal ideals. This connects the valuative and
     ideal-theoretic APIs.
- **Implemented.** The equality is proved in
  `FundamentalInequality/DiscreteComplete.lean`
  (`ramificationIdx_mul_inertiaDeg_eq_finrank`), by successive approximation
  over `K` without steps 1 and 2; `Examples/PadicSqrtP/Stage3.lean` checks it
  on `ℚ_p(√p)`. The bridge lemmas of step 4 (`inertiaDeg_eq_ideal_inertiaDeg`
  in arbitrary rank, and `ramificationIdx_eq_ideal_ramificationIdx` in the DVR
  case) are now implemented in `FundamentalInequality/Ostrowski/IdealBridge.lean`
  and `FundamentalInequality/Ostrowski/Equality.lean`.
- **Mathlib found.**
  - `Mathlib/Analysis/Normed/Unbundled/SpectralNorm.lean`:
    `spectralNorm_unique_field_norm_ext`, `spectralNorm_extends`, and the
    `completeSpace` instance for a finite-dimensional extension.
  - `Mathlib/Topology/Algebra/Module/FiniteDimension.lean`:
    `FiniteDimensional.complete`.
  - `Mathlib/RingTheory/Valuation/Discrete/Basic.lean`:
    `Valuation.valuationSubring_isDiscreteValuationRing` (needs a cyclic value
    group); `Mathlib/RingTheory/Valuation/DiscreteValuativeRel.lean`.
  - `Mathlib/NumberTheory/LocalField/Basic.lean`: `IsNonarchimedeanLocalField`,
    with instances `IsDiscreteValuationRing 𝒪[K]`, `ValuativeRel.IsDiscrete K`,
    `CompleteSpace K`, `IsAdicComplete 𝓂[K] 𝒪[K]`, and
    `valueGroupWithZeroIsoInt`. Stage 3 specializes to local fields through
    these instances.
  - `Mathlib/RingTheory/RamificationInertia/Ramification.lean`
    (`Ideal.ramificationIdx`), `.../Inertia.lean` (`Ideal.inertiaDeg`),
    `.../Basic.lean` (`Ideal.sum_ramification_inertia_eq_finrank`: for
    `S` finite flat over a domain `R`, `∑ e f = finrank R S`).
  - `Mathlib/RingTheory/DedekindDomain/IntegralClosure.lean`:
    `IsIntegralClosure.finite` and `IsIntegralClosure.isDedekindDomain`.
- **Missing.** Finiteness of `𝒪[L]` over `𝒪[K]` for an inseparable `L/K`:
  `IsIntegralClosure.finite` assumes `Algebra.IsSeparable K L`. The direct
  approximation argument avoids this. The alternative route through
  `Ideal.sum_ramification_inertia_eq_finrank` needs `Module.Finite 𝒪[K] 𝒪[L]`,
  so it covers only the separable case unless that finiteness is proved
  separately.
- **Difficulty.** L.
- **Overlap.** For local fields this is the statement of
  `TauCeti.ramificationIndex_mul_inertiaDegree`. The result here is proved from
  Mathlib alone and is more general; the comparison is a note, not a lemma.

## Kuhlmann as the guiding reference for Stages 4–8

From Stage 4 on, the order of definitions and proofs follows Kuhlmann's
*Valuation Theory*, the source already used for Lemmas 6.12, 6.13 and 6.16.
The long-term target is the theory of the defect and of tame extensions
(Kuhlmann, Chapters 11 and 13).

Chapter, section and result numbers below were checked against the chapter
files on <https://www.fvkuhlmann.de/Fvkbook.htm> (versions of July 14, 2011,
the ones linked there today). The author warns that numbering in the draft is
not final, so every citation names the result as well as its number. The
book's public table of contents (chapters used here):

| Chapter | Title | Used in |
| --- | --- | --- |
| 6 | Valued field extensions | Stage 1 (§6.3 Valuation independence) |
| 7 | Ramification theory | Stages 4, 5, 7 |
| 9 | Hensel's Lemma | Stage 4 |
| 11 | Defect | Stage 6 |
| 13 | The tame and the wild valuation theory | Stage 8 |
| 14 | Extremality, maximality, and defectless fields | beyond Stage 8 |

Kuhlmann defines the defect through the henselization (§11.1) and proves
Ostrowski's sum by passing to henselizations (§7.9). So henselian fields come
first in the order below.

## Stage 4: henselian valued fields (done: 4A–4D)

Stage 4A defines `ValuativeRel.IsHenselian` through `HenselianLocalRing 𝒪[K]`.
`FundamentalInequality/Henselian/Complete.lean` identifies the maximal-ideal-adic
topology with the valuation topology on the ring of integers in the discrete,
rank-at-most-one case. It deduces henselianity when the field is complete,
including for the trivial valuation. `PadicSqrtP.isHenselian` applies this to
`ℚ_[p]` for each prime `p`.

Stage 4B (complete) establishes the valuation-extension API: restriction
(`FundamentalInequality/Comap.lean`), the valuation-subring criterion
(`FundamentalInequality/ValuationSubring.lean`), existence of extensions
(`FundamentalInequality/ExtensionExistence.lean`), the equivariant dictionary
(`FundamentalInequality/ExtensionDictionary.lean`: `ValuativeRel.valuationSubringEquiv`,
`ValuativeRel.extensions`, `ValuationSubring.lyingOver`, `ValuativeRel.extensionsEquivLyingOver`,
`Nonempty` instances, the Galois actions on both sides, equivariance, and the
decomposition-subgroup characterization `ValuativeRel.mem_decompositionSubgroup_iff`),
and conjugacy (`FundamentalInequality/Conjugacy.lean`: center determination and
incomparability for algebraic extensions — Kuhlmann, Lemma 6.50 and Corollary 6.59;
uniqueness for purely inseparable extensions — Corollary 6.57; and Galois conjugacy
for normal extensions of arbitrary degree — Theorem 6.52, both for `ValuationSubring.lyingOver`
and `ValuativeRel.extensions`).

Stage 4C (complete) proves the equivalence of Hensel's Lemma (`ValuativeRel.IsHenselian`,
i.e. `HenselianLocalRing 𝒪[K]`) with unique extension of the valuation to every algebraic
extension (`ValuativeRel.HasUniqueExtensions`) for valuations of arbitrary rank and in all
characteristics:
- `FundamentalInequality/Henselian/Decomposition.lean`: the decomposition-group criterion for
  uniqueness in arbitrary normal extensions (`Subsingleton (A.lyingOver L)` and
  `Subsingleton (ValuativeRel.extensions K L)` iff `decompositionSubgroup K = ⊤`, equivalently
  `∀ σ, ValuativeRel.comap σ = w`; Kuhlmann, §7.1, (7.1), Remark 7.1, and Theorem 6.52).
- `FundamentalInequality/Henselian/UniqueExtension.lean`: `ValuativeRel.HasUniqueExtensions`,
  reduction to `AlgebraicClosure K` and to finite Galois extensions, stability under algebraic
  extensions, the separably closed case (Kuhlmann, Lemma 7.33), the embedding characterization
  (Lemma 7.34), and both directions of `ValuativeRel.isHenselian_iff_hasUniqueExtensions`
  (Kuhlmann, Theorem 9.1(3)/(4)), yielding `IsHenselian.subsingleton_extensions`,
  `IsHenselian.of_isSepClosed`, and `IsHenselian.of_algebraic` in full universe generality.
- `Examples/UniqueExtension.lean` exercises these results on purely inseparable extensions,
  `AlgebraicClosure K`, and algebraic extensions of `ℚ_[p]`.

Stage 4D (complete) develops the decomposition field and henselization for valuations of
arbitrary rank and in all characteristics:
- `FundamentalInequality/Henselian/DecompositionField.lean` and
  `FundamentalInequality/Henselian/DecompositionFieldProps.lean`: Krull-topology closedness of the
  decomposition subgroup (Kuhlmann, Theorem 7.2(a)), the decomposition field
  `ValuationSubring.decompositionField` / `ValuativeRel.decompositionField` inside
  `separableClosure K L` for arbitrary normal algebraic extensions `L/K` (§7.1, (7.10)),
  conjugacy (Corollary 7.4), `Gal(L / Z) = G^d` (§7.1), Lemma 7.9(a)–(f), and restriction to
  normal subextensions (Lemma 7.10).
- `FundamentalInequality/Henselian/Henselization.lean`: `ValuativeRel.henselization w` (the
  decomposition field `(K̃|K, w)^d` inside `AlgebraicClosure K`, §7.8) and the canonical bundled
  type `ValuativeRel.Henselization K`, henselianity and separability, conjugacy and unique
  isomorphism (Lemma 7.35), minimality and unique embeddings in `AlgebraicClosure K` (Lemma 7.36),
  `IsHenselian K ↔ henselization w = ⊥` (Corollary 7.37), and `(E, w)^h = E ⊔ K^h`
  (Corollary 7.40).
- `FundamentalInequality/Henselian/UniversalProperty.lean` and
  `FundamentalInequality/Henselian/IsHenselization.lean`: relative separable closure in any
  henselian extension is henselian (Corollary 7.38), the universe-polymorphic predicate
  `ValuativeRel.IsHenselization`, its equivalence with isomorphism to `(K̃|K, w)^d`, the full
  universe-polymorphic universal property into arbitrary henselian valuative extensions
  (Theorem 7.39), uniqueness up to unique valuation-preserving `K`-isomorphism, and the converse
  characterization `IsHenselization.of_universal`.
- `FundamentalInequality/Henselian/Approximation.lean`,
  `FundamentalInequality/Henselian/ImmediateFinite.lean`, and
  `FundamentalInequality/Henselian/Immediate.lean`: simultaneous residue approximation on the
  integral closure (Lemma 6.60), unique root-value lemma (Lemma 5.6(d)), immediacy of the
  decomposition field for finite and arbitrary-degree normal extensions via Ax's argument
  (Lemma 7.12, Remark 7.43), and immediacy of every henselization (Theorem 7.42).
- `Examples/Henselization.lean` exercises Corollary 7.37, Theorem 7.39 (on `ℚ ↪ ℚ_[p]`),
  Theorem 7.42, and uniqueness up to unique isomorphism.

- **Statement.** Kuhlmann calls `K` henselian when the valuation extends
  uniquely to every algebraic extension (§7.8; Lemma 7.33 reduces this to finite
  Galois extensions). The target equivalence is with `𝒪[K]` being a henselian
  local ring. The henselization `Kʰ` is the decomposition field of `K̃/K`, and
  it is an immediate separable algebraic extension (Theorem 7.42). Complete
  rank-one fields are henselian.
- **Kuhlmann.** §7.8 "Henselian fields and henselizations"; Chapter 9
  "Hensel's Lemma", §9.1 "Equivalent forms of Hensel's Lemma", §9.2 "Henselian
  fields".
- **Mathlib found.**
  - `Mathlib/RingTheory/Henselian.lean`: `HenselianRing`, `HenselianLocalRing`,
    `HenselianLocalRing.TFAE`, `IsAdicComplete.henselianRing`.
  - `Mathlib/NumberTheory/Padics/Hensel.lean`: `hensels_lemma` for `ℤ_[p]`.
  - `Mathlib/Analysis/Normed/Field/Krasner.lean`: `IsKrasner`,
    `IsKrasner.of_completeSpace_of_normal`.
  - `Mathlib/Analysis/Normed/Unbundled/SpectralNorm.lean`: uniqueness of the
    extended norm over a complete base (already used in Stage 1's bridge).
  - `Mathlib/RingTheory/Valuation/RamificationGroup.lean`:
    `ValuationSubring.decompositionSubgroup`, which Kuhlmann's construction of
    the henselization as a decomposition field needs.
- **Remaining.** None (Stages 4A–4D are complete; Stage 5 is next).
- **Difficulty.** XL for the full stage.

## Stage 5: Ostrowski's sum over all extensions (done)

Stage 5 is complete for valuations of arbitrary rank, in all characteristics, and in full universe
generality (`K : Type u`, `L : Type v`), following Kuhlmann §7.9 and bridging to Mathlib's
ideal-theoretic API for the DVR equality case:

- `FundamentalInequality/Ostrowski/Finite.lean`: surjectivity of restriction in towers
  (`ValuationSubring.restrictLyingOver_surjective`), finiteness of `A.lyingOver L` and
  `ValuativeRel.extensions K L` for finite extensions `L/K` (`ValuationSubring.instFiniteLyingOver`,
  `ValuativeRel.instFiniteExtensions`), and transport equivalences along `L ≃ₐ[K] L'`
  (`ValuationSubring.lyingOverEquivOfAlgEquiv`, `ValuativeRel.extensionsEquivOfAlgEquiv`).
- `FundamentalInequality/Ostrowski/Invariants.lean`: invariance of `ramificationIdx` and
  `inertiaDeg` under valuation-preserving `K`-algebra equivalences and immediate diamonds,
  per-extension wrappers `ValuativeRel.extensionRamificationIdx` and
  `ValuativeRel.extensionInertiaDeg` reusing Stage 1's definitions, and constancy of `e` and `f`
  across all extensions in a normal extension (Kuhlmann, Corollary 6.55).
- `FundamentalInequality/Ostrowski/DoubleCoset.lean` and
  `FundamentalInequality/Ostrowski/LocalDegree.lean`: Kuhlmann's Lemma 7.46 (double cosets
  `Gal(K̃/K') \ Gal(K̃/K) / Gal(K̃/L)`, finiteness, compositum degree sums (7.23) for separable
  `L/K` and (7.22) with `q_i = 1` for separable `K'/K` via `IntermediateField.LinearDisjoint`) and
  Lemma 7.47 (bijection `ValuativeRel.doubleCosetEquivExtensions` with `extensions K L` and local
  henselization identification `finrank_henselization_sup_eq`).
- `FundamentalInequality/Ostrowski/Sum.lean`: Kuhlmann's Corollary 7.48
  (`ValuativeRel.sum_localDegree_eq_finrank`, equation (7.24)), the local inequality (7.25)
  combining Stage 1's fundamental inequality on `L^{h(v)} / K^{h(v)}` with Stage 4D immediacy
  (Theorem 7.42), Theorem 7.49 (`sum_extensionRamificationIdx_mul_extensionInertiaDeg_le_finrank`
  and `Fintype`-free `finsum_extensionRamificationIdx_mul_extensionInertiaDeg_le_finrank`,
  equation (7.26)), the cardinality bounds `ValuativeRel.natCard_extensions_le_finrank` and
  `ValuationSubring.natCard_lyingOver_le_finrank` (Corollary 6.56), Corollary 7.50
  (`ramificationIdx_mul_inertiaDeg_mul_natCard_le_finrank`, equation (7.27)), and the
  unique-extension specialization (7.28).
- `FundamentalInequality/Ostrowski/IdealBridge.lean` and
  `FundamentalInequality/Ostrowski/Equality.lean`: localization at the center
  (`ValuationSubring.isLocalization_atPrime_idealOfLyingOver`, from Lemma 6.50), the bijection
  with primes of `integralClosure A L` (`ValuationSubring.lyingOverEquivPrimesOver`, Lemma 6.58),
  the bridge lemmas `ValuativeExtension.inertiaDeg_eq_ideal_inertiaDeg` (arbitrary rank) and
  `ValuativeExtension.ramificationIdx_eq_ideal_ramificationIdx` (DVR), and DVR Ostrowski equality
  (`sum_extensionRamificationIdx_mul_extensionInertiaDeg_eq_finrank`, separable corollary
  `sum_extensionRamificationIdx_mul_extensionInertiaDeg_eq_finrank_of_isSeparable`, and `finsum`
  variant) via Mathlib's `Ideal.sum_ramification_inertia_eq_finrank`.
- `Examples/Ostrowski.lean` exercises the arbitrary-rank inequality, Corollary 7.50, strict
  inequality `1 < p` on the Artin–Schreier defect family, equality `2 = 2` on `ℚ_[p](√p)`, and
  the general separable DVR equality.

- **Remaining / gaps.** Lemma 7.46(b) with general inseparable `K'/K` (exact factors `q_i` in
  (7.22)) and Lemma 7.46(d) (irreducible factorization over separable `K'`) were not needed for
  Theorem 7.49 and remain optional; arbitrary-rank weak approximation (the alternative route
  without henselizations) is likewise not needed. Stage 6 (defect) is next.

## Stage 6: the defect (6A done; 6B planned)

Stage 6A is complete for valuations of arbitrary rank, in all characteristics, and in full universe
generality (`IsDefectlessIn` and `IsDefectless` for `K : Type u`, `L : Type v`; `defect` for
intermediate fields of `AlgebraicClosure K / K`):

- `FundamentalInequality/Defect/Basic.lean`: rational-valued defect `ValuativeRel.defect`
  (Kuhlmann, §11.1, equation (11.1)), independence of the chosen extension to `AlgebraicClosure K`
  (`defect_eq_of_comap_eq`), `defect_pos`, `one_le_defect` (from (7.25)),
  `localDegree_eq_defect_mul`, `defect_eq_one_iff`, equation (11.2)
  (`sum_defect_mul_eq_finrank`, `finsum_defect_mul_eq_finrank`), Lemma 11.1
  (`localDegree_eq_finrank_of_subsingleton`, `defect_eq_finrank_div_of_subsingleton`,
  `defect_eq_finrank_div_of_isHenselian`, `defect_mul_eq_finrank_of_subsingleton`), Lemma 11.3
  (`localDegree_eq_finrank_sup_of_normal`, `localDegree_eq_of_normal`, `defect_eq_of_normal`,
  `finrank_eq_defect_mul_of_normal`, equation (11.4)), invariance under `K`-algebra equivalences
  (`localDegree_extensionsEquivOfAlgEquiv`, `defect_extensionsEquivOfAlgEquiv`; cf. Lemma 11.2),
  and `localDegree_bot` / `defect_bot`.
- `FundamentalInequality/Defect/Defectless.lean`: `ValuativeRel.IsDefectlessIn` (Kuhlmann, §11.2,
  fundamental equality `∑ᶠ w, e(w) * f(w) = [L : K]`), `isDefectlessIn_iff_sum_eq_finrank`,
  `isDefectlessIn_congr`, `isDefectlessIn_iff_forall_defect_eq_one`, Corollary 11.13
  (`isDefectlessIn_iff_defect_eq_one_of_normal`,
  `isDefectlessIn_iff_defect_eq_one_of_subsingleton`,
  `isDefectlessIn_iff_defect_eq_one_of_isHenselian`), Type-general unique-extension and normal
  specializations, finite Corollary 11.7 (`finrank_eq_one_of_isImmediate_of_isDefectlessIn`), and
  known defectless cases (`isDefectlessIn_self`, `isDefectlessIn_bot`, DVR cases
  `isDefectlessIn_of_isDiscreteValuationRing` /
  `isDefectlessIn_of_isDiscreteValuationRing_of_isSeparable`, and complete-discrete
  `isDefectlessIn_of_completeSpace_of_isDiscrete`).
- `FundamentalInequality/Defect/Tower.lean`: extension restriction and fiber equivalence
  (`restrictExtension`, `extensionsEquivSigma`, `restrictExtension_surjective`), tower
  factorization of Ostrowski's sum, **Lemma 11.6** transitivity (`isDefectlessIn_tower_iff`,
  `IsDefectlessIn.of_tower`, `IsDefectlessIn.tower_top`, `IsDefectlessIn.trans`), **Lemma 11.4**
  multiplicativity of the defect in towers in the unique-extension and henselian cases
  (`defect_tower_of_subsingleton`, `defect_tower_of_isHenselian`), defectless-field class
  `ValuativeRel.IsDefectless` (§11.2) with universe-polymorphic `IsDefectless.isDefectlessIn`,
  **Corollary 11.8** (`isDefectless_iff_forall_normal`,
  `isDefectless_iff_forall_normal_defect_eq_one`), **Lemma 11.9(a)** forward direction
  (`IsDefectless.of_finiteDimensional`), and `IsDefectless.of_completeSpace_of_isDiscrete`.
- `Examples/Defect.lean`: verifies `¬ IsDefectlessIn`, `¬ IsDefectless`, and `d = p > 1` on the
  Artin–Schreier defect family for every prime `p`, and `IsDefectlessIn`, `IsDefectless`, `d = 1`
  on `ℚ_[p](√p)` / `ℚ_[p]`, plus separable DVR tower transitivity.

- **Deferred to Stage 6B (now unblocked w.r.t. the ramification field by Stage 7B §7.5).**
  - Lemma 11.17 (Lemma of Ostrowski: `d(L/K, v) ∈ ℕ` is a power of the characteristic exponent of
    the residue field) and Corollaries 11.18–11.22 (including Lemmas 11.21–11.22 on the
    decomposition, inertia, and ramification fields).
  - Theorem 11.23 (every valued field of residue characteristic `0` is defectless) and
    Corollaries 11.24–11.25.
  - General (non-unique-extension) Lemma 11.4 (requires transporting `henselization` across
    `AlgebraicClosure E ≃ₐ[E] AlgebraicClosure K`), Lemma 11.5 (vector-space defect), and
    Lemma 11.11 / Theorem 11.12 (`K` is defectless iff `K^h` is defectless, plus converse of
    Lemma 11.9(a) and Lemma 11.9(b)).
- **Kuhlmann.** Chapter 11: §11.1 "The (henselian) defect", §11.2 "Defectless
  extensions and defectless fields", §11.3 "The Lemma of Ostrowski", §11.4 "More about
  defectless fields", §11.5 "Examples for non-trivial defect".
- **Mathlib found.** `Module.finrank_mul_finrank`;
  `ValuationSubring.decompositionSubgroup` and
  `ValuationSubring.inertiaSubgroup` in
  `Mathlib/RingTheory/Valuation/RamificationGroup.lean`.
- **Missing.** Any notion of defect or defectless extension or field (no match
  for `defect`, `defectless` or `henselization` in the Mathlib tree).
- **Difficulty.** L for Stage 6A (done). Stage 6B is now unblocked with respect to the
  ramification-field theory (Theorem 7.16 / Theorem 7.19 landed in Stage 7B §7.5), so it is L–XL.

## Stage 7: ramification theory of valued fields (7A done; 7B §7.5 done, §7.7 partial)

Stage 7A is complete in full generality for arbitrary-degree (not necessarily finite),
arbitrary-rank, arbitrary-characteristic normal algebraic valuative extensions `L/K` (separable
or inseparable):

- `FundamentalInequality/Ramification/ResidueNormal.lean`: normality of the residue field
  extension (`ValuativeExtension.instNormalResidueField`) and conjugate lifting
  (`exists_algEquiv_residue_eq_of_aeval_minpoly`, `exists_algEquiv_residue_eq`; Kuhlmann,
  Lemma 6.61).
- `FundamentalInequality/Ramification/Inertia.lean`: the reduction homomorphism
  `ValuativeExtension.residueAutHom` (§7.1, (7.2)), the inertia group
  `ValuationSubring.inertiaGroup` / `ValuativeRel.inertiaGroup` (mapping Mathlib's
  `ValuationSubring.inertiaSubgroup` into `L ≃ₐ[K] L`), kernel identification
  (`ker_residueAutHom`, `map_ker_residueAutHom`), valuation characterization
  (`ValuationSubring.mem_inertiaGroup_iff`, `ValuativeRel.mem_inertiaGroup_iff_valuation_lt`,
  `mem_inertiaGroup_iff_vlt`; (7.3)), `G^i ≤ G^d`, normality in `G^d`
  (`instNormalInertiaSubgroup`, `conj_mem_inertiaGroup_of_mem_decompositionSubgroup`), Krull
  closedness (`isClosed_inertiaGroup`; Theorem 7.2(b)), and conjugacy (`inertiaGroup_smul`;
  Corollary 7.4).
- `FundamentalInequality/Ramification/RamificationGroup.lean`: the ramification group
  `ValuationSubring.ramificationGroup` / `ValuativeRel.ramificationGroup`, the multiplicative
  pairing `ramificationPairingHom` and `ker_ramificationPairingHom` (§7.1, (7.4)–(7.6)),
  characterization `mem_ramificationGroup_iff` / `ValuativeRel.mem_ramificationGroup_iff_vlt`
  ((7.8)), `G^r ≤ G^i ≤ G^d`, normality in `G^d` and `G^i`
  (`instNormalRamificationGroupSubgroupOfDecomposition`,
  `instNormalRamificationGroupSubgroupOfInertia`), Krull closedness (`isClosed_ramificationGroup`;
  Theorem 7.2(c)), and conjugacy (`ramificationGroup_smul`; Corollary 7.4).
- `FundamentalInequality/Ramification/FixedFields.lean`: inertia and ramification fields
  `ValuationSubring.inertiaField`, `ValuationSubring.ramificationField`,
  `ValuativeRel.inertiaField`, `ValuativeRel.ramificationField` inside `separableClosure K L`
  (§7.1, (7.10)), `Z ≤ T ≤ V` (`decompositionField_le_inertiaField`,
  `inertiaField_le_ramificationField`), conjugacy (`inertiaField_smul`, `ramificationField_smul`;
  Corollary 7.4), `fixingSubgroup_inertiaField` (`Gal(L/T) = G^i`) and
  `fixingSubgroup_ramificationField` (`Gal(L/V) = G^r`) for arbitrary normal algebraic `L/K`
  (§7.1), and Galoisness of `T/Z`, `V/Z`, `V/T` (`isGalois_inertiaField_over_decompositionField`,
  `isGalois_ramificationField_over_decompositionField`,
  `isGalois_ramificationField_over_inertiaField`; Lemma 7.6).
- `FundamentalInequality/Ramification/Functorial.lean`: intermediate-field intersections and
  compositum identities for `G^d`, `G^i`, `G^r` and `Z`, `T`, `V`
  (`map_decompositionSubgroup_intermediateField`, `map_inertiaGroup_intermediateField`,
  `map_ramificationGroup_intermediateField`, `decompositionField_intermediateField_restrictScalars`,
  `inertiaField_intermediateField_restrictScalars`,
  `ramificationField_intermediateField_restrictScalars`; Lemma 7.7), and normal-subextension
  inclusions (`map_restrictNormalHom_inertiaGroup_le`,
  `map_restrictNormalHom_ramificationGroup_le`, `lift_inertiaField_le_inf`,
  `lift_ramificationField_le_inf`; Corollary 7.8).
- `FundamentalInequality/Ramification/ResidueSurjective.lean`: surjectivity of the reduction
  homomorphism onto `𝓀[L] ≃ₐ[𝓀[K]] 𝓀[L]` (`ValuativeExtension.residueAutHom_surjective`) and the
  quotient isomorphism `decompositionQuotientInertiaEquiv : G^d / G^i ≃* (𝓀[L] ≃ₐ[𝓀[K]] 𝓀[L])`
  (Theorem 7.13), plus exact restriction to normal subextensions
  (`ValuationSubring.map_restrictNormalHom_inertiaGroup`, `inertiaField_inf_eq_lift`,
  `ValuativeRel.inertiaField_inf_eq_lift`; Lemma 7.14).
- `FundamentalInequality/Ramification/InertiaField.lean` and
  `FundamentalInequality/Ramification/InertiaDegree.lean`: `inertiaFieldGalEquiv : (T ≃ₐ[Z] T) ≃*
  (𝓀[L] ≃ₐ[𝓀[K]] 𝓀[L])`, pure inseparability of `𝓀[L]/𝓀[T]`
  (`isPurelyInseparable_residueField_inertiaField`), equality of value groups `vT = vK`
  (`mapValueGroupWithZero_inertiaField_surjective`), identification of `𝓀[T]` with the relative
  separable closure of `𝓀[K]` in `𝓀[L]` (`isSeparable_residueField_inertiaField`,
  `fieldRange_residueField_inertiaField_eq_separableClosure`), and `[K₁ : K₀] = [𝓀[K₁] : 𝓀[K₀]]`
  and `e(K₁/K₀) = 1` for finite `Z ≤ K₀ ≤ K₁ ≤ T` (`finrank_eq_inertiaDeg_of_le_inertiaField`,
  `ramificationIdx_eq_one_of_le_inertiaField`; Theorem 7.13).
- `Examples/Ramification.lean`: worked checks on trivial extensions, `ℚ_[p](√p) / ℚ_[p]`, the
  Artin–Schreier defect family, and general normal algebraic extensions.

Stage 7B (§7.5, the ramification field) is complete in full arbitrary-degree (normal algebraic),
arbitrary-rank, arbitrary-characteristic generality (with finite-degree specializations where
stated):

- `FundamentalInequality/Ramification/ProPGroup.lean` and `ValueGroupPGroup.lean`: `IsPPrimeGroup`,
  `pPrimeDivisibleClosure`, `IsProPGroup`, `IsProPPrimeGroup` (defined via finite quotients by open
  normal subgroups), `isProPGroup_gal_iff_forall_finiteGalois`, and **Kuhlmann, Lemma 7.15**
  (`isPGroup_valueGroupQuotient_of_isProPGroup`,
  `isPGroup_valueGroupQuotient_of_isPurelyInseparable_residueExpChar`; arbitrary-degree Galois
  pro-`p` or purely inseparable extensions).
- `FundamentalInequality/Ramification/RamificationGroupP.lean` and `RamificationFieldP.lean`:
  **Kuhlmann, Theorem 7.16**
  (`isProPGroup_ramificationGroup`, `isProPGroup_gal_separableClosure_over_ramificationField`,
  `isPGroup_valueGroupQuotient_ramificationField`,
  `isPurelyInseparable_residueField_ramificationField` for arbitrary normal algebraic `L/K`;
  `isPGroup_ramificationGroup`, `exists_finrank_ramificationField_eq_pow` for finite normal `L/K`;
  `ramificationGroup_eq_bot_of_charZero`, `ramificationField_eq_top_of_charZero` for `[CharZero 𝓀[K]]`).
- `FundamentalInequality/Ramification/RamificationTower.lean`: **Kuhlmann, Corollary 7.17**
  (`exists_tower_normal_finrank_eq_residueExpChar`,
  `exists_tower_artinSchreier_or_purelyInseparable` for finite subextensions `V ≤ K₀ ≤ K₁ ≤ L`).
- `FundamentalInequality/Ramification/InertiaPairing.lean`, `RamificationPairing.lean` and
  `RamificationSylow.lean`:
  ramification character pairing `inertiaPairingHom`, `ramificationPairingVHom`, commutativity of
  `Gal(V/T) ≃* G^i/G^r` (`isMulCommutative_gal_ramificationField_over_inertiaField`), pro-`p'`
  property (`isProPPrimeGroup_gal_ramificationField_over_inertiaField`), and **Kuhlmann,
  Lemma 7.18** (`sylow_eq_ramificationGroup_of_finite` for finite normal `L/K`;
  `le_ramificationGroup_of_isProPGroup` for arbitrary normal algebraic `L/K`).
- `FundamentalInequality/Ramification/TameFinite.lean`, `TameAbelian.lean`, `TameCore.lean` and
  `TameQuotient.lean`: **Kuhlmann,
  Theorem 7.19** (`residueField_ramificationField_surjective`, `residueFieldInertiaEquivRamification`,
  `isPPrimeGroup_valueGroupQuotient_ramificationField_over_inertiaField`,
  `valueGroupSubgroup_ramificationField_eq_pPrimeDivisibleClosure`,
  `ramificationPairingVEquiv : Gal(V/T) ≃* Hom(vV/vT, 𝓀[T]ˣ)`,
  `inertiaQuotientRamificationEquivHom : G^i/G^r ≃* Hom(vV/vT, 𝓀[T]ˣ)`,
  `finrank_eq_ramificationIdx_and_inertiaDeg_eq_one_of_subextension`,
  `mem_fixingSubgroup_iff_ramificationPairingVHom_eq_one` for arbitrary normal algebraic `L/K`,
  plus `gal_ramificationField_over_inertiaField_mulEquiv_valueGroupQuotient` when `V/T` is finite).
- `FundamentalInequality/Ramification/RamificationRestrict.lean`, `RamificationProPPrime.lean` and
  `RamificationSynopsis.lean`:
  **Kuhlmann, Lemma 7.20** (`ValuationSubring.map_restrictNormalHom_ramificationGroup`,
  `ValuationSubring.ramificationField_inf_eq_lift`, `ValuativeRel.ramificationField_inf_eq_lift`,
  arbitrary normal algebraic `L/K`) and **Kuhlmann, Corollaries 7.21–7.22**
  (`isProPPrimeGroup_gal_ramificationField_over_decompositionField`,
  `finrank_eq_ramificationIdx_mul_inertiaDeg_mul_natCard_of_le_ramificationField`,
  `isDefectlessIn_of_le_ramificationField`,
  `natCard_extensions_eq_one_of_decompositionField_le`).
- `FundamentalInequality/Ramification/Characters.lean` and `RestrictNormal.lean`: **Kuhlmann,
  Lemma 7.24** (`ramificationPairingLeftHom`, `ramificationPairingLeftHom_injective`),
  **Corollary 7.25** (`ramificationPairing_faithful_right`, `ramificationPairing_faithful_left`),
  and **Lemma 7.26** (`ValuationSubring.restrictToNormalSubfield`,
  `map_restrictToNormalSubfield_{decompositionSubgroup,inertiaGroup,ramificationGroup}_le`,
  `lift_{decompositionField,inertiaField,ramificationField}_le_restrictScalars_inf` in both
  `ValuationSubring` and `ValuativeRel` forms; arbitrary normal algebraic `L/K` and algebraic `L'/K'`).
- `Examples/RamificationField.lean`: trivial and residue-characteristic-zero checks plus generic
  instantiations of every landed §7.5 theorem.

- §7.7 Absolute ramification theory (landed: Theorem 7.27, Lemmas 7.28–7.31), for a henselian
  valued field `K` with the unique extension of the valuation to `AlgebraicClosure K`:
  - `FundamentalInequality/Ramification/Absolute.lean`: `absoluteInertiaField`,
    `absoluteRamificationField` (inertia and ramification field of `AlgebraicClosure K / K`),
    **Kuhlmann, Theorem 7.27** a)–d) (`isGalois_absoluteInertiaField`,
    `isGalois_absoluteRamificationField`, `mapValueGroupWithZero_absoluteInertiaField_surjective`,
    `isSepClosed_residueField_absoluteInertiaField`, `absoluteInertiaFieldGalEquiv`,
    `valueGroupSubgroup_absoluteRamificationField_eq_pPrimeDivisibleClosure`,
    `residueFieldAbsoluteInertiaEquivRamification`,
    `isProPPrimeGroup_gal_absoluteRamificationField_over_absoluteInertiaField`,
    `isProPGroup_gal_separableClosure_over_absoluteRamificationField`), with Lemma 6.44 for
    algebraically closed valued fields as a helper.
  - `AbsoluteProps.lean`: **Lemma 7.28** (`L^i = L.K^i`, `L^r = L.K^r` for algebraic `L/K`),
    **Lemma 7.29** (separability, defectlessness, `[K₁ : K₀] = e f`, `e` prime to `p` below `K^r`),
    **Lemma 7.31** (`(L/K)^i = L ∩ K^i`, `(L/K)^r = L ∩ K^r` for normal `L`).
  - `AbsoluteImmediate.lean`: **Lemma 7.30** (`L^i = L.K^i`, `L^r = L.K^r` for immediate
    extensions of henselian fields).

- **Remaining Stage 7B gaps.**
  - Remark 7.23 (explicit topological isomorphism / Pontryagin-type duality topology on
    `Hom(vV/vT, 𝓀[T]ˣ)`): skipped as non-essential; the algebraic isomorphism `ramificationPairingVEquiv`
    and faithfulness (Lemma 7.24, Corollary 7.25) are proved.
  - §7.7 Lemma 7.32 (`v(L ∩ K^i) = vK`, residue field of `L ∩ K^i` the relative separable closure,
    `[L ∩ K^r : L ∩ K^i] = e₀`, for finite `L/K`) is not landed: a work-in-progress draft (does not
    build yet, heartbeat timeouts) is on the branch `stage7b-wip-lemma-7-32` (file
    `AbsoluteIntersection.lean`, about 1000 lines, needs splitting). It was left for the next
    agy quota window.
- **Kuhlmann.** Chapter 7: §7.1 "Basic definitions", §7.2 "Functorial properties", §7.3 "The
  decomposition field" (Stage 4D), §7.4 "The inertia field" (Stage 7A), §7.5 "The ramification
  field" (Stage 7B, done), §7.7 "Absolute ramification theory" (Stage 7B, partial: Theorem 7.27 and Lemmas 7.28–7.31 done, Lemma 7.32 pending).
- **Mathlib found.** `Mathlib/RingTheory/Valuation/RamificationGroup.lean`
  (`ValuationSubring.decompositionSubgroup`, `ValuationSubring.inertiaSubgroup`);
  `Mathlib/RingTheory/Invariant/Profinite.lean` (`Ideal.Quotient.stabilizerHom_surjective_of_profinite`);
  `Mathlib/FieldTheory/Galois/`.
- **Difficulty.** L for Stage 7A (done); XL for Stage 7B (§7.5 done; §7.7 M–L).

## Stage 8: tame and purely wild extensions, tame fields (planned; long-term target)

- **Definitions** (Kuhlmann §13.1 "Tame and purely wild extensions"). Let `p`
  be the characteristic exponent of the residue field. An algebraic extension
  `L/K` of henselian fields is *tame* if every finite subextension `E/K`
  satisfies
  - (TE1) `e(E/K)` is prime to `p`, i.e. `p ∤ (vE : vK)`;
  - (TE2) the residue field extension is separable;
  - (TE3) `E/K` is defectless.

  An extension of a henselian field is *purely wild* if (PW1) `vL / vK` is a
  `p`-group and (PW2) the residue field extension is purely inseparable.
  Kuhlmann remarks (Remark 13.1) that "tame" here is stronger than "tamely
  ramified" in Endler's book: it also requires (TE3).
- **Main structure results**, as Kuhlmann states them:
  - Theorem 13.2: for henselian `K`, the absolute ramification field `Kʳ` is
    the maximal tame extension of `K`; the compositum of two tame extensions is
    tame.
  - Theorem 13.3: the absolute inertia field is the maximal tame unramified
    extension.
  - Lemma 13.4: for a tame `F/K` and a finite `L/K`, `d(L/K) = d(L.F/F)`.
  - Lemma 13.5: an algebraic `L/K` is purely wild if and only if it is
    linearly disjoint from `Kʳ/K`, if and only if `L ∩ Kʳ = K`.
- **Tame fields** (Kuhlmann §13.9 "Tame fields"). A henselian `K` is a *tame
  field* if `K̃/K` is tame, *separably tame* if `Kˢᵉᵖ/K` is tame, and *purely
  wild* if `K̃/K` is purely wild.
  - Lemma 13.33: `K` is tame iff `Kʳ = K̃`; algebraic extensions of tame fields
    are tame.
  - Lemma 13.35: every tame field is henselian, defectless and perfect.
  - Lemma 13.37: `K` is tame iff every algebraic purely wild extension is
    trivial, iff `K` is algebraically maximal, `vK` is `p`-divisible, and the
    residue field is perfect.
  - Corollary 13.38: in characteristic `p > 0`, tame means algebraically
    maximal and perfect.
  - §13.10 "Separably tame fields" and §13.11 "Kaplansky fields" come after.
- **Mathlib found.** None of these notions (no match for `IsTame`,
  `PurelyWild`, or "algebraically maximal" in the Mathlib tree).
  `Mathlib/FieldTheory/PurelyInseparable/` and `Mathlib/FieldTheory/Separable.lean`
  supply (PW2) and (TE2); `IsPGroup` (`Mathlib/GroupTheory/PGroup.lean`) and
  `Nat.Coprime` supply (PW1) and (TE1).
- **Examples.** The Artin–Schreier extension is purely wild and not tame
  (`e = f = 1`, `d = p`). Kuhlmann §13.4 "Artin-Schreier extensions of
  henselian fields" treats this family.
- **Difficulty.** XL. The definitions and the (TE1)–(TE3) characterization of
  a single finite extension can start after Stage 6. Theorem 13.2 and the tame
  field results need Stage 7.

## Stage 9: upstreaming plan (planned, alongside Stages 2–8)

Order, each step a separate Mathlib PR that depends only on earlier ones:

1. **Small general lemmas from the bridge.**
   `ValuativeRel.IsRankLeOne.of_finiteDimensional` and
   `ValuativeRel.IsNontrivial.of_valuativeExtension`, next to
   `ValuativeExtension` in `Mathlib/RingTheory/Valuation/ValuativeRel/Basic.lean`.
2. **The invariants.** `ramificationIdx`, `inertiaDeg`, `IsImmediate`, towers,
   and the `ValuativeExtension` identity instance, as a new file under
   `Mathlib/RingTheory/Valuation/ValuativeRel/` (Layer 0 of `ROADMAP_NODE.md`).
3. **The fundamental inequality.** Lemmas 6.12 and 6.13 (Layers 1–2),
   `ramificationIdx_mul_inertiaDeg_le_finrank`, in the same directory.
4. **Uniqueness over complete rank-one fields.** `unique_valuativeRel_of_complete`,
   near `Mathlib/Analysis/Normed/Unbundled/SpectralNorm.lean` or
   `Mathlib/Topology/Algebra/Valued/ValuativeRel.lean`.
5. **Stage 3 and its bridge lemma** to `Ideal.ramificationIdx` /
   `Ideal.inertiaDeg`.
6. **Stages 4–8 in order.**

Worked examples (Artin–Schreier, `ℚ_p(√p)`) stay in this repository or go to
`MathlibTest/` / `Archive/`, depending on reviewer preference. They are not
library material as written.

Other work before step 2:

- **Duplication.** About 650 lines of the `p = 2` chain in
  `Examples/ArtinSchreierDefect/Residue.lean` duplicate
  `Examples/ArtinSchreierDefect/ResidueGeneral.lean` and can be removed before
  any example material is upstreamed.
- **Conventions.** Module docstrings with references, `@[simp]` only on
  normal-form lemmas, no `Examples.*` namespace in library files, and the
  `weak.linter.mathlibStandardSet` linters (already enabled in `lakefile.toml`)
  clean.
- **Deprecations at the pin.** `Mathlib/NumberTheory/RamificationInertia/Valuation.lean`
  is a deprecated module (since 2026-10-09); its content is in
  `Mathlib/RingTheory/DedekindDomain/AdicValuation/Ramification.lean`. The
  `Ideal.sum_ramification_inertia` of
  `Mathlib/NumberTheory/RamificationInertia/Basic.lean` is deprecated in favour
  of `Mathlib/RingTheory/RamificationInertia/Basic.lean`. New code should cite
  the current files.

## Naming and notation

The rule is to follow Mathlib's naming conventions
(<https://leanprover-community.github.io/contribute/naming.html>) and Mathlib's
existing names for the same objects. Renamed declarations keep their old name as
a `@[deprecated (since := …)] alias`, and statements do not change.

**Done in #5** (`mathlib-naming`; main keeps the old names until it merges):

| Old name | New name | Reason |
| --- | --- | --- |
| `ValuativeExtension.ramificationIndex` | `ValuativeExtension.ramificationIdx` | Mathlib: `Ideal.ramificationIdx` |
| `ValuativeExtension.residueDegree` | `ValuativeExtension.inertiaDeg` | Mathlib: `Ideal.inertiaDeg`; Kuhlmann's "inertia degree" |
| `ramificationIndex_self`, `residueDegree_self` | `ramificationIdx_self`, `inertiaDeg_self` | follows the definitions |
| `ramificationIndex_mul`, `residueDegree_mul` | `ramificationIdx_mul_ramificationIdx`, `inertiaDeg_mul_inertiaDeg` | the `x_mul_x` form of `Module.finrank_mul_finrank`, `Ideal.ramificationIdxIn_mul_ramificationIdxIn` |
| `ramificationIndex_eq_one_iff`, `residueDegree_eq_one_iff` | `ramificationIdx_eq_one_iff`, `inertiaDeg_eq_one_iff` | follows the definitions |
| `ramificationIndex_ne_zero`, `one_le_ramificationIndex`, `residueDegree_pos` | `ramificationIdx_ne_zero`, `one_le_ramificationIdx`, `inertiaDeg_pos` | follows the definitions |
| `isImmediate_iff_ramificationIndex_eq_one_and_residueDegree_eq_one` | `isImmediate_iff_ramificationIdx_eq_one_and_inertiaDeg_eq_one` | follows the definitions |
| `ValuativeExtension.tower` | `ValuativeExtension.comp` | Mathlib: `Valuation.HasExtension.comp` |
| Example names containing `ramificationIndex` / `residueDegree` / `ResidueDegree` (`localResidueDegree`, `residueDegree_eq_of_local_map`, `concrete_*`, `*_of_pow_surjective`, `*_of_square_surjective`) | same names with `ramificationIdx` / `inertiaDeg` / `InertiaDeg` | consistency |

`residueDegree` is also a Mathlib name (`AlgebraicGeometry.Scheme.Hom.residueDegree`,
in `Mathlib/AlgebraicGeometry/ResidueField.lean`), so the old name did not
clash with anything. The number-theoretic side uses `inertiaDeg`, and Stage 3's
bridge lemma compares the two directly.

Also done in #5, following the proposals Alessandro approved:

| Old name | New name | Reason |
| --- | --- | --- |
| `ValuativeExtension.fundamental_inequality` | `ValuativeExtension.ramificationIdx_mul_inertiaDeg_le_finrank`; `fundamental_inequality` stays as a plain alias, not deprecated | Mathlib names a theorem after its statement; the classical name is kept because README and papers cite it |
| `instIsLocalHom_integer`, `instIsScalarTower_integer` | `instIsLocalHomInteger`, `instIsScalarTowerInteger` | Mathlib instance names are `inst` + UpperCamelCase, without underscores (compare `Valuation.HasExtension.instIsScalarTowerInteger`) |
| `ValuativeExtension.subgroup_normal` (instance) | `ValuativeExtension.instNormalUnitsValueGroupWithZero` | the name Lean generates for this instance |
| `ArtinSchreierBridge.isNontrivial_of_valuativeExtension` | `ValuativeRel.IsNontrivial.of_valuativeExtension` | dot notation on the class, like Mathlib's `ValuativeRel.IsRankLeOne.of_valuativeExtension` |
| `ArtinSchreierBridge.isRankLeOne_of_finite` | `ValuativeRel.IsRankLeOne.of_finiteDimensional` | dot notation on the class; hypothesis named as in Mathlib |

None of these names exists in Mathlib at the pin.

**Agreed names for future notions** (not defined yet):

| Notion | Name | Reason |
| --- | --- | --- |
| the defect `d(L/K)` | `ValuativeExtension.defect` | `ℕ`-valued def in lowerCamelCase, like `ramificationIdx` |
| defectless / tame / purely wild extension | `ValuativeExtension.IsDefectless`, `ValuativeExtension.IsTame`, `ValuativeExtension.IsPurelyWild` | Prop-valued: `Is` + UpperCamelCase |
| defectless / tame / henselian field | `ValuativeRel.IsDefectless`, `ValuativeRel.IsTame`, `ValuativeRel.IsHenselian` (classes) | parallels `ValuativeRel.IsDiscrete`, `ValuativeRel.IsRankLeOne` |

**Notation.** Lean code uses Mathlib's notation only: `𝒪[K]`, `𝓀[K]`,
`ValueGroupWithZero K`, `valuation K`, `Module.finrank K L`; no new notation is
introduced. Docstrings write `e(L/K)`, `f(L/K)`, `d(L/K)`, `[L:K]` and `L/K`.
Kuhlmann writes `L|K`, `(vL : vK)` for `e`, `[Lv : Kv]` for `f`, and
`d(L|K, v)`. Docstrings cite Kuhlmann's form once when a definition is
introduced.

## References

- Franz-Viktor Kuhlmann, *Valuation Theory*, book in preparation, Chapters 6,
  7, 9, 11, 13 (`kuhlmannValuation`). Guiding reference from Stage 4 on.
- N. Bourbaki, *Commutative Algebra*, Chapter VI (`bourbaki1989b`).
- J.-P. Serre, *Local Fields*, Chapter II, §2 (`serreLocalFields`).
- A. J. Engler and A. Prestel, *Valued Fields* (`englerPrestel2005`), for an
  approximation-theorem route to Stage 5.
