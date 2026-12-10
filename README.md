# Fundamental inequality for valuative field extensions

Author: **Alessandro Linzi**

This repository formalizes the simple fundamental inequality for a finite
extension of valued fields in Lean 4. The inequality lives in
`FundamentalInequality.lean`; `FundamentalInequality/DiscreteComplete.lean`
proves the defectless equality over complete discretely valued fields. Both
modules use the `ValuativeExtension` namespace on top of Mathlib's
`ValuativeRel` / `ValuativeExtension` / `ValueGroupWithZero` API.

The development is a sandbox aimed at a Tau Ceti roadmap node. A draft of that
node is `ROADMAP_NODE.md`. Nothing in this repository is a pull request against
Mathlib or against Tau Ceti.

The longer-term goal is a valuation-theory submission to Mathlib built on the
same API, without Tau Ceti dependencies. The staged plan is
[`ROADMAP.md`](ROADMAP.md): the contrast example `ℚ_p(√p)`, the defectless
equality over complete discretely valued fields, then henselian fields,
Ostrowski's sum, the defect, ramification theory, and tame extensions,
following Kuhlmann's book, plus the upstreaming order and naming rules.

## Statement

For a finite extension `L/K` of fields carrying valuative relations, with
`ValuativeExtension K L`,

\[
  e(L/K)\, f(L/K) \le [L:K].
\]

Both factors are finite (recorded as positive natural numbers). Here

- `inertiaDeg K L` is `Module.finrank 𝓀[K] 𝓀[L]`,
- `ramificationIdx K L` is the subgroup index of the image of
  `(ValueGroupWithZero K)ˣ` under `mapValueGroupWithZero K L`.

An infinite index or an infinite residue extension is recorded as `0`, matching
`Subgroup.index` and `Module.finrank`.

The names follow Mathlib's `Ideal.ramificationIdx` / `Ideal.inertiaDeg` and
Mathlib's naming conventions. The earlier names (`ramificationIndex`,
`residueDegree`, `ramificationIndex_mul`, `residueDegree_mul`, `tower`,
`instIsLocalHom_integer`, `isRankLeOne_of_finite`, …) remain as deprecated
aliases (since 2026-11-16). The main theorem is
`ramificationIdx_mul_inertiaDeg_le_finrank`; `fundamental_inequality` is a
permanent alias for it.

## Main declarations

| Name | Role |
| --- | --- |
| `inertiaDeg`, `ramificationIdx` | `f(L/K)` and `e(L/K)` |
| `comp` | a tower of valuative extensions is a valuative extension |
| `IsImmediate` | value group and residue field both stay the same |
| `inertiaDeg_self`, `ramificationIdx_self` | identity extension: `e = f = 1` |
| `inertiaDeg_mul_inertiaDeg`, `ramificationIdx_mul_ramificationIdx` | multiplicativity in a tower |
| `isImmediate_iff_ramificationIdx_eq_one_and_inertiaDeg_eq_one` | immediate iff `e = f = 1` |
| `exists_max_val_mul`, `valuation_independence` | Kuhlmann's Lemma 6.12 |
| `finite_residueField_extension`, `finite_valueGroup_quotient` | finiteness |
| `ramificationIdx_mul_inertiaDeg_le_finrank` (alias `fundamental_inequality`) | Kuhlmann's Lemma 6.13 |
| `span_eq_top_of_completeSpace` | successive-approximation spanning over a complete discrete base |
| `ramificationIdx_mul_inertiaDeg_eq_finrank` | `e f = [L:K]` over a complete discrete rank-at-most-one base |

The middle factor of `ramificationIdx_mul_ramificationIdx` is `ramificationIdx K F`, the
index in `(ValueGroupWithZero F)ˣ`, transported into `(ValueGroupWithZero L)ˣ`
along `mapValueGroupWithZero F L` by `Subgroup.index_map_of_injective`.

## Scope

The library proves the inequality for one valuative extension and the equality
`e f = [L:K]` when the base is complete, discrete, and rank at most one. Under the
same hypotheses, `ValuativeRel.IsHenselian.of_completeSpace_of_isDiscrete`
proves that the valuation ring is henselian. Stage 4B is complete and provides the valuation-extension API: pullback
(`ValuativeRel.comap`), the valuation-subring criterion
(`ValuativeExtension.iff_comap_valuationSubring_eq`), existence of extensions
(`ValuativeExtension.exists_valuativeRel`), the Galois-equivariant bijection
`ValuativeRel.extensionsEquivLyingOver`, the decomposition-subgroup characterization
(`ValuativeRel.mem_decompositionSubgroup_iff`), uniqueness for purely inseparable
extensions (Kuhlmann, Corollary 6.57), incomparability (Corollary 6.59), and
conjugacy of extensions for normal extensions of arbitrary degree (Kuhlmann,
Theorem 6.52). Stage 4C is complete: `FundamentalInequality/Henselian/Decomposition.lean`
gives the decomposition-group criterion for uniqueness in normal extensions (Kuhlmann, §7.1,
(7.1), Remark 7.1, and Theorem 6.52), and `FundamentalInequality/Henselian/UniqueExtension.lean`
defines `ValuativeRel.HasUniqueExtensions`, proves Kuhlmann's Lemmas 7.33 and 7.34, and
establishes the full equivalence `ValuativeRel.isHenselian_iff_hasUniqueExtensions` (Kuhlmann,
Theorem 9.1(3)/(4)) for valuations of arbitrary rank. Stage 4D is complete:
`FundamentalInequality/Henselian/DecompositionField.lean` and `DecompositionFieldProps.lean`
define the decomposition field for arbitrary normal algebraic extensions and prove Theorem 7.2(a),
Corollary 7.4, Lemma 7.9(a)–(f), and Lemma 7.10; `Henselization.lean`, `UniversalProperty.lean`,
and `IsHenselization.lean` construct `ValuativeRel.henselization`, `ValuativeRel.Henselization`,
and `ValuativeRel.IsHenselization` and prove Lemmas 7.35–7.36, Corollaries 7.37, 7.38, and 7.40,
the universe-polymorphic universal property (Theorem 7.39), and uniqueness up to unique
valuation-preserving isomorphism; `Approximation.lean`, `ImmediateFinite.lean`, and `Immediate.lean`
prove Lemmas 6.60, 5.6(d), and 7.12 and Theorem 7.42 (every henselization is immediate). Stage 5
is complete: `FundamentalInequality/Ostrowski/Finite.lean` proves finiteness of `A.lyingOver L` and
`ValuativeRel.extensions K L` for finite extensions `L/K` in full universe generality;
`Invariants.lean` adds per-extension wrappers `ValuativeRel.extensionRamificationIdx` and
`ValuativeRel.extensionInertiaDeg` reusing Stage 1's invariants, proves invariance under
valuation-preserving equivalences and immediate diamonds, and deduces constancy across conjugates in
normal extensions (Kuhlmann, Corollary 6.55); `DoubleCoset.lean` and `LocalDegree.lean` formalize
Kuhlmann's Lemmas 7.46 and 7.47 (double cosets `Gal(K̃/K^h) \ Gal(K̃/K) / Gal(K̃/L)`, compositum
degree sums (7.22)–(7.23), and the bijection with `extensions K L`); `Sum.lean` proves Corollary
7.48 (local degree sum (7.24)), the local inequality (7.25), Theorem 7.49 (Ostrowski's fundamental
inequality `∑ w, e(w) * f(w) ≤ [L : K]`, (7.26), in both `Fintype` and `finsum` forms for
valuations of arbitrary rank and in arbitrary characteristic), `Nat.card (extensions K L) ≤ [L : K]`
(Corollary 6.56), and Corollary 7.50 (`e * f * g ≤ [L : K]` for normal extensions, (7.27)); and
`IdealBridge.lean` and `Equality.lean` establish the localization identification
`IsLocalization.AtPrime B (idealOfLyingOver B)`, the bijection with primes of the integral closure
(Lemma 6.58), the bridge lemmas comparing valuative `inertiaDeg` (arbitrary rank) and
`ramificationIdx` (DVR) with `Ideal.ramificationIdx` / `Ideal.inertiaDeg`, and Ostrowski equality
over a DVR when the integral closure is finite (automatic for separable extensions). Stage 6A is
complete: `FundamentalInequality/Defect/Basic.lean` defines the rational-valued defect
`ValuativeRel.defect` (Kuhlmann, §11.1, equation (11.1)) and proves equation (11.2), Lemma 11.1
(unique extension / henselian base), Lemma 11.3 (normal extensions, equation (11.4)), and
invariance under `K`-algebra equivalences; `Defectless.lean` defines the universe-polymorphic
predicate `ValuativeRel.IsDefectlessIn` (§11.2), proves Corollary 11.13, finite Corollary 11.7,
and the trivial, DVR, and complete-discrete cases; and `Tower.lean` proves transitivity in towers
(Lemma 11.6), multiplicativity of the defect in the unique-extension/henselian case (Lemma 11.4),
and defines defectless fields `ValuativeRel.IsDefectless` with Corollary 11.8 and Lemma 11.9(a).
`Examples/Defect.lean` verifies `d = p > 1` (`¬ IsDefectlessIn`) on the Artin–Schreier defect
family and `d = 1` (`IsDefectlessIn`, `IsDefectless ℚ_[p]`) on `ℚ_[p](√p)`. Stage 7A is complete
for arbitrary-degree, arbitrary-rank, arbitrary-characteristic normal algebraic extensions `L/K`:
`FundamentalInequality/Ramification/ResidueNormal.lean` proves normality of the residue field
extension (Kuhlmann, Lemma 6.61); `Inertia.lean` and `RamificationGroup.lean` formalize the
reduction homomorphism (7.2), the inertia group `G^i` ((7.3)) and ramification group `G^r`
((7.4)–(7.6), (7.8)), their normality, Krull-topology closedness (Theorem 7.2(b)–(c)), and
conjugacy (Corollary 7.4); `FixedFields.lean` and `Functorial.lean` define the inertia and
ramification fields `T` and `V` ((7.10)) and prove Lemma 7.6, `Gal(L/T) = G^i`, `Gal(L/V) = G^r`,
Lemma 7.7, and Corollary 7.8; `ResidueSurjective.lean`, `InertiaField.lean`, and
`InertiaDegree.lean` prove surjectivity of (7.2), `G^d/G^i ≃* Aut(𝓀[L]/𝓀[K])`,
`Gal(T/Z) ≃* Aut(𝓀[L]/𝓀[K])`, Lemma 7.14, and Theorem 7.13 (`vT = vK`, `𝓀[T]` = relative
separable closure of `𝓀[K]` in `𝓀[L]`, `𝓀[L]/𝓀[T]` purely inseparable, and `[K₁ : K₀] =
[𝓀[K₁] : 𝓀[K₀]]`, `e(K₁/K₀) = 1` for finite `Z ≤ K₀ ≤ K₁ ≤ T`); and `Examples/Ramification.lean`
checks the API on trivial extensions, `ℚ_[p](√p)`, the Artin–Schreier defect family, and general
normal algebraic extensions. Stage 7B (§7.5, the ramification field `V`) is complete in full
arbitrary-degree, arbitrary-rank, arbitrary-characteristic generality for normal algebraic
extensions `L/K` (with §7.7 absolute ramification theory partly landed, see below):
`ProPGroup.lean` and `ValueGroupPGroup.lean` define pro-`p` / pro-`p'` groups and `p'`-divisible
closures and prove Kuhlmann's Lemma 7.15; `RamificationFieldP.lean` proves Theorem 7.16 (`G^r` is
pro-`p`, `vL/vV` is a `p`-group, `𝓀[L]/𝓀[V]` is purely inseparable, `[L : V] = p^n` when finite,
and `G^r = ⊥`, `V = ⊤` in residue characteristic `0`); `RamificationTower.lean` proves Corollary
7.17; `RamificationPairing.lean` and `RamificationSylow.lean` prove Lemma 7.18 (`G^r` is the
unique `p`-Sylow subgroup of `G^i` in the finite case and contains every closed pro-`p` subgroup
of `G^i`); `TameCore.lean` and `TameQuotient.lean` prove Theorem 7.19 (`V/T` is an abelian pro-`p'`
Galois extension, `𝓀[V] = 𝓀[T]`, `vV` is the `p'`-divisible closure of `vK` in `vL`, and
`Gal(V/T) ≃* G^i/G^r ≃* Hom(vV/vT, 𝓀[T]ˣ)`); `RamificationRestrict.lean` and
`RamificationSynopsis.lean` prove Lemma 7.20 and Corollaries 7.21–7.22 (including defectlessness
of every finite subextension inside `V`); `Characters.lean` and `RestrictNormal.lean` prove
Lemma 7.24, Corollary 7.25 (faithfulness of the ramification pairing in both arguments), and
Lemma 7.26; and `Examples/RamificationField.lean` instantiates every landed §7.5 result. Stage 6B
(Ostrowski's Lemma 11.17 and Theorem 11.23) is now unblocked with respect to the ramification
field. Stage 7B §7.7 (absolute ramification theory) is partly landed: `Absolute.lean` defines the
absolute inertia and ramification fields `K^i`, `K^r` of a henselian field and proves Theorem 7.27,
`AbsoluteProps.lean` proves Lemmas 7.28, 7.29 and 7.31, and `AbsoluteImmediate.lean` proves
Lemma 7.30. The remaining roadmap covers Lemma 7.32, Stage 6B, and tame extensions (Stage 8).
For local fields the new equality overlaps with
`TauCeti.ramificationIndex_mul_inertiaDegree`; Tau Ceti is neither imported nor
restated. The planned work beyond this scope is in [`ROADMAP.md`](ROADMAP.md).

## References

- Franz-Viktor Kuhlmann, *Valuation Theory*, book in preparation. Unfinished
  draft, available only at <https://www.fvkuhlmann.de/Fvkbook.htm>. Chapter 6,
  §6.3, Lemmas 6.12, 6.13 and 6.16, and Definition 6.1 for immediate extensions.
- N. Bourbaki, *Commutative Algebra*, Chapters 1–7, Chapter VI.
  Bibliography keys: `docs/references.bib`.

## Examples

`Examples/` holds a worked Artin–Schreier defect example (`lake build
Examples`) for every prime `p`.  For the extension
`X^p - X - t⁻¹` over the perfect hull of `F_p((t))`, it proves
irreducibility, uniqueness of the extended valuation, `e = f = 1`, and
`[L:K] = p`.  Thus the Ostrowski sum is `1 < p` and the numerical defect
quotient is `p`.  The original `p = 2` declarations remain available as a
backwards-compatible quadratic API.

`Examples/PadicSqrtP/` is the Stage 2 contrast example.  For every prime `p`,
it constructs the unique compatible spectral valuative relation on
`ℚ_[p](√p)`, proves `[ℚ_[p](√p) : ℚ_[p]] = 2`, `e = 2`, and `f = 1`, and
deduces `e f = [L : K]` directly from the fundamental inequality.  Its short
Stage 3 check also recovers the equality from the general complete-discrete
theorem and derives `f = 1` again from `e = [L : K] = 2`.

## Building

```bash
lake exe cache get
lake build
```

The toolchain is Lean `v4.36.0-rc1`. Mathlib is pinned to commit
`7bb03b4c5313d552989ba5b1c6d3f0f436f65d73`. There are no `sorry`s.

## License

Apache 2.0. See [LICENSE](LICENSE).
