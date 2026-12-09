/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import FundamentalInequality.Ramification.RamificationFieldP
public import Mathlib.FieldTheory.Normal.Closure
public import Mathlib.GroupTheory.Sylow
public import Mathlib.RingTheory.Trace.Basic

/-!
# Towers of degree-`p` normal extensions above the ramification field (Kuhlmann, Corollary 7.17)

Let `(L/K, v)` be a normal algebraic extension of valued fields and let `p = ringExpChar 𝓀[K]` be
the characteristic exponent of the residue field of `K`. Assume `p` is prime (`p > 1`).

This file proves **Kuhlmann, Corollary 7.17**:

* `ValuativeExtension.exists_artinSchreier_generator_of_finrank_eq_prime` : in characteristic `p`,
  every Galois extension `E/F` of prime degree `p` is an Artin–Schreier extension
  `E = F(α)` with `α ^ p - α ∈ F`.
* `ValuativeExtension.exists_tower_normal_finrank_eq_residueExpChar` : for any finite extension
  `V ≤ K₀ ≤ K₁ ≤ L` above the ramification field `V`, there is a finite tower
  `K₀ = F 0 ≤ F 1 ≤ ⋯ ≤ F m = K₁` of intermediate fields such that each step `F (i + 1) / F i`
  is normal of degree `p` (either Galois or purely inseparable). When `CharP K p`, every Galois
  step is additionally an Artin–Schreier extension.
-/

@[expose] public section

open scoped ValuativeRel

namespace ValuativeExtension

section TowerHelpers

/-- In a finite `p`-group `G` (`p` prime), every proper subgroup `H < ⊤` is contained in a normal
subgroup `Q` of index `p`. -/
private theorem exists_normal_subgroup_index_eq_prime {G : Type*} [Group G] [Finite G]
    {p : ℕ} [hp : Fact p.Prime] (hG : IsPGroup p G) {H : Subgroup G} (hH : H ≠ ⊤) :
    ∃ Q : Subgroup G, Q.Normal ∧ H ≤ Q ∧ Q.index = p := by
  obtain ⟨n, hn⟩ := (IsPGroup.iff_card (p := p)).mp hG
  have hHP : IsPGroup p H := hG.to_subgroup H
  obtain ⟨k, hk⟩ := (IsPGroup.iff_card (p := p)).mp hHP
  have hk_lt : k < n := by
    by_contra hge
    push Not at hge
    have hcard_le : Nat.card H ≤ Nat.card G :=
      Nat.le_of_dvd Nat.card_pos (Subgroup.card_subgroup_dvd_card H)
    have hle : p ^ n ≤ p ^ k := Nat.pow_le_pow_right hp.out.pos hge
    have heq : Nat.card H = Nat.card G := le_antisymm hcard_le (by rw [hk, hn]; exact hle)
    have hidx : H.index = 1 := by
      have hmul := Subgroup.card_mul_index H
      rw [heq] at hmul
      exact Nat.eq_of_mul_eq_mul_left Nat.card_pos (hmul.trans (mul_one _).symm)
    exact hH (Subgroup.index_eq_one.mp hidx)
  have hkn1 : k ≤ n - 1 := Nat.le_sub_one_of_lt hk_lt
  have hdvd : p ^ (n - 1) ∣ Nat.card G := by
    rw [hn]
    exact Nat.pow_dvd_pow p (Nat.sub_le n 1)
  obtain ⟨Q, hQcard, hHQ⟩ := Sylow.exists_subgroup_card_pow_prime_ge p hdvd H hk hkn1
  have hQidx : Q.index = p := by
    have hmul := Subgroup.card_mul_index Q
    rw [hQcard, hn] at hmul
    have hpow : p ^ (n - 1) * p = p ^ n := by
      rw [← pow_succ, Nat.sub_add_cancel (Nat.one_le_of_lt hk_lt)]
    exact Nat.eq_of_mul_eq_mul_left (pow_pos hp.out.pos (n - 1)) (hmul.trans hpow.symm)
  have hQnorm : Q.Normal := by
    have hdiv : p ^ (n - 1 + 1) ∣ Nat.card G := by
      rw [Nat.sub_add_cancel (Nat.one_le_of_lt hk_lt), hn]
    have hcardN : p ^ n ∣ Nat.card (Subgroup.normalizer (Q : Set G)) := by
      have h1 := Sylow.prime_pow_dvd_card_normalizer hdiv hQcard
      rwa [Nat.sub_add_cancel (Nat.one_le_of_lt hk_lt)] at h1
    have hNtop : Subgroup.normalizer (Q : Set G) = ⊤ := by
      have hge : Nat.card G ≤ Nat.card (Subgroup.normalizer (Q : Set G)) := by
        rw [hn]
        exact Nat.le_of_dvd Nat.card_pos hcardN
      have heq : Nat.card (Subgroup.normalizer (Q : Set G)) = Nat.card G :=
        le_antisymm (Nat.le_of_dvd Nat.card_pos (Subgroup.card_subgroup_dvd_card _)) hge
      have hidx : (Subgroup.normalizer (Q : Set G)).index = 1 := by
        have hmul := Subgroup.card_mul_index (Subgroup.normalizer (Q : Set G))
        rw [heq] at hmul
        exact Nat.eq_of_mul_eq_mul_left Nat.card_pos (hmul.trans (mul_one _).symm)
      exact Subgroup.index_eq_one.mp hidx
    exact Subgroup.normalizer_eq_top_iff.mp hNtop
  exact ⟨Q, hQnorm, hHQ, hQidx⟩

/-- **Artin–Schreier theorem** (for cyclic extensions of degree `p` in characteristic `p`):
if `E/F` is a Galois extension of prime degree `p` and `CharP F p`, then there exists `α ∈ E`
such that `α ^ p - α ∈ range (algebraMap F E)` and `IntermediateField.adjoin F {α} = ⊤`. -/
theorem exists_artinSchreier_generator_of_finrank_eq_prime
    {F E : Type*} [Field F] [Field E] [Algebra F E] [IsGalois F E]
    {p : ℕ} [hp : Fact p.Prime] [CharP F p] (hdeg : Module.finrank F E = p) :
    ∃ α : E, (∃ c : F, α ^ p - α = algebraMap F E c) ∧
      IntermediateField.adjoin F ({α} : Set E) = ⊤ := by
  have : FiniteDimensional F E :=
    Module.finite_of_finrank_pos (hdeg ▸ hp.out.pos)
  have : CharP E p := charP_of_injective_algebraMap (algebraMap F E).injective p
  have : ExpChar E p := ExpChar.prime hp.out
  have hcard : Nat.card (E ≃ₐ[F] E) = p := (IsGalois.card_aut_eq_finrank F E).trans hdeg
  let : Fintype (E ≃ₐ[F] E) := Fintype.ofFinite _
  have hdvd : p ∣ Fintype.card (E ≃ₐ[F] E) := by rw [← Nat.card_eq_fintype_card, hcard]
  obtain ⟨σ, hσ_ord⟩ := exists_prime_orderOf_dvd_card p hdvd
  have hgen : Subgroup.zpowers σ = ⊤ := by
    have hcard_z : Nat.card (Subgroup.zpowers σ) = p := by
      rw [Nat.card_zpowers, hσ_ord]
    have hidx : (Subgroup.zpowers σ).index = 1 := by
      have hmul := Subgroup.card_mul_index (Subgroup.zpowers σ)
      rw [hcard_z, hcard] at hmul
      exact Nat.eq_of_mul_eq_mul_left hp.out.pos (hmul.trans (mul_one _).symm)
    exact Subgroup.index_eq_one.mp hidx
  have htr_ne : Algebra.trace F E ≠ 0 := by
    have hnd := _root_.traceForm_nondegenerate F E
    intro h0
    exact one_ne_zero (hnd.1 1 fun x ↦ by simp [Algebra.traceForm_apply, h0])
  obtain ⟨y₀, hy₀⟩ : ∃ y₀ : E, Algebra.trace F E y₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    exact htr_ne (LinearMap.ext hall)
  let y : E := (Algebra.trace F E y₀)⁻¹ • y₀
  have htry : Algebra.trace F E y = 1 := by
    simp [y, map_smul, smul_eq_mul, inv_mul_cancel₀ hy₀]
  have hsum_pow : ∑ i ∈ Finset.range p, (σ ^ i) y = 1 := by
    have hbi : Function.Bijective (fun i : Fin p ↦ σ ^ (i : ℕ)) := by
      refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, ?_⟩
      · intro i j hij
        apply Fin.ext
        have hle_eq : ∀ a b : ℕ, a < p → b < p → a ≤ b → σ ^ a = σ ^ b → a = b := by
          intro a b ha hb hab hpow
          have h1 : σ ^ (b - a) = 1 := by
            apply mul_left_cancel (a := σ ^ a)
            rw [← pow_add, add_tsub_cancel_of_le hab, mul_one, hpow]
          have hd : p ∣ b - a := hσ_ord ▸ orderOf_dvd_iff_pow_eq_one.mpr h1
          have hlt : b - a < p := lt_of_le_of_lt (Nat.sub_le b a) hb
          have h0 : b - a = 0 := Nat.eq_zero_of_dvd_of_lt hd hlt
          omega
        rcases le_total i.1 j.1 with hle | hle
        · exact hle_eq i.1 j.1 i.2 j.2 hle hij
        · exact (hle_eq j.1 i.1 j.2 i.2 hle hij.symm).symm
      · rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, hcard]
    have h1 : ∑ i ∈ Finset.range p, (σ ^ i) y = ∑ τ : E ≃ₐ[F] E, τ y := by
      rw [← Fin.sum_univ_eq_sum_range (fun i ↦ (σ ^ i) y) p]
      exact Fintype.sum_bijective (fun i : Fin p ↦ σ ^ (i : ℕ)) hbi _ _ fun _ ↦ rfl
    have htr := _root_.trace_eq_sum_automorphisms (K := F) (L := E) y
    rw [htry, map_one] at htr
    exact h1.trans (by convert htr.symm)
  let α : E := - ∑ i ∈ Finset.range p, (i : E) * (σ ^ i) y
  have hσα : σ α = α + 1 := by
    have hσp : σ ^ p = 1 := hσ_ord ▸ pow_orderOf_eq_one σ
    have hp_pos : 0 < p := hp.out.pos
    have h1 : σ (∑ i ∈ Finset.range p, (i : E) * (σ ^ i) y) =
        ∑ i ∈ Finset.range p, (i : E) * (σ ^ (i + 1)) y := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_mul, map_natCast, ← AlgEquiv.mul_apply, ← pow_succ']
    have h2 : ∑ i ∈ Finset.range p, (i : E) * (σ ^ (i + 1)) y -
        ∑ i ∈ Finset.range p, (i : E) * (σ ^ i) y =
        - ∑ i ∈ Finset.range p, (σ ^ i) y := by
      have hsplit1 : ∑ i ∈ Finset.range p, (i : E) * (σ ^ (i + 1)) y =
          ∑ i ∈ Finset.range (p - 1), (i : E) * (σ ^ (i + 1)) y +
          ((p - 1 : ℕ) : E) * (σ ^ p) y := by
        conv_lhs => rw [← Nat.sub_add_cancel hp_pos, Finset.sum_range_succ]
        rw [Nat.sub_add_cancel hp_pos]
      have hsplit2 : ∑ i ∈ Finset.range p, (i : E) * (σ ^ i) y =
          (0 : E) * (σ ^ 0) y +
          ∑ i ∈ Finset.range (p - 1), ((i + 1 : ℕ) : E) * (σ ^ (i + 1)) y := by
        conv_lhs => rw [← Nat.sub_add_cancel hp_pos, Finset.sum_range_succ']
        rw [add_comm, Nat.cast_zero]
      have hsplit3 : ∑ i ∈ Finset.range p, (σ ^ i) y =
          (σ ^ 0) y + ∑ i ∈ Finset.range (p - 1), (σ ^ (i + 1)) y := by
        conv_lhs => rw [← Nat.sub_add_cancel hp_pos, Finset.sum_range_succ']
        rw [add_comm]
      have hp1_cast : ((p - 1 : ℕ) : E) = -1 := by
        have hsum0 : ((p - 1 : ℕ) : E) + (1 : ℕ) = 0 := by
          rw [← Nat.cast_add, Nat.sub_add_cancel hp_pos, CharP.cast_eq_zero E p]
        exact eq_neg_of_add_eq_zero_left (by simpa using hsum0)
      rw [hsplit1, hsplit2, hsplit3, hσp, pow_zero, hp1_cast, zero_mul, zero_add]
      have hdiff : ∑ i ∈ Finset.range (p - 1), (i : E) * (σ ^ (i + 1)) y -
          ∑ i ∈ Finset.range (p - 1), ((i + 1 : ℕ) : E) * (σ ^ (i + 1)) y =
          - ∑ i ∈ Finset.range (p - 1), (σ ^ (i + 1)) y := by
        rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        push_cast
        ring
      linear_combination hdiff
    have h3 : σ α - α = 1 := by
      simp only [α, map_neg, h1]
      linear_combination -h2 + hsum_pow
    exact eq_add_of_sub_eq' h3
  have hfix : ∀ τ : E ≃ₐ[F] E, τ (α ^ p - α) = α ^ p - α := by
    have hfix_σ : σ (α ^ p - α) = α ^ p - α := by
      rw [map_sub, map_pow, hσα, add_pow_char α 1 p, one_pow]
      ring
    intro τ
    have hτ_mem : τ ∈ Subgroup.zpowers σ := hgen ▸ Subgroup.mem_top τ
    obtain ⟨n, rfl⟩ := hτ_mem
    induction n with
    | zero => simp
    | succ k ih =>
      dsimp only at ih ⊢
      rw [zpow_add_one, AlgEquiv.mul_apply, hfix_σ, ih]
    | pred k ih =>
      dsimp only at ih ⊢
      rw [zpow_sub_one, AlgEquiv.mul_apply]
      have hinv : σ⁻¹ (α ^ p - α) = α ^ p - α := σ.injective (by simpa using hfix_σ.symm)
      rw [hinv, ih]
  have hmem_bot : α ^ p - α ∈ (⊥ : IntermediateField F E) := by
    rw [← IsGalois.fixedField_top (F := F) (E := E), IntermediateField.mem_fixedField_iff]
    exact fun τ _ ↦ hfix τ
  obtain ⟨c, hc⟩ := IntermediateField.mem_bot.mp hmem_bot
  refine ⟨α, ⟨c, hc.symm⟩, ?_⟩
  let M : IntermediateField F E := IntermediateField.adjoin F ({α} : Set E)
  have hM_ne_bot : M ≠ ⊥ := by
    intro hbot
    have hα_bot : α ∈ (⊥ : IntermediateField F E) :=
      hbot ▸ IntermediateField.subset_adjoin F ({α} : Set E) (Set.mem_singleton α)
    obtain ⟨a, ha⟩ := IntermediateField.mem_bot.mp hα_bot
    have hfixα : σ α = α := by rw [← ha, σ.commutes]
    rw [hσα] at hfixα
    exact one_ne_zero (add_left_cancel (hfixα.trans (add_zero α).symm))
  have hmul := Module.finrank_mul_finrank F M E
  rw [hdeg] at hmul
  rcases hp.out.eq_one_or_self_of_dvd (Module.finrank F M) ⟨Module.finrank M E, hmul.symm⟩ with
    h1 | hp_eq
  · exfalso
    apply hM_ne_bot
    exact IntermediateField.finrank_eq_one_iff.mp h1
  · rw [eq_top_iff]
    intro x _
    have htop_M : M.toSubalgebra.toSubmodule = ⊤ :=
      Submodule.eq_top_of_finrank_eq (hp_eq.trans hdeg.symm)
    exact (Submodule.eq_top_iff'.mp htop_M) x

/-- In a finite purely inseparable extension `E/F` of characteristic `p` (prime) with `E ≠ ⊥`,
there exists an intermediate field `M ≤ E` that is purely inseparable (hence normal) of degree
`p` over `F`. -/
private theorem exists_purelyInseparable_step_finrank_eq_prime
    {F L : Type*} [Field F] [Field L] [Algebra F L]
    {p : ℕ} [hp : Fact p.Prime] [CharP F p]
    (E : IntermediateField F L) [FiniteDimensional F E] [IsPurelyInseparable F E]
    (hE : E ≠ ⊥) :
    ∃ M : IntermediateField F L, M ≤ E ∧ Normal F M ∧ IsPurelyInseparable F M ∧
      Module.finrank F M = p := by
  have : ExpChar F p := ExpChar.prime hp.out
  have hex : ∃ x : E, (x : L) ∉ (⊥ : IntermediateField F L) := by
    by_contra hall
    push Not at hall
    apply hE
    exact le_antisymm (fun y hy ↦ hall ⟨y, hy⟩) bot_le
  obtain ⟨x, hx_not_bot⟩ := hex
  have hx_pow : ∃ k : ℕ, (x : L) ^ p ^ k ∈ (⊥ : IntermediateField F L) := by
    obtain ⟨k, c, hc⟩ := IsPurelyInseparable.pow_mem F p x
    refine ⟨k, IntermediateField.mem_bot.mpr ⟨c, ?_⟩⟩
    exact congrArg Subtype.val hc
  classical
  let k := Nat.find hx_pow
  have hk_mem : (x : L) ^ p ^ k ∈ (⊥ : IntermediateField F L) := Nat.find_spec hx_pow
  have hk_pos : 0 < k := by
    by_contra h0
    have hk0 : k = 0 := Nat.eq_zero_of_not_pos h0
    rw [hk0, pow_zero, pow_one] at hk_mem
    exact hx_not_bot hk_mem
  let y : L := (x : L) ^ p ^ (k - 1)
  have hy_mem_E : y ∈ E := pow_mem x.2 _
  have hy_not_bot : y ∉ (⊥ : IntermediateField F L) :=
    Nat.find_min hx_pow (Nat.sub_lt hk_pos Nat.one_pos)
  have hyp_mem : y ^ p ∈ (⊥ : IntermediateField F L) := by
    have hpow : y ^ p = (x : L) ^ p ^ k := by
      dsimp only [y]
      rw [← pow_mul, ← pow_succ, Nat.sub_add_cancel hk_pos]
    rwa [hpow]
  obtain ⟨c, hc⟩ := IntermediateField.mem_bot.mp hyp_mem
  let M : IntermediateField F L := IntermediateField.adjoin F ({y} : Set L)
  have hME : M ≤ E := IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr hy_mem_E)
  let : Algebra M E := RingHom.toAlgebra (IntermediateField.inclusion hME)
  have : IsScalarTower F M E := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have hM_pi : IsPurelyInseparable F M := by
    refine ⟨⟨fun z ↦ ?_⟩, fun z hz ↦ ?_⟩
    · have h1 := (IsPurelyInseparable.isIntegral (F := F) (E := E)).isIntegral ⟨z.1, hME z.2⟩
      exact isIntegral_algebraMap_iff.mp h1
    · have hzE : IsSeparable F (⟨z.1, hME z.2⟩ : E) :=
        hz.map (IsScalarTower.toAlgHom F M E) (IsScalarTower.toAlgHom F M E).injective
      obtain ⟨a, ha⟩ := IsPurelyInseparable.inseparable F (⟨z.1, hME z.2⟩ : E) hzE
      exact ⟨a, Subtype.ext (show (algebraMap F M a : L) = z.1 from
        congrArg (fun u : E ↦ (u : L)) ha)⟩
  have hM_norm : Normal F M := inferInstance
  have hy_int : IsIntegral F y :=
    ((Algebra.IsAlgebraic.isAlgebraic (R := F) (⟨y, hy_mem_E⟩ : E)).isIntegral).map
      (IsScalarTower.toAlgHom F E L)
  have hdeg_le : (minpoly F y).natDegree ≤ p := by
    let P : Polynomial F := Polynomial.X ^ p - Polynomial.C c
    have hP_ne : P ≠ 0 := by
      have hmon : P.Monic := Polynomial.monic_X_pow_sub_C c hp.out.ne_zero
      exact hmon.ne_zero
    have hP_root : Polynomial.aeval y P = 0 := by
      simp [P, hc]
    have hdvd : minpoly F y ∣ P := minpoly.dvd F y hP_root
    calc (minpoly F y).natDegree
        ≤ P.natDegree := Polynomial.natDegree_le_of_dvd hdvd hP_ne
      _ = p := Polynomial.natDegree_X_pow_sub_C c
  have hdeg_M : Module.finrank F M = (minpoly F y).natDegree :=
    IntermediateField.adjoin.finrank hy_int
  have hdeg_eq : (minpoly F y).natDegree = p := by
    obtain ⟨n, a, hn⟩ := IsPurelyInseparable.minpoly_eq_X_pow_sub_C F p (⟨y, hy_mem_E⟩ : E)
    have hmin_eq : minpoly F y = minpoly F (⟨y, hy_mem_E⟩ : E) :=
      minpoly.algebraMap_eq (algebraMap E L).injective ⟨y, hy_mem_E⟩
    have hdeg_pow : (minpoly F y).natDegree = p ^ n := by
      rw [hmin_eq, hn]
      exact Polynomial.natDegree_X_pow_sub_C a
    have hn_ne0 : n ≠ 0 := by
      intro hn0
      rw [hn0, pow_zero] at hdeg_pow
      have hM_bot : M = ⊥ := IntermediateField.finrank_eq_one_iff.mp (hdeg_M.trans hdeg_pow)
      exact hy_not_bot (hM_bot ▸ IntermediateField.subset_adjoin F ({y} : Set L) rfl)
    have hle1 : n ≤ 1 := by
      by_contra hgt
      push Not at hgt
      have hlt : p < p ^ n := by
        calc p = p ^ 1 := (pow_one p).symm
          _ < p ^ n := Nat.pow_lt_pow_right hp.out.one_lt hgt
      omega
    have hn1 : n = 1 := le_antisymm hle1 (Nat.one_le_iff_ne_zero.mpr hn_ne0)
    rw [hdeg_pow, hn1, pow_one]
  exact ⟨M, hME, hM_norm, hM_pi, hdeg_M.trans hdeg_eq⟩

/-- Abstract Galois step helper: if `S ≤ N` are intermediate fields of `L/F` with `N/F` finite
Galois whose Galois group is a `p`-group (`p` prime) and `S ≠ ⊥`, then there exists a Galois
intermediate field `M ≤ S` of degree `p` over `F`. -/
private theorem exists_galois_step_of_isPGroup
    {F L : Type*} [Field F] [Field L] [Algebra F L]
    {p : ℕ} [Fact p.Prime]
    (S N : IntermediateField F L) (hSN_le : S ≤ N) [FiniteDimensional F N] [IsGalois F N]
    (hS : S ≠ ⊥) (hNP : IsPGroup p (N ≃ₐ[F] N)) :
    ∃ M : IntermediateField F L, M ≤ S ∧ IsGalois F M ∧ Module.finrank F M = p := by
  let SN : IntermediateField F N :=
    { carrier := {x : N | (x : L) ∈ S}
      mul_mem' := fun hx hy ↦ S.mul_mem hx hy
      one_mem' := S.one_mem
      add_mem' := fun hx hy ↦ S.add_mem hx hy
      zero_mem' := S.zero_mem
      inv_mem' := fun _ hx ↦ S.inv_mem hx
      algebraMap_mem' := fun c ↦ S.algebraMap_mem c }
  let H : Subgroup (N ≃ₐ[F] N) := SN.fixingSubgroup
  have hH_ne : H ≠ ⊤ := by
    intro htop
    apply hS
    rw [eq_bot_iff]
    intro x hx
    have hxN : x ∈ N := hSN_le hx
    have hxSN : (⟨x, hxN⟩ : N) ∈ SN := hx
    have hfix : (⟨x, hxN⟩ : N) ∈ IntermediateField.fixedField H := by
      rw [IsGalois.fixedField_fixingSubgroup SN]
      exact hxSN
    rw [htop, IsGalois.fixedField_top] at hfix
    obtain ⟨c, hc⟩ := IntermediateField.mem_bot.mp hfix
    exact IntermediateField.mem_bot.mpr ⟨c, congrArg Subtype.val hc⟩
  obtain ⟨Q, hQnorm, hHQ, hQidx⟩ := exists_normal_subgroup_index_eq_prime hNP hH_ne
  let MQ : IntermediateField F N := IntermediateField.fixedField Q
  let M : IntermediateField F L := IntermediateField.lift MQ
  have hMQ_le_SN : MQ ≤ SN := by
    calc MQ = IntermediateField.fixedField Q := rfl
      _ ≤ IntermediateField.fixedField H := IntermediateField.fixedField_antitone hHQ
      _ = SN := IsGalois.fixedField_fixingSubgroup SN
  have hMS : M ≤ S := by
    intro x hx
    obtain ⟨y, hyMQ, rfl⟩ := hx
    exact hMQ_le_SN hyMQ
  have hMQ_gal : IsGalois F MQ := IsGalois.of_fixedField_normal_subgroup Q
  have hM_gal : IsGalois F M :=
    { to_isSeparable :=
        { isSeparable' := fun x ↦ by
            have h := Algebra.IsSeparable.isSeparable F
              ((IntermediateField.liftAlgEquiv MQ).symm x)
            simpa [IsSeparable, minpoly.algHom_eq (IntermediateField.liftAlgEquiv MQ).toAlgHom
              (IntermediateField.liftAlgEquiv MQ).injective] using h }
      to_normal := Normal.of_algEquiv (IntermediateField.liftAlgEquiv MQ) }
  have hM_deg : Module.finrank F M = p := by
    have heq_fin : Module.finrank F M = Module.finrank F MQ :=
      (IntermediateField.liftAlgEquiv MQ).toLinearEquiv.finrank_eq.symm
    rw [heq_fin]
    have hmul := Module.finrank_mul_finrank F MQ N
    rw [IntermediateField.finrank_fixedField_eq_card, ← IsGalois.card_aut_eq_finrank F N,
      mul_comm] at hmul
    have hidx := Subgroup.card_mul_index Q
    have hdeg_idx : Module.finrank F MQ = Q.index :=
      Nat.eq_of_mul_eq_mul_left Nat.card_pos (hmul.trans hidx.symm)
    exact hdeg_idx.trans hQidx
  exact ⟨M, hMS, hM_gal, hM_deg⟩

/-- Single step for **Kuhlmann, Corollary 7.17**: if `V ≤ K₀` and `K₁` is a finite nontrivial
intermediate field over `K₀` inside `L` with `p = ringExpChar 𝓀[K]` prime, then there exists an
intermediate field `M ≤ K₁` over `K₀` which is normal of degree `p` (either Galois or purely
inseparable). -/
private theorem exists_normal_step_over_ramificationField
    {K L : Type*} [Field K] [Field L] [Algebra K L] [Normal K L]
    [ValuativeRel K] [ValuativeRel L] [ValuativeExtension K L]
    [hp : Fact (ringExpChar 𝓀[K]).Prime]
    (K₀ : IntermediateField K L) (hVK₀ : ValuativeRel.ramificationField K (L := L) ≤ K₀)
    (K₁ : IntermediateField K₀ L) [FiniteDimensional K₀ K₁] (hK₁ : K₁ ≠ ⊥) :
    ∃ M : IntermediateField K₀ L, M ≤ K₁ ∧ Normal K₀ M ∧
      (IsGalois K₀ M ∨ IsPurelyInseparable K₀ M) ∧
      Module.finrank K₀ M = ringExpChar 𝓀[K] := by
  let p := ringExpChar 𝓀[K]
  let S : IntermediateField K₀ L := K₁ ⊓ separableClosure K₀ L
  by_cases hS : S = ⊥
  · have hpi : IsPurelyInseparable K₀ K₁ := by
      have : Algebra.IsAlgebraic K₀ K₁ := Algebra.IsAlgebraic.of_finite K₀ K₁
      have hsep_eq : separableClosure K₀ K₁ = ⊥ := by
        ext x
        simp only [IntermediateField.mem_bot, mem_separableClosure_iff]
        constructor
        · intro hx
          have hxS : (x : L) ∈ S := ⟨x.2, by
            change (x : L) ∈ separableClosure K₀ L
            rw [mem_separableClosure_iff]
            exact hx.map (IsScalarTower.toAlgHom K₀ K₁ L)
              (IsScalarTower.toAlgHom K₀ K₁ L).injective⟩
          rw [hS, IntermediateField.mem_bot] at hxS
          obtain ⟨c, hc⟩ := hxS
          exact ⟨c, Subtype.ext hc⟩
        · rintro ⟨c, rfl⟩
          exact isSeparable_algebraMap c
      exact separableClosure.eq_bot_iff.mp hsep_eq
    have hnot_char0 : ¬ CharZero K₀ := by
      intro h0
      have : Algebra.IsSeparable K₀ K₁ := inferInstance
      have hK₁_le : K₁ ≤ separableClosure K₀ L := fun x hx ↦ by
        rw [mem_separableClosure_iff]
        exact (Algebra.IsSeparable.isSeparable K₀ (⟨x, hx⟩ : K₁)).map
          (IsScalarTower.toAlgHom K₀ K₁ L) (IsScalarTower.toAlgHom K₀ K₁ L).injective
      have hSK₁ : S = K₁ := inf_eq_left.mpr hK₁_le
      exact hK₁ (hSK₁.symm.trans hS)
    let := ValuativeRel.comap (algebraMap K₀ L)
    have hKK₀ : ValuativeExtension K K₀ := valuativeExtension_of_intermediateField K₀
    have hExpK₀res : ExpChar 𝓀[K₀] p :=
      expChar_of_injective_ringHom (algebraMap 𝓀[K] 𝓀[K₀]).injective p
    have hCharK₀ : CharP K₀ p := by
      rcases CharP.exists K₀ with ⟨q, hq⟩
      have hq_ne0 : q ≠ 0 := by
        intro h0
        have : CharP K₀ 0 := h0 ▸ hq
        exact hnot_char0 (CharP.charP_to_charZero K₀)
      have hq_prime : q.Prime := (CharP.char_is_prime_or_zero K₀ q).resolve_right hq_ne0
      have hp_res : CharP 𝓀[K₀] p := (expChar_prime_iff 𝓀[K₀] hp.out).mp hExpK₀res
      have hq_res0 : (q : 𝓀[K₀]) = 0 := by
        have hq_int : (q : (ValuativeRel.valuation K₀).integer) = 0 := by
          apply Subtype.ext
          simp
        simpa using congrArg (IsLocalRing.residue (ValuativeRel.valuation K₀).integer) hq_int
      have hp_dvd_q : p ∣ q := (CharP.cast_eq_zero_iff 𝓀[K₀] p q).mp hq_res0
      have hqp : q = p := (hq_prime.dvd_iff_eq hp.out.ne_one).mp hp_dvd_q
      exact hqp ▸ hq
    obtain ⟨M, hME, hMn, hMpi, hMdeg⟩ :=
      exists_purelyInseparable_step_finrank_eq_prime (p := p) K₁ hK₁
    exact ⟨M, hME, hMn, Or.inr hMpi, hMdeg⟩
  · have : FiniteDimensional K₀ S := by
      let : Algebra S K₁ := RingHom.toAlgebra (IntermediateField.inclusion (inf_le_left : S ≤ K₁))
      have : IsScalarTower K₀ S K₁ := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
      exact FiniteDimensional.left K₀ S K₁
    have hS_sep : Algebra.IsSeparable K₀ S := by
      constructor
      intro x
      have hx : (x : L) ∈ separableClosure K₀ L := x.2.2
      rw [mem_separableClosure_iff] at hx
      have hmin := minpoly.algHom_eq (IsScalarTower.toAlgHom K₀ S L)
        (IsScalarTower.toAlgHom K₀ S L).injective x
      change (minpoly K₀ ((IsScalarTower.toAlgHom K₀ S L) x)).Separable at hx
      rwa [hmin] at hx
    let N : IntermediateField K₀ L := IntermediateField.normalClosure K₀ S L
    have : FiniteDimensional K₀ N := normalClosure.is_finiteDimensional K₀ S L
    have hN_sep : Algebra.IsSeparable K₀ N := by
      have hN_le : N ≤ separableClosure K₀ L := by
        dsimp only [N, IntermediateField.normalClosure]
        refine iSup_le fun f ↦ ?_
        rintro _ ⟨s, rfl⟩
        rw [mem_separableClosure_iff]
        exact (Algebra.IsSeparable.isSeparable K₀ s).map f f.injective
      constructor
      intro x
      have hx : (x : L) ∈ separableClosure K₀ L := hN_le x.2
      rw [mem_separableClosure_iff] at hx
      have hmin := minpoly.algHom_eq (IsScalarTower.toAlgHom K₀ N L)
        (IsScalarTower.toAlgHom K₀ N L).injective x
      change (minpoly K₀ ((IsScalarTower.toAlgHom K₀ N L) x)).Separable at hx
      rwa [hmin] at hx
    have : IsGalois K₀ N :=
      { to_isSeparable := hN_sep
        to_normal := normalClosure.normal K₀ S L }
    let := ValuativeRel.comap (algebraMap K₀ L)
    have hK₀L : ValuativeExtension K₀ L := ValuativeExtension.of_comap K₀ L
    have hKK₀ : ValuativeExtension K K₀ := valuativeExtension_of_intermediateField K₀
    have hchar_K₀ : ringExpChar 𝓀[K₀] = p := by
      have : ExpChar 𝓀[K₀] p := expChar_of_injective_ringHom (algebraMap 𝓀[K] 𝓀[K₀]).injective p
      exact ringExpChar.eq 𝓀[K₀] p
    have hGr_top : ValuativeRel.ramificationGroup K₀ (L := L) = ⊤ := by
      change (ValuativeRel.valuation L).valuationSubring.ramificationGroup K₀ = ⊤
      rw [← ValuationSubring.fixingSubgroup_ramificationField]
      have hV_bot : ValuativeRel.ramificationField K₀ (L := L) = ⊥ := by
        have h1 := ValuativeRel.ramificationField_intermediateField_restrictScalars
          (K := K) (L := L) K₀
        rw [sup_eq_left.mpr hVK₀] at h1
        ext y
        constructor
        · intro hy
          have hyK₀ : y ∈ K₀ := h1 ▸ hy
          exact IntermediateField.mem_bot.mpr ⟨⟨y, hyK₀⟩, rfl⟩
        · intro hy
          obtain ⟨c, rfl⟩ := IntermediateField.mem_bot.mp hy
          exact (ValuativeRel.ramificationField K₀ (L := L)).algebraMap_mem c
      change (ValuativeRel.ramificationField K₀ (L := L)).fixingSubgroup = ⊤
      rw [hV_bot, IntermediateField.fixingSubgroup_bot]
    have hφ_cont : Continuous ((AlgEquiv.restrictNormalHom N).comp
        (ValuativeRel.ramificationGroup K₀ (L := L)).subtype) :=
      (InfiniteGalois.restrictNormalHom_continuous N).comp continuous_subtype_val
    have hφ_surj : Function.Surjective ((AlgEquiv.restrictNormalHom N).comp
        (ValuativeRel.ramificationGroup K₀ (L := L)).subtype) := by
      intro τ
      obtain ⟨σ, hστ⟩ := AlgEquiv.restrictNormalHom_surjective L τ
      exact ⟨⟨σ, hGr_top ▸ Subgroup.mem_top σ⟩, hστ⟩
    have hN_proP : ValuativeRel.IsProPGroup p (N ≃ₐ[K₀] N) := by
      have h1 := isProPGroup_ramificationGroup (K := K₀) (L := L)
      rw [hchar_K₀] at h1
      exact h1.of_continuous_surjective _ hφ_cont hφ_surj
    have : DiscreteTopology (N ≃ₐ[K₀] N) := Finite.instDiscreteTopology
    have hNP : IsPGroup p (N ≃ₐ[K₀] N) := ValuativeRel.isProPGroup_iff_isPGroup.mp hN_proP
    obtain ⟨M, hMS, hM_gal, hM_deg⟩ :=
      exists_galois_step_of_isPGroup S N (IntermediateField.le_normalClosure S) hS hNP
    exact ⟨M, hMS.trans inf_le_left, hM_gal.to_normal, Or.inl hM_gal, hM_deg⟩

end TowerHelpers

section Corollary717

variable {K L : Type*} [Field K] [Field L] [Algebra K L] [Normal K L]
  [ValuativeRel K] [ValuativeRel L] [ValuativeExtension K L]

/-- **Kuhlmann, Corollary 7.17**: let `(L/K, v)` be a normal algebraic extension with
`p = ringExpChar 𝓀[K]` prime, and let `V ≤ K₀ ≤ K₁ ≤ L` with `K₁ / K₀` finite. Then there is a
finite tower `K₀ = F 0 ≤ F 1 ≤ ⋯ ≤ F m = K₁` of intermediate fields of `L/K` such that each step
`F (i + 1) / F i` is normal of degree `p` (either Galois or purely inseparable). -/
theorem exists_tower_normal_finrank_eq_residueExpChar
    [hp : Fact (ringExpChar 𝓀[K]).Prime]
    (K₀ K₁ : IntermediateField K L)
    (hVK₀ : ValuativeRel.ramificationField K (L := L) ≤ K₀)
    (h01 : K₀ ≤ K₁)
    [hfin : FiniteDimensional K₀ (IntermediateField.extendScalars h01)] :
    ∃ (m : ℕ) (F : Fin (m + 1) → IntermediateField K L)
      (hle : ∀ i : Fin m, F i.castSucc ≤ F i.succ),
      F 0 = K₀ ∧ F (Fin.last m) = K₁ ∧
      ∀ i : Fin m,
        Normal (F i.castSucc) (IntermediateField.extendScalars (hle i)) ∧
        (IsGalois (F i.castSucc) (IntermediateField.extendScalars (hle i)) ∨
          IsPurelyInseparable (F i.castSucc) (IntermediateField.extendScalars (hle i))) ∧
        Module.finrank (F i.castSucc) (IntermediateField.extendScalars (hle i)) =
          ringExpChar 𝓀[K] := by
  suffices ∀ (d : ℕ) (K₀ K₁ : IntermediateField K L)
      (hVK₀ : ValuativeRel.ramificationField K (L := L) ≤ K₀)
      (h01 : K₀ ≤ K₁) [FiniteDimensional K₀ (IntermediateField.extendScalars h01)],
      Module.finrank K₀ (IntermediateField.extendScalars h01) = d →
      ∃ (m : ℕ) (F : Fin (m + 1) → IntermediateField K L)
        (hle : ∀ i : Fin m, F i.castSucc ≤ F i.succ),
        F 0 = K₀ ∧ F (Fin.last m) = K₁ ∧
        ∀ i : Fin m,
          Normal (F i.castSucc) (IntermediateField.extendScalars (hle i)) ∧
          (IsGalois (F i.castSucc) (IntermediateField.extendScalars (hle i)) ∨
            IsPurelyInseparable (F i.castSucc) (IntermediateField.extendScalars (hle i))) ∧
          Module.finrank (F i.castSucc) (IntermediateField.extendScalars (hle i)) =
            ringExpChar 𝓀[K] by
    exact this _ K₀ K₁ hVK₀ h01 rfl
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro K₀ K₁ hVK₀ h01 _ hd
    let E : IntermediateField K₀ L := IntermediateField.extendScalars h01
    by_cases hE : E = ⊥
    · have hK₀K₁ : K₀ = K₁ := by
        apply le_antisymm h01
        intro x hx
        have hxE : x ∈ E := hx
        rw [hE, IntermediateField.mem_bot] at hxE
        obtain ⟨c, rfl⟩ := hxE
        exact c.2
      exact ⟨0, fun _ ↦ K₀, fun i ↦ Fin.elim0 i, rfl, hK₀K₁, fun i ↦ Fin.elim0 i⟩
    · obtain ⟨M, hME, hMnorm, hMtype, hMdeg⟩ :=
        exists_normal_step_over_ramificationField K₀ hVK₀ E hE
      let M' : IntermediateField K L := M.restrictScalars K
      have hK₀M' : K₀ ≤ M' := fun x hx ↦ M.algebraMap_mem ⟨x, hx⟩
      have hM'K₁ : M' ≤ K₁ := fun x hx ↦ hME hx
      have hVM' : ValuativeRel.ramificationField K (L := L) ≤ M' := hVK₀.trans hK₀M'
      have eM : M ≃ₐ[K₀] IntermediateField.extendScalars hK₀M' :=
        { toFun := fun x ↦ ⟨x.1, x.2⟩
          invFun := fun x ↦ ⟨x.1, x.2⟩
          left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
          map_mul' := fun _ _ ↦ rfl, map_add' := fun _ _ ↦ rfl
          commutes' := fun _ ↦ rfl }
      have hM'_norm : Normal K₀ (IntermediateField.extendScalars hK₀M') :=
        Normal.of_algEquiv eM
      have hM'_type : IsGalois K₀ (IntermediateField.extendScalars hK₀M') ∨
          IsPurelyInseparable K₀ (IntermediateField.extendScalars hK₀M') := by
        rcases hMtype with hgal | hpi
        · exact Or.inl
            { to_isSeparable :=
                { isSeparable' := fun x ↦ by
                    have h := Algebra.IsSeparable.isSeparable K₀ (eM.symm x)
                    simpa [IsSeparable, minpoly.algHom_eq eM.toAlgHom eM.injective] using h }
              to_normal := hM'_norm }
        · refine Or.inr ⟨⟨fun x ↦ ?_⟩, fun x hx ↦ ?_⟩
          · have h := ((IsPurelyInseparable.isIntegral (F := K₀) (E := M)).isIntegral
              (eM.symm x)).map eM.toAlgHom
            simpa using h
          · have hx' : IsSeparable K₀ (eM.symm x) := by
              simpa [IsSeparable, minpoly.algHom_eq eM.symm.toAlgHom eM.symm.injective] using hx
            obtain ⟨c, hc⟩ := IsPurelyInseparable.inseparable K₀ (eM.symm x) hx'
            exact ⟨c, by rw [← eM.commutes c, hc, eM.apply_symm_apply]⟩
      have hM'_deg : Module.finrank K₀ (IntermediateField.extendScalars hK₀M') =
          ringExpChar 𝓀[K] :=
        eM.toLinearEquiv.finrank_eq.symm.trans hMdeg
      let E' : IntermediateField M' L := IntermediateField.extendScalars hM'K₁
      let : Algebra K₀ M' := RingHom.toAlgebra (IntermediateField.inclusion hK₀M').toRingHom
      let : Algebra K₀ E' := RingHom.toAlgebra ((algebraMap M' E').comp (algebraMap K₀ M'))
      have : IsScalarTower K₀ M' E' := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
      have eEE' : E ≃ₗ[K₀] E' :=
        { toFun := fun x ↦ ⟨x.1, x.2⟩
          invFun := fun x ↦ ⟨x.1, x.2⟩
          left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
      have : FiniteDimensional K₀ E' := Module.Finite.equiv eEE'
      have : FiniteDimensional M' E' := FiniteDimensional.right K₀ M' E'
      have eMM' : M ≃ₗ[K₀] M' :=
        { toFun := fun x ↦ ⟨x.1, x.2⟩
          invFun := fun x ↦ ⟨x.1, x.2⟩
          left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
      have hmul : Module.finrank K₀ M' * Module.finrank M' E' = d := by
        rw [Module.finrank_mul_finrank K₀ M' E', ← eEE'.finrank_eq, hd]
      have hd'_lt : Module.finrank M' E' < d := by
        rw [← hmul, ← eMM'.finrank_eq, hMdeg]
        have hpos : 0 < Module.finrank M' E' := Module.finrank_pos
        exact lt_mul_of_one_lt_left hpos hp.out.one_lt
      obtain ⟨m, F, hle, hF0, hFlast, hstep⟩ :=
        ih (Module.finrank M' E') hd'_lt M' K₁ hVM' hM'K₁ rfl
      refine ⟨m + 1, Fin.cons K₀ F, ?_, rfl, ?_, ?_⟩
      · intro i
        refine Fin.cases ?_ (fun j ↦ hle j) i
        simpa [hF0] using hK₀M'
      · simpa using hFlast
      · intro i
        refine Fin.cases ?_ (fun j ↦ hstep j) i
        dsimp only [Fin.cons_zero, Fin.castSucc_zero, Fin.succ_zero_eq_one, Fin.cons_one]
        have hstep0 : ∀ (B : IntermediateField K L) (h : K₀ ≤ B), B = M' →
            Normal K₀ (IntermediateField.extendScalars h) ∧
            (IsGalois K₀ (IntermediateField.extendScalars h) ∨
              IsPurelyInseparable K₀ (IntermediateField.extendScalars h)) ∧
            Module.finrank K₀ (IntermediateField.extendScalars h) = ringExpChar 𝓀[K] := by
          rintro _ _ rfl
          exact ⟨hM'_norm, hM'_type, hM'_deg⟩
        exact hstep0 (F 0) _ hF0

/-- **Kuhlmann, Corollary 7.17** (equal characteristic `p` refinement): when `CharP K p` with
`p = ringExpChar 𝓀[K]` prime, every Galois step in the tower of
`exists_tower_normal_finrank_eq_residueExpChar` is an Artin–Schreier extension. -/
theorem exists_tower_artinSchreier_or_purelyInseparable
    [hp : Fact (ringExpChar 𝓀[K]).Prime] [CharP K (ringExpChar 𝓀[K])]
    (K₀ K₁ : IntermediateField K L)
    (hVK₀ : ValuativeRel.ramificationField K (L := L) ≤ K₀)
    (h01 : K₀ ≤ K₁)
    [FiniteDimensional K₀ (IntermediateField.extendScalars h01)] :
    ∃ (m : ℕ) (F : Fin (m + 1) → IntermediateField K L)
      (hle : ∀ i : Fin m, F i.castSucc ≤ F i.succ),
      F 0 = K₀ ∧ F (Fin.last m) = K₁ ∧
      ∀ i : Fin m,
        let E := IntermediateField.extendScalars (hle i)
        Normal (F i.castSucc) E ∧ Module.finrank (F i.castSucc) E = ringExpChar 𝓀[K] ∧
        ((∃ α : E, (∃ c : F i.castSucc, α ^ ringExpChar 𝓀[K] - α = algebraMap _ _ c) ∧
            IntermediateField.adjoin (F i.castSucc) ({α} : Set E) = ⊤) ∨
          IsPurelyInseparable (F i.castSucc) E) := by
  obtain ⟨m, F, hle, hF0, hFlast, hstep⟩ :=
    exists_tower_normal_finrank_eq_residueExpChar K₀ K₁ hVK₀ h01
  refine ⟨m, F, hle, hF0, hFlast, fun i ↦ ?_⟩
  obtain ⟨hnorm, htype, hdeg⟩ := hstep i
  refine ⟨hnorm, hdeg, ?_⟩
  rcases htype with hgal | hpi
  · have : CharP (F i.castSucc) (ringExpChar 𝓀[K]) :=
      charP_of_injective_algebraMap (algebraMap K (F i.castSucc)).injective (ringExpChar 𝓀[K])
    exact Or.inl (exists_artinSchreier_generator_of_finrank_eq_prime hdeg)
  · exact Or.inr hpi

end Corollary717

end ValuativeExtension
