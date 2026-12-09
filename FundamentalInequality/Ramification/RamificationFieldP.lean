/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import FundamentalInequality.Ramification.ValueGroupPGroup
public import Mathlib.FieldTheory.PrimitiveElement
public import Mathlib.RingTheory.Trace.Basic

/-!
# The ramification group is a pro-`p`-group (Kuhlmann, Theorem 7.16)

Let `(L/K, v)` be a normal algebraic extension of valued fields (arbitrary degree, rank, and
characteristic, separable or inseparable), with ramification group `G^r = ramificationGroup K`
and ramification field `V = ramificationField K`, and let `p = ringExpChar 𝓀[K]` be the
characteristic exponent of the residue field of `K`.

This file proves **Kuhlmann, Theorem 7.16**:

* `ValuativeRel.restrictNormalHom_separableClosure_bijective` and
  `ValuativeRel.restrictNormalHomSeparableClosureContinuous` : for any normal algebraic extension
  `L/K`, restriction to `separableClosure K L` is a topological group isomorphism
  `(L ≃ₐ[K] L) ≃ₜ* (separableClosure K L ≃ₐ[K] separableClosure K L)`.
* `ValuativeExtension.isProPGroup_gal_separableClosure_over_ramificationField`,
  `ValuativeExtension.isProPGroup_ramificationGroup`,
  `ValuativeExtension.isPGroup_ramificationGroup` : `G^r` is a pro-`p`-group (and a finite
  `p`-group when `L/K` is finite), so `K^s / V` is a `p`-extension.
* `ValuativeExtension.ramificationGroup_eq_bot_of_charZero`,
  `ValuativeExtension.ramificationField_eq_top_of_charZero` : when `CharZero 𝓀[K]`, `G^r = ⊥`
  and `V = ⊤`.
* `ValuativeExtension.isPGroup_valueGroupQuotient_ramificationField` : `vL / vV` is a `p`-group.
* `ValuativeExtension.isPurelyInseparable_residueField_ramificationField` : `𝓀[L] / 𝓀[V]` is
  purely inseparable.
* `ValuativeExtension.exists_finrank_ramificationField_eq_pow` : for finite `L/K`, `[L : V]` is a
  power of `p`.

## References

* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §7.5, Theorem 7.16.
-/

@[expose] public section

open scoped Pointwise ValuativeRel

namespace ValuativeRel

section SeparableClosureTop

variable {K L : Type*} [Field K] [Field L] [Algebra K L] [Normal K L]

/-- For a normal algebraic extension `L/K`, restriction to `separableClosure K L` is bijective. -/
theorem restrictNormalHom_separableClosure_bijective :
    Function.Bijective (AlgEquiv.restrictNormalHom (F := K) (K₁ := L) (separableClosure K L)) := by
  refine ⟨fun σ τ h ↦ ?_, AlgEquiv.restrictNormalHom_surjective L⟩
  ext x
  let S := separableClosure K L
  let q := ringExpChar S
  have : ExpChar L q := expChar_of_injective_ringHom (algebraMap S L).injective q
  obtain ⟨n, a, ha⟩ := IsPurelyInseparable.pow_mem S q x
  have hcommσ := AlgEquiv.restrictNormal_commutes σ S a
  have hcommτ := AlgEquiv.restrictNormal_commutes τ S a
  change ((AlgEquiv.restrictNormalHom S σ) a : L) = σ a.1 at hcommσ
  change ((AlgEquiv.restrictNormalHom S τ) a : L) = τ a.1 at hcommτ
  have hpow : (σ x - τ x) ^ q ^ n = 0 := by
    rw [sub_pow_expChar_pow (p := q), ← map_pow, ← map_pow, ← ha]
    change σ a.1 - τ a.1 = 0
    rw [← hcommσ, ← hcommτ, h, sub_self]
  exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero hpow)

/-- For a normal algebraic extension `L/K`, restriction to `separableClosure K L` is a topological
group isomorphism `(L ≃ₐ[K] L) ≃ₜ* (separableClosure K L ≃ₐ[K] separableClosure K L)`. -/
noncomputable def restrictNormalHomSeparableClosureContinuous :
    (L ≃ₐ[K] L) ≃ₜ* (separableClosure K L ≃ₐ[K] separableClosure K L) :=
  let e : (L ≃ₐ[K] L) ≃* (separableClosure K L ≃ₐ[K] separableClosure K L) :=
    MulEquiv.ofBijective (AlgEquiv.restrictNormalHom (separableClosure K L))
      restrictNormalHom_separableClosure_bijective
  { toMulEquiv := e
    continuous_toFun := InfiniteGalois.restrictNormalHom_continuous (separableClosure K L)
    continuous_invFun := by
      change Continuous e.symm.toMonoidHom
      apply continuous_of_continuousAt_one e.symm.toMonoidHom (continuousAt_def.mpr _)
      intro U hU
      rw [map_one, krullTopology_mem_nhds_one_iff] at hU
      obtain ⟨M, hM_fin, hMU⟩ := hU
      classical
      let S := separableClosure K L
      let q := ringExpChar S
      have : ExpChar L q := expChar_of_injective_ringHom (algebraMap S L).injective q
      let b := Module.finBasis K M
      have hpow : ∀ i, ∃ (n : ℕ) (a : S), (a : L) = (b i : L) ^ q ^ n :=
        fun i ↦ IsPurelyInseparable.pow_mem S q (b i : L)
      choose n a ha using hpow
      let M' : IntermediateField K S := IntermediateField.adjoin K (Set.range a)
      have hM'_fin : FiniteDimensional K M' :=
        IntermediateField.finiteDimensional_adjoin fun x _ ↦
          (Algebra.IsAlgebraic.isAlgebraic x).isIntegral
      have hM'_open : IsOpen (M'.fixingSubgroup : Set (S ≃ₐ[K] S)) :=
        IntermediateField.fixingSubgroup_isOpen M'
      rw [mem_nhds_iff]
      refine ⟨(M'.fixingSubgroup : Set (S ≃ₐ[K] S)), ?_, hM'_open, Subgroup.one_mem _⟩
      intro τ hτ
      apply hMU
      change e.symm τ ∈ M.fixingSubgroup
      rw [IntermediateField.mem_fixingSubgroup_iff]
      intro x hxM
      have hspan : (⟨x, hxM⟩ : M) ∈ Submodule.span K (Set.range b) := by
        rw [b.span_eq]
        trivial
      suffices ∀ y ∈ Submodule.span K (Set.range b), (e.symm τ) (y : L) = (y : L) from
        this ⟨x, hxM⟩ hspan
      intro y hy
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
      · rintro _ ⟨i, rfl⟩
        have hfix_a : τ (a i) = a i :=
          (IntermediateField.mem_fixingSubgroup_iff M' τ).mp hτ (a i)
            (IntermediateField.subset_adjoin K _ ⟨i, rfl⟩)
        have hcomm := AlgEquiv.restrictNormal_commutes (e.symm τ) S (a i)
        change ((e (e.symm τ)) (a i) : L) = (e.symm τ) (a i).1 at hcomm
        rw [e.apply_symm_apply, hfix_a] at hcomm
        have hpow0 : ((e.symm τ) (b i : L) - (b i : L)) ^ q ^ n i = 0 := by
          rw [sub_pow_expChar_pow (p := q), ← map_pow, ← ha i, ← hcomm, sub_self]
        exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero hpow0)
      · simp
      · intro u v _ _ hu hv
        change (e.symm τ) ((u : L) + (v : L)) = (u : L) + (v : L)
        rw [map_add, hu, hv]
      · intro c u _ hu
        have hc : ((c • u : M) : L) = algebraMap K L c * (u : L) := by
          simp [Algebra.smul_def]
        rw [hc, map_mul, AlgEquiv.commutes, hu] }

end SeparableClosureTop

end ValuativeRel

namespace ValuativeExtension

section Theorem716

variable {K L : Type*} [Field K] [Field L] [Algebra K L] [Normal K L]
  [ValuativeRel K] [ValuativeRel L] [ValuativeExtension K L]

private theorem natCast_ne_zero_of_prime_ne_expChar {k : Type*} [Field k] {p q : ℕ}
    [hExp : ExpChar k p] (hq : q.Prime) (hqp : q ≠ p) : (q : k) ≠ 0 := by
  cases hExp with
  | zero => exact Nat.cast_ne_zero.mpr hq.ne_zero
  | prime hp =>
    intro h0
    have hdvd : p ∣ q := (CharP.cast_eq_zero_iff k p q).mp h0
    rcases hq.eq_one_or_self_of_dvd p hdvd with h1 | rfl
    · exact hp.ne_one h1
    · exact hqp rfl

/-- Abstract trace contradiction of **Kuhlmann, Theorem 7.16**: if `E/F` is a finite Galois
extension embedded in `(L, B)` such that every `τ ∈ Gal(E/F)` satisfies `τ x / x - 1 ∈ B.nonunits`,
then `Gal(E/F)` is a `p`-group for `p = ExpChar (ResidueField B)`. -/
private theorem isPGroup_of_ramification_hom
    {F E L' : Type*} [Field F] [Field E] [Field L'] [Algebra F E]
    [FiniteDimensional F E] [IsGalois F E]
    (B : ValuationSubring L') (p : ℕ) [ExpChar (IsLocalRing.ResidueField B) p]
    (ι : E →+* L')
    (hgr : ∀ (τ : E ≃ₐ[F] E) (x : E), x ≠ 0 → ι (τ x) / ι x - 1 ∈ B.nonunits) :
    IsPGroup p (E ≃ₐ[F] E) := by
  have hp_pos : p ≠ 0 := (expChar_pos (IsLocalRing.ResidueField B) p).ne'
  by_contra hnot
  have hex_q : ∃ q : ℕ, q.Prime ∧ q ∣ Nat.card (E ≃ₐ[F] E) ∧ q ≠ p := by
    by_contra hnone
    push Not at hnone
    apply hnot
    rw [isPGroup_iff_primeFactors_card_subset hp_pos]
    intro q hq
    rw [Nat.mem_primeFactors] at hq
    have hqp : q = p := hnone q hq.1 hq.2.1
    rw [Nat.mem_primeFactors, hqp]
    exact ⟨hqp ▸ hq.1, dvd_rfl, hp_pos⟩
  obtain ⟨q, hq_prime, hq_dvd, hqp⟩ := hex_q
  have : Fact q.Prime := ⟨hq_prime⟩
  have hq_res_ne : (q : IsLocalRing.ResidueField B) ≠ 0 :=
    natCast_ne_zero_of_prime_ne_expChar hq_prime hqp
  have hq_not_nu : (q : L') ∉ B.nonunits := by
    intro hnu
    apply hq_res_ne
    rw [← map_natCast (IsLocalRing.residue B), IsLocalRing.residue_eq_zero_iff]
    exact ValuationSubring.coe_mem_nonunits_iff.mp hnu
  have hq_E_ne : (q : E) ≠ 0 := by
    intro h0
    apply hq_not_nu
    have hL : (q : L') = 0 := by simpa using congrArg ι h0
    rw [hL]
    exact B.nonunits.zero_mem
  rw [Nat.card_eq_fintype_card] at hq_dvd
  obtain ⟨σ, hσ_ord⟩ := exists_prime_orderOf_dvd_card q hq_dvd
  let K₀ : IntermediateField F E := IntermediateField.fixedField (Subgroup.zpowers σ)
  have hfinK₀E : Module.finrank K₀ E = q := by
    rw [IntermediateField.finrank_fixedField_eq_card, Nat.card_zpowers, hσ_ord]
  have hq_K₀_ne : (q : K₀) ≠ 0 := fun h0 ↦
    hq_E_ne (by simpa using congrArg (algebraMap K₀ E) h0)
  obtain ⟨a, ha_prim⟩ := Field.exists_primitive_element K₀ E
  let b : E := a - algebraMap K₀ E (Algebra.trace K₀ E a / (q : K₀))
  have hb_ne : b ≠ 0 := by
    intro hb0
    have ha_mem : a ∈ (⊥ : IntermediateField K₀ E) :=
      IntermediateField.mem_bot.mpr ⟨_, (sub_eq_zero.mp hb0).symm⟩
    have htop_bot : (⊤ : IntermediateField K₀ E) = ⊥ := by
      rw [← ha_prim, eq_bot_iff, IntermediateField.adjoin_le_iff]
      intro y hy
      rw [Set.mem_singleton_iff.mp hy]
      exact ha_mem
    have h1 : Module.finrank K₀ E = 1 := by
      rw [← IntermediateField.finrank_top' (F := K₀) (E := E), htop_bot,
        IntermediateField.finrank_bot]
    have := hq_prime.one_lt
    omega
  have hb_trace : Algebra.trace K₀ E b = 0 := by
    simp only [b, map_sub, Algebra.trace_algebraMap]
    rw [hfinK₀E, nsmul_eq_mul, mul_div_cancel₀ _ hq_K₀_ne, sub_self]
  have hsum_nu : (∑ τ : E ≃ₐ[K₀] E, (ι (τ b) / ι b - 1)) ∈ B.nonunits := by
    refine B.nonunits.sum_mem fun τ _ ↦ ?_
    let τF : E ≃ₐ[F] E := (K₀.fixingSubgroupEquiv.symm τ).1
    have hτF : τF b = τ b := congrFun (K₀.coe_fixingSubgroupEquiv_symm_apply τ) b
    rw [← hτF]
    exact hgr τF b hb_ne
  have htrace_sum : ∑ τ : E ≃ₐ[K₀] E, ι (τ b) = 0 := by
    have htr := trace_eq_sum_automorphisms (K := K₀) (L := E) b
    rw [hb_trace, map_zero] at htr
    simpa [map_sum] using (congrArg ι htr).symm
  have hsum_eq : (∑ τ : E ≃ₐ[K₀] E, (ι (τ b) / ι b - 1)) = -(q : L') := by
    rw [Finset.sum_sub_distrib]
    simp_rw [div_eq_mul_inv]
    rw [← Finset.sum_mul, htrace_sum, zero_mul, zero_sub,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, ← Nat.card_eq_fintype_card,
      IsGalois.card_aut_eq_finrank K₀ E, hfinK₀E]
  rw [hsum_eq] at hsum_nu
  exact hq_not_nu (by simpa using B.nonunits.neg_mem hsum_nu)

/-- **Kuhlmann, Theorem 7.16** (`K^s / V` is a `p`-extension): the Galois group of
`separableClosure V L / V` (which equals `(L/K)^sep / V`) is a pro-`p`-group for
`p = ringExpChar 𝓀[K]`. -/
theorem isProPGroup_gal_separableClosure_over_ramificationField :
    ValuativeRel.IsProPGroup (ringExpChar 𝓀[K])
      (separableClosure (ValuativeRel.ramificationField K (L := L)) L ≃ₐ[
          ValuativeRel.ramificationField K (L := L)]
        separableClosure (ValuativeRel.ramificationField K (L := L)) L) := by
  let B := (ValuativeRel.valuation L).valuationSubring
  let V := ValuativeRel.ramificationField K (L := L)
  let S := separableClosure V L
  let p := ringExpChar 𝓀[K]
  have hExpL : ExpChar 𝓀[L] p :=
    expChar_of_injective_ringHom (algebraMap 𝓀[K] 𝓀[L]).injective p
  let eL := integerEquivValuationSubring L
  have : IsLocalHom eL.toRingHom :=
    ⟨fun _ hx ↦ by simpa [eL] using hx.map eL.symm.toRingHom⟩
  let eRes : 𝓀[L] ≃+* IsLocalRing.ResidueField B := IsLocalRing.ResidueField.mapEquiv eL
  have : ExpChar (IsLocalRing.ResidueField B) p :=
    expChar_of_injective_ringHom eRes.toRingHom.injective p
  rw [ValuativeRel.isProPGroup_gal_iff_forall_finiteGalois]
  intro E _ _
  let ι : E →+* L := S.val.toRingHom.comp E.val.toRingHom
  refine isPGroup_of_ramification_hom (F := V) (E := E) B p ι fun τ x hx ↦ ?_
  let τS : S ≃ₐ[V] S := τ.liftNormal S
  let τL_V : L ≃ₐ[V] L :=
    (ValuativeRel.restrictNormalHomSeparableClosureContinuous (K := V) (L := L)).symm τS
  let τL : L ≃ₐ[K] L := (V.fixingSubgroupEquiv.symm τL_V).1
  have hτL_gr : τL ∈ B.ramificationGroup K := by
    rw [← ValuationSubring.fixingSubgroup_ramificationField B]
    exact (V.fixingSubgroupEquiv.symm τL_V).2
  have hτL_x : τL (ι x) = ι (τ x) := by
    have h1 : τL (ι x) = τL_V (x.1.1 : L) :=
      congrFun (V.coe_fixingSubgroupEquiv_symm_apply τL_V) x.1.1
    have h2 := AlgEquiv.restrictNormal_commutes τL_V S x.1
    change ((ValuativeRel.restrictNormalHomSeparableClosureContinuous (K := V) (L := L) τL_V)
      x.1 : L) = τL_V x.1.1 at h2
    rw [ContinuousMulEquiv.apply_symm_apply] at h2
    have h3 := AlgEquiv.liftNormal_commutes τ S x
    rw [h1, ← h2]
    exact congrArg (fun z : S ↦ (z.1 : L)) h3
  rw [← hτL_x]
  exact (ValuationSubring.mem_ramificationGroup_iff.mp hτL_gr) (ι x)
    (fun h0 ↦ hx (Subtype.ext (Subtype.ext h0)))

/-- **Kuhlmann, Theorem 7.16** (`G^r` is a pro-`p`-group): the ramification group
`ValuativeRel.ramificationGroup K (L := L)` (with the subspace Krull topology) is a
pro-`p`-group, where `p = ringExpChar 𝓀[K]`. -/
theorem isProPGroup_ramificationGroup :
    ValuativeRel.IsProPGroup (ringExpChar 𝓀[K]) (ValuativeRel.ramificationGroup K (L := L)) := by
  let V := ValuativeRel.ramificationField K (L := L)
  have hfix : V.fixingSubgroup = ValuativeRel.ramificationGroup K (L := L) :=
    ValuativeRel.fixingSubgroup_ramificationField
  let e2 : V.fixingSubgroup ≃ₜ* (ValuativeRel.ramificationGroup K (L := L)) :=
    { toMulEquiv := MulEquiv.subgroupCongr hfix
      continuous_toFun := continuous_subtype_val.subtype_mk _
      continuous_invFun := continuous_subtype_val.subtype_mk _ }
  let eAll : (separableClosure V L ≃ₐ[V] separableClosure V L) ≃ₜ*
      ValuativeRel.ramificationGroup K (L := L) :=
    ((ValuativeRel.restrictNormalHomSeparableClosureContinuous (K := V) (L := L)).symm.trans
      (ValuativeRel.fixingSubgroupEquivContinuous V).symm).trans e2
  exact (isProPGroup_gal_separableClosure_over_ramificationField (K := K) (L := L))
    |>.of_continuousMulEquiv eAll

/-- **Kuhlmann, Theorem 7.16** (finite case): when `L/K` is finite normal, `G^r` is a `p`-group
where `p = ringExpChar 𝓀[K]`. -/
theorem isPGroup_ramificationGroup [FiniteDimensional K L] :
    IsPGroup (ringExpChar 𝓀[K]) (ValuativeRel.ramificationGroup K (L := L)) := by
  have : DiscreteTopology (ValuativeRel.ramificationGroup K (L := L)) :=
    Finite.instDiscreteTopology
  exact ValuativeRel.isProPGroup_iff_isPGroup.mp (isProPGroup_ramificationGroup (K := K) (L := L))

/-- **Kuhlmann, Theorem 7.16** (residue characteristic `0`, group form): if `CharZero 𝓀[K]`, then
`G^r(L/K, v) = ⊥`. -/
theorem ramificationGroup_eq_bot_of_charZero [CharZero 𝓀[K]] :
    ValuativeRel.ramificationGroup K (L := L) = ⊥ := by
  let V := ValuativeRel.ramificationField K (L := L)
  have hp1 : ringExpChar 𝓀[K] = 1 := ringExpChar.eq 𝓀[K] 1
  have hpro1 : ValuativeRel.IsProPGroup 1 (separableClosure V L ≃ₐ[V] separableClosure V L) :=
    hp1 ▸ isProPGroup_gal_separableClosure_over_ramificationField (K := K) (L := L)
  have : Subsingleton (separableClosure V L ≃ₐ[V] separableClosure V L) :=
    ValuativeRel.subsingleton_of_isProPGroup_one hpro1
  rw [eq_bot_iff]
  intro σ hσ
  rw [Subgroup.mem_bot]
  have hσV : σ ∈ V.fixingSubgroup :=
    (ValuativeRel.fixingSubgroup_ramificationField (K := K) (L := L)).symm ▸ hσ
  let τ : L ≃ₐ[V] L := V.fixingSubgroupEquiv ⟨σ, hσV⟩
  have hτ1 : τ = 1 :=
    (ValuativeRel.restrictNormalHomSeparableClosureContinuous (K := V) (L := L)).injective
      (Subsingleton.elim (α := separableClosure V L ≃ₐ[V] separableClosure V L) _ _)
  have hσ1 : (⟨σ, hσV⟩ : V.fixingSubgroup) = 1 :=
    V.fixingSubgroupEquiv.injective (by simpa [τ] using hτ1)
  exact congrArg Subtype.val hσ1

/-- **Kuhlmann, Theorem 7.16** (residue characteristic `0`, field form): if `CharZero 𝓀[K]`, then
`V = ⊤` (since `CharZero 𝓀[K]` implies `CharZero K`, hence `L/K` is separable). -/
theorem ramificationField_eq_top_of_charZero [CharZero 𝓀[K]] :
    ValuativeRel.ramificationField K (L := L) = ⊤ := by
  have : CharZero K := ⟨fun a b h ↦ by
    have hO : (a : 𝒪[K]) = (b : 𝒪[K]) := Subtype.ext (by simpa using h)
    have hres : (a : 𝓀[K]) = (b : 𝓀[K]) := by
      rw [← map_natCast (IsLocalRing.residue 𝒪[K]), ← map_natCast (IsLocalRing.residue 𝒪[K]), hO]
    exact Nat.cast_injective hres⟩
  have : Algebra.IsSeparable K L := inferInstance
  rw [ValuativeRel.ramificationField_eq_fixedField,
    ramificationGroup_eq_bot_of_charZero (K := K) (L := L)]
  exact IntermediateField.fixedField_bot

/-- **Kuhlmann, Theorem 7.16** (`vL / vV` is a `p`-group): for any normal algebraic valuative
extension `L/K`, the value-group quotient `vL / vV` is a `p`-group for `p = ringExpChar 𝓀[K]`. -/
theorem isPGroup_valueGroupQuotient_ramificationField :
    letI := ValuativeRel.comap (algebraMap (ValuativeRel.ramificationField K (L := L)) L)
    haveI : ValuativeExtension (ValuativeRel.ramificationField K (L := L)) L :=
      ValuativeExtension.of_comap _ L
    IsPGroup (ringExpChar 𝓀[K])
      ((ValuativeRel.ValueGroupWithZero L)ˣ ⧸
        valueGroupSubgroup (ValuativeRel.ramificationField K (L := L)) L) := by
  let V := ValuativeRel.ramificationField K (L := L)
  let S := separableClosure V L
  let := ValuativeRel.comap (algebraMap V L)
  let := ValuativeRel.comap (algebraMap S L)
  have hKV : ValuativeExtension K V := valuativeExtension_of_intermediateField V
  have hVL : ValuativeExtension V L := ValuativeExtension.of_comap V L
  have hSL : ValuativeExtension S L := ValuativeExtension.of_comap S L
  have hVS : ValuativeExtension V S := ⟨fun _ _ ↦ by
    rw [ValuativeRel.comap_vle_iff, ValuativeRel.comap_vle_iff]
    rfl⟩
  have hp_VS : IsPGroup (ringExpChar 𝓀[K])
      ((ValuativeRel.ValueGroupWithZero S)ˣ ⧸ valueGroupSubgroup V S) :=
    isPGroup_valueGroupQuotient_of_isProPGroup
      (isProPGroup_gal_separableClosure_over_ramificationField (K := K) (L := L))
  have hchar_eq : ringExpChar 𝓀[S] = ringExpChar 𝓀[K] := by
    have : ValuativeExtension K S := ⟨fun x y ↦ by
      rw [IsScalarTower.algebraMap_apply K V S, IsScalarTower.algebraMap_apply K V S,
        ValuativeExtension.vle_iff_vle (A := V) (B := S),
        ValuativeExtension.vle_iff_vle (A := K) (B := V)]⟩
    have : ExpChar 𝓀[S] (ringExpChar 𝓀[K]) :=
      expChar_of_injective_ringHom (algebraMap 𝓀[K] 𝓀[S]).injective _
    exact ringExpChar.eq 𝓀[S] (ringExpChar 𝓀[K])
  have hp_SL : IsPGroup (ringExpChar 𝓀[K])
      ((ValuativeRel.ValueGroupWithZero L)ˣ ⧸ valueGroupSubgroup S L) :=
    hchar_eq ▸ isPGroup_valueGroupQuotient_of_isPurelyInseparable_residueExpChar (K := S) (L := L)
  let ι : (ValuativeRel.ValueGroupWithZero S)ˣ →* (ValuativeRel.ValueGroupWithZero L)ˣ :=
    Units.map (mapValueGroupWithZero S L).toMonoidHom
  have hι_inj : Function.Injective ι :=
    Units.map_injective (mapValueGroupWithZero_strictMono (A := S) (B := L)).injective
  let eS : (ValuativeRel.ValueGroupWithZero S)ˣ ≃* valueGroupSubgroup S L :=
    MulEquiv.ofBijective (MonoidHom.rangeRestrict ι)
      ⟨fun _ _ h ↦ hι_inj (congrArg Subtype.val h), fun ⟨_, a, ha⟩ ↦ ⟨a, Subtype.ext ha⟩⟩
  have hcomp_val (w : (ValuativeRel.ValueGroupWithZero V)ˣ) :
      mapValueGroupWithZero S L
          (mapValueGroupWithZero V S (w : ValuativeRel.ValueGroupWithZero V)) =
        mapValueGroupWithZero V L (w : ValuativeRel.ValueGroupWithZero V) := by
    obtain ⟨v, hv⟩ := ValuativeRel.valuation_surjective (K := V)
      (w : ValuativeRel.ValueGroupWithZero V)
    rw [← hv, mapValueGroupWithZero_valuation, mapValueGroupWithZero_valuation,
      mapValueGroupWithZero_valuation, ← IsScalarTower.algebraMap_apply V S L]
  have hι_img : (valueGroupSubgroup V L).subgroupOf (valueGroupSubgroup S L) =
      (valueGroupSubgroup V S).map eS.toMonoidHom := by
    ext ⟨γ, u, hu⟩
    simp only [Subgroup.mem_subgroupOf, Subgroup.mem_map, MonoidHom.mem_range, eS,
      MulEquiv.coe_toMonoidHom]
    constructor
    · rintro ⟨w, hw⟩
      refine ⟨Units.map (mapValueGroupWithZero V S).toMonoidHom w, ⟨w, rfl⟩, Subtype.ext ?_⟩
      apply Units.ext
      change mapValueGroupWithZero S L (mapValueGroupWithZero V S (w : _)) = (γ : _)
      rw [hcomp_val]
      exact congrArg Units.val hw
    · rintro ⟨_, ⟨w, rfl⟩, hv⟩
      refine ⟨w, ?_⟩
      apply Units.ext
      have h1 := congrArg
        (fun z : valueGroupSubgroup S L ↦ (z.1 : ValuativeRel.ValueGroupWithZero L)) hv
      change mapValueGroupWithZero S L (mapValueGroupWithZero V S (w : _)) = _ at h1
      rwa [hcomp_val] at h1
  have hp_sub : IsPGroup (ringExpChar 𝓀[K])
      (valueGroupSubgroup S L ⧸ (valueGroupSubgroup V L).subgroupOf (valueGroupSubgroup S L)) :=
    (hp_VS.of_equiv (QuotientGroup.congr (valueGroupSubgroup V S)
      ((valueGroupSubgroup V S).map eS.toMonoidHom) eS rfl)).of_equiv
      (QuotientGroup.quotientMulEquivOfEq hι_img.symm)
  exact ValuativeRel.isPGroup_quotient_of_tower hp_sub hp_SL

omit [ValuativeRel K] [ValuativeExtension K L] in
/-- **Kuhlmann, Theorem 7.16** (`𝓀[L] / 𝓀[V]` is purely inseparable): the residue field of `L` is
purely inseparable over the residue field of the ramification field `V`. -/
theorem isPurelyInseparable_residueField_ramificationField :
    letI := ValuativeRel.comap (algebraMap (ValuativeRel.ramificationField K (L := L)) L)
    haveI : ValuativeExtension (ValuativeRel.ramificationField K (L := L)) L :=
      ValuativeExtension.of_comap _ L
    IsPurelyInseparable 𝓀[ValuativeRel.ramificationField K (L := L)] 𝓀[L] := by
  let T := ValuativeRel.inertiaField K (L := L)
  let V := ValuativeRel.ramificationField K (L := L)
  let := ValuativeRel.comap (algebraMap T L)
  let := ValuativeRel.comap (algebraMap V L)
  have hTL : ValuativeExtension T L := ValuativeExtension.of_comap T L
  have hVL : ValuativeExtension V L := ValuativeExtension.of_comap V L
  have hTV_le : T ≤ V := ValuativeRel.inertiaField_le_ramificationField
  have hpiTL : IsPurelyInseparable 𝓀[T] 𝓀[L] :=
    isPurelyInseparable_residueField_inertiaField (K := K) (L := L)
  let ιTV : T →+* V :=
    { toFun := fun x ↦ ⟨x.1, hTV_le x.2⟩
      map_one' := rfl, map_mul' := fun _ _ ↦ rfl, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
  let ιO : 𝒪[T] →+* 𝒪[V] :=
    { toFun := fun x ↦ ⟨ιTV x.1, by
        change ValuativeRel.valuation V (ιTV x.1) ≤ 1
        rw [← map_one (ValuativeRel.valuation V), ← (ValuativeRel.valuation V).vle_iff_le,
          ValuativeRel.comap_vle_iff]
        have hx := x.2
        change ValuativeRel.valuation T x.1 ≤ 1 at hx
        rw [← map_one (ValuativeRel.valuation T), ← (ValuativeRel.valuation T).vle_iff_le,
          ValuativeRel.comap_vle_iff] at hx
        exact hx⟩
      map_one' := rfl, map_mul' := fun _ _ ↦ rfl, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
  have : IsLocalHom ιO := ⟨fun y hy ↦ by
    by_contra hnu
    have hlt : ValuativeRel.valuation T y.1 < 1 := by
      let e := integerEquivValuationSubring T
      have hu : IsUnit y ↔ IsUnit (e y) :=
        ⟨fun h ↦ h.map e.toRingHom, fun h ↦ by simpa [e] using h.map e.symm.toRingHom⟩
      have h1 : y.1 ∈ (ValuativeRel.valuation T).valuationSubring.nonunits := by
        rw [ValuationSubring.coe_mem_nonunits_iff, IsLocalRing.mem_maximalIdeal,
          mem_nonunits_iff]
        exact fun hu' ↦ hnu (hu.mpr hu')
      exact ValuativeRel.mem_nonunits_valuationSubring_iff_valuation_lt_one.mp h1
    have hltV : ValuativeRel.valuation V (ιO y).1 < 1 := by
      rw [← map_one (ValuativeRel.valuation V), ← (ValuativeRel.valuation V).vlt_iff_lt,
        ← ValuativeRel.not_vle, ValuativeRel.comap_vle_iff]
      intro hge
      have hge' : (1 : T) ≤ᵥ y.1 := by
        rw [ValuativeRel.comap_vle_iff]
        exact hge
      rw [(ValuativeRel.valuation T).vle_iff_le, map_one] at hge'
      exact hlt.not_ge hge'
    have hnuV : ιO y ∈ IsLocalRing.maximalIdeal 𝒪[V] := by
      let e := integerEquivValuationSubring V
      have hu : IsUnit (ιO y) ↔ IsUnit (e (ιO y)) :=
        ⟨fun h ↦ h.map e.toRingHom, fun h ↦ by simpa [e] using h.map e.symm.toRingHom⟩
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, hu, ← mem_nonunits_iff,
        ← IsLocalRing.mem_maximalIdeal, ← ValuationSubring.coe_mem_nonunits_iff]
      exact ValuativeRel.mem_nonunits_valuationSubring_iff_valuation_lt_one.mpr hltV
    exact hnuV hy⟩
  let fRes : 𝓀[T] →+* 𝓀[V] := IsLocalRing.ResidueField.map ιO
  have hfRes_comp : ∀ ζ : 𝓀[T], algebraMap 𝓀[V] 𝓀[L] (fRes ζ) = algebraMap 𝓀[T] 𝓀[L] ζ :=
    fun ζ ↦ by
      obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective ζ
      rw [IsLocalRing.ResidueField.map_residue, IsLocalRing.ResidueField.algebraMap_residue,
        IsLocalRing.ResidueField.algebraMap_residue]
      rfl
  let q := ringExpChar 𝓀[T]
  have : ExpChar 𝓀[V] q := expChar_of_injective_ringHom fRes.injective q
  rw [isPurelyInseparable_iff_pow_mem 𝓀[V] q]
  intro ζ
  obtain ⟨n, a, ha⟩ := IsPurelyInseparable.pow_mem 𝓀[T] q ζ
  exact ⟨n, fRes a, (hfRes_comp a).trans ha⟩

private theorem exists_finrank_eq_pow_of_isPurelyInseparable {F E : Type*} [Field F] [Field E]
    [Algebra F E] [FiniteDimensional F E] [IsPurelyInseparable F E] (p : ℕ) [ExpChar F p] :
    ∃ n : ℕ, Module.finrank F E = p ^ n := by
  suffices h : ∀ d : ℕ, ∀ M : IntermediateField F E,
      Module.finrank M E = d → ∃ n : ℕ, d = p ^ n by
    have hbot : Module.finrank (⊥ : IntermediateField F E) E = Module.finrank F E :=
      Algebra.finrank_eq_of_equiv_equiv (IntermediateField.botEquiv F E).toRingEquiv
        (RingEquiv.refl E) (by
          ext ⟨y, hy⟩
          obtain ⟨c, rfl⟩ := IntermediateField.mem_bot.mp hy
          change algebraMap F E ((IntermediateField.botEquiv F E) (algebraMap F _ c)) =
            algebraMap F E c
          rw [(IntermediateField.botEquiv F E).commutes c]
          rfl)
    exact h (Module.finrank F E) ⊥ hbot
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro M hd
    by_cases hd1 : d ≤ 1
    · have hpos : 0 < d := hd ▸ Module.finrank_pos
      exact ⟨0, by rw [pow_zero]; omega⟩
    · have hne_top : M ≠ ⊤ := by
        intro htop
        have h1 : Module.finrank M E = 1 := by
          subst htop
          have := Algebra.finrank_eq_of_equiv_equiv
            (IntermediateField.topEquiv (F := F) (E := E)).toRingEquiv (RingEquiv.refl E)
            (by ext; rfl)
          exact this.trans (Module.finrank_self E)
        omega
      obtain ⟨x, hx⟩ : ∃ x : E, x ∉ M := by
        by_contra hall
        push Not at hall
        exact hne_top (eq_top_iff.mpr fun x _ ↦ hall x)
      have : ExpChar M p := expChar_of_injective_ringHom (algebraMap F M).injective p
      have : IsPurelyInseparable M E := by
        rw [isPurelyInseparable_iff_pow_mem M p]
        intro y
        obtain ⟨m, a, ha⟩ := IsPurelyInseparable.pow_mem F p y
        exact ⟨m, algebraMap F M a, ha⟩
      let M' : IntermediateField M E := IntermediateField.adjoin M ({x} : Set E)
      obtain ⟨k, c, hmin⟩ := IsPurelyInseparable.minpoly_eq_X_pow_sub_C M p x
      have hdegM' : Module.finrank M M' = p ^ k := by
        rw [IntermediateField.adjoin.finrank
          (Algebra.IsAlgebraic.isAlgebraic (R := M) x).isIntegral, hmin,
          Polynomial.natDegree_X_pow_sub_C]
      have hM'_gt : 1 < Module.finrank M M' := by
        by_contra hle
        have h1 : Module.finrank M M' = 1 := le_antisymm (not_lt.mp hle) Module.finrank_pos
        have hbot : M' = ⊥ := IntermediateField.finrank_eq_one_iff.mp h1
        have hxbot : x ∈ (⊥ : IntermediateField M E) :=
          hbot ▸ IntermediateField.mem_adjoin_simple_self M x
        obtain ⟨y, hy⟩ := IntermediateField.mem_bot.mp hxbot
        exact hx (hy ▸ y.2)
      have hmul : Module.finrank M M' * Module.finrank M' E = d :=
        (Module.finrank_mul_finrank M M' E).trans hd
      have hlt : Module.finrank M' E < d := by nlinarith [Module.finrank_pos (R := M') (M := E)]
      have hfin_eq : Module.finrank (M'.restrictScalars F) E = Module.finrank M' E :=
        Algebra.finrank_eq_of_equiv_equiv (RingEquiv.refl _) (RingEquiv.refl E) rfl
      obtain ⟨m, hm⟩ := ih (Module.finrank M' E) hlt (M'.restrictScalars F) hfin_eq
      exact ⟨k + m, by rw [← hmul, hdegM', hm, pow_add]⟩

/-- **Kuhlmann, Theorem 7.16** (`[L : V]` is a power of `p`): for a finite normal valuative
extension `L/K`, `[L : V]` is a power of `p = ringExpChar 𝓀[K]`. -/
theorem exists_finrank_ramificationField_eq_pow [FiniteDimensional K L] :
    ∃ n : ℕ, Module.finrank (ValuativeRel.ramificationField K (L := L)) L =
      (ringExpChar 𝓀[K]) ^ n := by
  let V := ValuativeRel.ramificationField K (L := L)
  let S := separableClosure V L
  have hp_VS : IsPGroup (ringExpChar 𝓀[K]) (S ≃ₐ[V] S) := by
    have : DiscreteTopology (S ≃ₐ[V] S) := Finite.instDiscreteTopology
    exact ValuativeRel.isProPGroup_iff_isPGroup.mp
      (isProPGroup_gal_separableClosure_over_ramificationField (K := K) (L := L))
  have hVS_pow : ∃ a : ℕ, Module.finrank V S = (ringExpChar 𝓀[K]) ^ a := by
    rw [← IsGalois.card_aut_eq_finrank V S]
    have hExp : ExpChar 𝓀[K] (ringExpChar 𝓀[K]) := inferInstance
    generalize hpdef : ringExpChar 𝓀[K] = p at hExp hp_VS
    cases hExp with
    | zero =>
      have : Subsingleton (S ≃ₐ[V] S) := isPGroup_one_iff_subsingleton.mp hp_VS
      exact ⟨0, by rw [pow_zero, Nat.card_unique]⟩
    | prime hp_prime =>
      have : Fact p.Prime := ⟨hp_prime⟩
      exact IsPGroup.iff_card.mp hp_VS
  have hSL_pow : ∃ b : ℕ, Module.finrank S L = (ringExpChar 𝓀[K]) ^ b := by
    have hExpK : ExpChar K (ringExpChar K) := inferInstance
    generalize hqdef : ringExpChar K = q at hExpK
    cases hExpK with
    | zero =>
      have : ExpChar S 1 := expChar_of_injective_ringHom (algebraMap K S).injective 1
      obtain ⟨b, hb⟩ := exists_finrank_eq_pow_of_isPurelyInseparable (F := S) (E := L) 1
      exact ⟨0, by simpa using hb⟩
    | prime hq_prime =>
      have : ExpChar K q := .prime hq_prime
      have : ExpChar S q := expChar_of_injective_ringHom (algebraMap K S).injective q
      have hchar_res : CharP 𝓀[K] q := by
        refine (CharP.charP_iff_prime_eq_zero hq_prime).mpr ?_
        have hq0 : (q : 𝒪[K]) = 0 := Subtype.ext (by simp)
        rw [← map_natCast (IsLocalRing.residue 𝒪[K]), hq0, map_zero]
      have : ExpChar 𝓀[K] q := .prime hq_prime
      rw [ringExpChar.eq 𝓀[K] q]
      exact exists_finrank_eq_pow_of_isPurelyInseparable (F := S) (E := L) q
  obtain ⟨a, ha⟩ := hVS_pow
  obtain ⟨b, hb⟩ := hSL_pow
  refine ⟨a + b, ?_⟩
  rw [← Module.finrank_mul_finrank V S L, ha, hb, pow_add]

end Theorem716

end ValuativeExtension
