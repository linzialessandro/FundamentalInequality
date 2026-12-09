/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import FundamentalInequality.Ramification.RamificationSylow
public import Mathlib.GroupTheory.FiniteAbelian.Duality
public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-!
# Abstract tame Galois extension core (for Kuhlmann, Theorem 7.19)

This file develops the abstract-field machinery underlying **Kuhlmann, Theorem 7.19**, free of
`IntermediateField.extendScalars` wrappers so that elaborator and kernel checks stay fast:

* `ValuativeExtension.tame_finite_galois_core` : for a finite Galois extension `E/F` with
  `G^i(E/F) = ⊤` and `Nat.Coprime [E:F] (ringExpChar 𝓀[F])`, proves `[E:F] = ramificationIdx F E`,
  `inertiaDeg F E = 1`, `vE / vF` is a `p'`-group, `inertiaPairingHom F E` is bijective, and
  `Nonempty ((E ≃ₐ[F] E) ≃* valueGroupQuotient F E)`.
* `ValuativeExtension.tame_abelian_galois_properties` : for an arbitrary-degree abelian pro-`p'`
  Galois extension `E/F` with `G^i(E/F) = ⊤`, proves `𝓀[F] → 𝓀[E]` is surjective, `vE / vF` is a
  `p'`-group, and `inertiaPairingHom F E` is surjective onto `Hom(vE/vF, 𝓀[E]ˣ)`.
* `ValuativeExtension.tame_abelian_mem_fixingSubgroup_iff` : for any intermediate field `K'` of
  `E/F`, `σ ∈ K'.fixingSubgroup` iff `inertiaPairingHom F E σ` vanishes on `vK' / vF`.
* `ValuativeExtension.tame_abelian_intermediate_finrank_eq_ramificationIdx` : for any intermediate
  fields `F ≤ K₀ ≤ K₁ ≤ E` with `K₁ / K₀` finite, `[K₁ : K₀] = ramificationIdx K₀ K₁` and
  `inertiaDeg K₀ K₁ = 1`.
-/

@[expose] public section

open scoped ValuativeRel

namespace ValuativeExtension

section Helpers

/-- Unfold `ValuativeRel.inertiaGroup F (L := E) = ⊤` to membership in the `ValuationSubring`
inertia group. -/
lemma mem_inertiaGroup_of_eq_top {F E : Type*} [Field F] [Field E] [Algebra F E]
    [ValuativeRel E] (hGi : ValuativeRel.inertiaGroup F (L := E) = ⊤) (σ : E ≃ₐ[F] E) :
    σ ∈ (ValuativeRel.valuation E).valuationSubring.inertiaGroup F := by
  change σ ∈ ValuativeRel.inertiaGroup F (L := E)
  rw [hGi]
  trivial

/-- Canonical inclusion `(vE / vF)_{p'} →* vE / vF` is injective. -/
lemma pPrimeQuotientIncl_injective (p : ℕ) {G : Type*} [CommGroup G] (H : Subgroup G) :
    Function.Injective (pPrimeQuotientIncl p H) := by
  rw [injective_iff_map_eq_one]
  intro q hq
  obtain ⟨⟨g, hg⟩, rfl⟩ := QuotientGroup.mk_surjective q
  change QuotientGroup.mk g = (1 : G ⧸ H) at hq
  rw [QuotientGroup.eq_one_iff] at hq ⊢
  exact hq

/-- Bijectivity from injectivity and equal `Nat.card` on finite types. -/
private lemma bijective_of_injective_of_card_eq {α β : Type*} [Finite α] [Finite β]
    {f : α → β} (hinj : Function.Injective f) (hcard : Nat.card α = Nat.card β) :
    Function.Bijective f := by
  let : Fintype α := Fintype.ofFinite α
  let : Fintype β := Fintype.ofFinite β
  rw [Fintype.bijective_iff_injective_and_card]
  exact ⟨hinj, by simpa only [← Nat.card_eq_fintype_card] using hcard⟩

/-- In an abelian Galois extension `E/F`, every intermediate field `M` is Galois over `F`. -/
lemma isGalois_intermediateField_of_comm {F E : Type*} [Field F] [Field E] [Algebra F E]
    [IsGalois F E] (hcomm : IsMulCommutative (E ≃ₐ[F] E))
    (M : IntermediateField F E) : IsGalois F M := by
  have : M.fixingSubgroup.Normal :=
    ⟨fun n hn g ↦ by rw [hcomm.is_comm.comm g n, mul_inv_cancel_right]; exact hn⟩
  exact (InfiniteGalois.normal_iff_isGalois M).mp inferInstance

/-- If `G^i(E/F) = ⊤` for a Galois extension `E/F`, then `G^i(M/F) = ⊤` for every normal
intermediate field `M` of `E/F`. -/
lemma inertiaGroup_eq_top_of_normal_subextension {F E : Type*} [Field F] [Field E] [Algebra F E]
    [IsGalois F E] [ValuativeRel E]
    (hGi : ValuativeRel.inertiaGroup F (L := E) = ⊤)
    (M : IntermediateField F E) [Normal F M] :
    letI := ValuativeRel.comap (algebraMap M E)
    ValuativeRel.inertiaGroup F (L := M) = ⊤ := by
  let := ValuativeRel.comap (algebraMap M E)
  rw [eq_top_iff]
  intro σ _
  change σ ∈ (ValuativeRel.valuation M).valuationSubring.inertiaGroup F
  rw [ValuationSubring.mem_inertiaGroup_iff]
  intro x hx
  let σE : E ≃ₐ[F] E := σ.liftNormal E
  have hσE : σE ∈ (ValuativeRel.valuation E).valuationSubring.inertiaGroup F :=
    mem_inertiaGroup_of_eq_top hGi σE
  have hxE : (x : E) ∈ (ValuativeRel.valuation E).valuationSubring := by
    rw [ValuativeRel.valuationSubring_comap] at hx
    exact hx
  have hnuE : σE x - x ∈ (ValuativeRel.valuation E).valuationSubring.nonunits :=
    (ValuationSubring.mem_inertiaGroup_iff.mp hσE) x hxE
  have hcomm : (σ x : E) = σE x := (AlgEquiv.liftNormal_commutes σ E x).symm
  rw [ValuativeRel.mem_nonunits_valuationSubring_iff_valuation_lt_one] at hnuE ⊢
  rw [← map_one (ValuativeRel.valuation M), ← (ValuativeRel.valuation M).vlt_iff_lt,
    ← ValuativeRel.not_vle, ValuativeRel.comap_vle_iff]
  intro hge
  have hge' : (1 : E) ≤ᵥ (σ x : E) - (x : E) := hge
  rw [hcomm, (ValuativeRel.valuation E).vle_iff_le, map_one] at hge'
  exact hnuE.not_ge hge'

/-- For an abelian pro-`p'` Galois extension `E/F`, every finite intermediate field `M` has degree
coprime to `p`. -/
lemma coprime_finrank_of_isProPPrimeGroup {F E : Type*} [Field F] [Field E] [Algebra F E]
    [IsGalois F E] (hcomm : IsMulCommutative (E ≃ₐ[F] E))
    {p : ℕ} (hp' : ValuativeRel.IsProPPrimeGroup p (E ≃ₐ[F] E))
    (M : IntermediateField F E) [FiniteDimensional F M] :
    Nat.Coprime (Module.finrank F M) p := by
  have : IsGalois F M := isGalois_intermediateField_of_comm hcomm M
  have hpro_M : ValuativeRel.IsProPPrimeGroup p (M ≃ₐ[F] M) :=
    hp'.of_continuous_surjective (AlgEquiv.restrictNormalHom M)
      (InfiniteGalois.restrictNormalHom_continuous M)
      (AlgEquiv.restrictNormalHom_surjective E)
  have : DiscreteTopology (M ≃ₐ[F] M) := Finite.instDiscreteTopology
  rw [← IsGalois.card_aut_eq_finrank F M]
  exact ValuativeRel.isProPPrimeGroup_iff_coprime_card.mp hpro_M

end Helpers

section FiniteTameCore

variable {F E : Type*} [Field F] [Field E] [Algebra F E] [FiniteDimensional F E] [IsGalois F E]
  [ValuativeRel F] [ValuativeRel E] [ValuativeExtension F E]

/-- If `E/F` is a finite Galois extension of degree coprime to `p = ringExpChar 𝓀[F]` with
`G^i(E/F) = ⊤`, then `G^r(E/F) = ⊥` and `inertiaPairingHom F E` restricted to `(vE/vF)_{p'}` is
injective. -/
private theorem inertiaPairingHom_pPrime_injective
    (hGi : ValuativeRel.inertiaGroup F (L := E) = ⊤)
    (hcop : Nat.Coprime (Module.finrank F E) (ringExpChar 𝓀[F])) :
    let p := ringExpChar 𝓀[F]
    let H := valueGroupSubgroup F E
    let Qp := ValuativeRel.pPrimeDivisibleClosure p H ⧸
      H.subgroupOf (ValuativeRel.pPrimeDivisibleClosure p H)
    let φ : (E ≃ₐ[F] E) →* (Qp →* 𝓀[E]ˣ) :=
      { toFun := fun σ ↦
          (inertiaPairingHom F E ⟨σ, mem_inertiaGroup_of_eq_top hGi σ⟩).comp
            (pPrimeQuotientIncl p H)
        map_one' := by
          ext q; simp only [MonoidHom.comp_apply, MonoidHom.one_apply]
          have h1 : (⟨1, mem_inertiaGroup_of_eq_top hGi 1⟩ :
              (ValuativeRel.valuation E).valuationSubring.inertiaGroup F) = 1 := rfl
          rw [h1, map_one, MonoidHom.one_apply]
        map_mul' := fun σ τ ↦ by
          ext q; simp only [MonoidHom.comp_apply, MonoidHom.mul_apply]
          have hmul : (⟨σ * τ, mem_inertiaGroup_of_eq_top hGi (σ * τ)⟩ :
              (ValuativeRel.valuation E).valuationSubring.inertiaGroup F) =
              ⟨σ, mem_inertiaGroup_of_eq_top hGi σ⟩ * ⟨τ, mem_inertiaGroup_of_eq_top hGi τ⟩ := rfl
          rw [hmul, map_mul, MonoidHom.mul_apply] }
    Function.Injective φ := by
  intro p H Qp φ
  have hGr_p : IsPGroup p (ValuativeRel.ramificationGroup F (L := E)) :=
    isPGroup_ramificationGroup (K := F) (L := E)
  have hGal_p' : ValuativeRel.IsPPrimeGroup p (E ≃ₐ[F] E) := by
    rw [ValuativeRel.isPPrimeGroup_iff_coprime_card, IsGalois.card_aut_eq_finrank F E]
    exact hcop
  have hGr_sub : Subsingleton (ValuativeRel.ramificationGroup F (L := E)) :=
    ValuativeRel.subsingleton_of_isPGroup_of_isPPrimeGroup hGr_p (hGal_p'.to_subgroup _)
  have hExpE : ExpChar 𝓀[E] p :=
    expChar_of_injective_ringHom (algebraMap 𝓀[F] 𝓀[E]).injective p
  rw [injective_iff_map_eq_one]
  intro σ hσ
  have hker : (⟨σ, mem_inertiaGroup_of_eq_top hGi σ⟩ :
      (ValuativeRel.valuation E).valuationSubring.inertiaGroup F) ∈
      (inertiaPairingHom F E).ker := by
    rw [MonoidHom.mem_ker]
    refine MonoidHom.ext fun q ↦ ?_
    obtain ⟨γ, rfl⟩ := QuotientGroup.mk_surjective q
    have hfin : IsOfFinOrder (QuotientGroup.mk γ : valueGroupQuotient F E) :=
      isOfFinOrder_valueGroupQuotient F E _
    let N := orderOf (QuotientGroup.mk γ : valueGroupQuotient F E)
    have hN_pos : 0 < N := hfin.orderOf_pos
    have hN_pow : γ ^ N ∈ H := by
      rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow]
      exact pow_orderOf_eq_one _
    have hsplit : ∃ (k m : ℕ), N = p ^ k * m ∧ 0 < m ∧ Nat.Coprime m p := by
      have hExp : ExpChar 𝓀[F] p := inferInstance
      generalize hpdef : p = p' at hExp
      cases hExp with
      | zero => exact ⟨0, N, by simp, hN_pos, Nat.coprime_one_right N⟩
      | prime hp_prime =>
        refine ⟨N.factorization p', N / p' ^ (N.factorization p'), ?_, ?_, ?_⟩
        · exact (Nat.mul_div_cancel' (Nat.ordProj_dvd N p')).symm
        · exact Nat.div_pos (Nat.le_of_dvd hN_pos (Nat.ordProj_dvd N p'))
            (pow_pos hp_prime.pos _)
        · exact (hp_prime.coprime_iff_not_dvd.mpr (Nat.not_dvd_ordCompl hp_prime hN_pos.ne')).symm
    obtain ⟨k, m, hN_eq, hm_pos, hm_cop⟩ := hsplit
    have hγpk : γ ^ p ^ k ∈ ValuativeRel.pPrimeDivisibleClosure p H :=
      ⟨m, hm_pos, hm_cop, by rw [← pow_mul, ← hN_eq]; exact hN_pow⟩
    apply eq_one_of_pow_expChar_pow_eq_one p (n := k)
    rw [← map_pow, ← QuotientGroup.mk_pow]
    exact congrArg (fun f ↦ f (QuotientGroup.mk ⟨γ ^ p ^ k, hγpk⟩)) hσ
  rw [ker_inertiaPairingHom F E, Subgroup.mem_subgroupOf] at hker
  have hmem : σ ∈ ValuativeRel.ramificationGroup F (L := E) := hker
  exact congrArg Subtype.val (Subsingleton.elim (⟨σ, hmem⟩ :
    ValuativeRel.ramificationGroup F (L := E)) 1)

/-- Core cardinality argument of **Kuhlmann, Theorem 7.19** in the finite Galois case. -/
theorem tame_finite_galois_core
    (hGi : ValuativeRel.inertiaGroup F (L := E) = ⊤)
    (hcop : Nat.Coprime (Module.finrank F E) (ringExpChar 𝓀[F])) :
    Module.finrank F E = ramificationIdx F E ∧
    inertiaDeg F E = 1 ∧
    ValuativeRel.IsPPrimeGroup (ringExpChar 𝓀[F]) (valueGroupQuotient F E) ∧
    Function.Bijective (fun σ : E ≃ₐ[F] E ↦
      inertiaPairingHom F E ⟨σ, mem_inertiaGroup_of_eq_top hGi σ⟩) ∧
    Nonempty ((E ≃ₐ[F] E) ≃* valueGroupQuotient F E) := by
  let p := ringExpChar 𝓀[F]
  let H := valueGroupSubgroup F E
  let Qp := ValuativeRel.pPrimeDivisibleClosure p H ⧸
    H.subgroupOf (ValuativeRel.pPrimeDivisibleClosure p H)
  let φ : (E ≃ₐ[F] E) →* (Qp →* 𝓀[E]ˣ) :=
    { toFun := fun σ ↦
        (inertiaPairingHom F E ⟨σ, mem_inertiaGroup_of_eq_top hGi σ⟩).comp
          (pPrimeQuotientIncl p H)
      map_one' := by
        ext q; simp only [MonoidHom.comp_apply, MonoidHom.one_apply]
        have h1 : (⟨1, mem_inertiaGroup_of_eq_top hGi 1⟩ :
            (ValuativeRel.valuation E).valuationSubring.inertiaGroup F) = 1 := rfl
        rw [h1, map_one, MonoidHom.one_apply]
      map_mul' := fun σ τ ↦ by
        ext q; simp only [MonoidHom.comp_apply, MonoidHom.mul_apply]
        have hmul : (⟨σ * τ, mem_inertiaGroup_of_eq_top hGi (σ * τ)⟩ :
            (ValuativeRel.valuation E).valuationSubring.inertiaGroup F) =
            ⟨σ, mem_inertiaGroup_of_eq_top hGi σ⟩ * ⟨τ, mem_inertiaGroup_of_eq_top hGi τ⟩ := rfl
        rw [hmul, map_mul, MonoidHom.mul_apply] }
  have hφ_inj : Function.Injective φ := inertiaPairingHom_pPrime_injective hGi hcop
  have hincl_inj : Function.Injective (pPrimeQuotientIncl p H) := pPrimeQuotientIncl_injective p H
  have hfund : ramificationIdx F E * inertiaDeg F E ≤ Module.finrank F E :=
    ramificationIdx_mul_inertiaDeg_le_finrank (K := F) (L := E)
  have hf_pos : 0 < inertiaDeg F E := inertiaDeg_pos (K := F) (L := E)
  have he_le : ramificationIdx F E ≤ Module.finrank F E := by nlinarith
  have he_pos : 0 < ramificationIdx F E := one_le_ramificationIdx (K := F) (L := E)
  have hQ_fin : Finite (valueGroupQuotient F E) :=
    Nat.finite_of_card_ne_zero (by change ramificationIdx F E ≠ 0; exact he_pos.ne')
  have hQp_fin : Finite Qp := Finite.of_injective (pPrimeQuotientIncl p H) hincl_inj
  have hQp_p' : ValuativeRel.IsPPrimeGroup p Qp :=
    ValuativeRel.isPPrimeGroup_pPrimeDivisibleClosure_quotient p H
  have hQp_cop : Nat.Coprime (Nat.card Qp) p :=
    ValuativeRel.isPPrimeGroup_iff_coprime_card.mp hQp_p'
  have hexp_pos : 0 < Monoid.exponent Qp :=
    Nat.pos_of_ne_zero Monoid.exponent_ne_zero_of_finite
  have hexp_dvd : Monoid.exponent Qp ∣ Nat.card Qp := by
    let : Fintype Qp := Fintype.ofFinite Qp
    rw [Nat.card_eq_fintype_card]
    exact Monoid.exponent_dvd_of_forall_pow_eq_one fun g ↦ pow_card_eq_one
  have hexp_cop : Nat.Coprime (Monoid.exponent Qp) p := hQp_cop.coprime_dvd_left hexp_dvd
  have hExpE : ExpChar 𝓀[E] p :=
    expChar_of_injective_ringHom (algebraMap 𝓀[F] 𝓀[E]).injective p
  have hNeZero : NeZero ((Monoid.exponent Qp : ℕ) : 𝓀[E]) := by
    constructor
    intro h0
    rcases expChar_is_prime_or_one 𝓀[F] p with hp_prime | hp_one
    · have : CharP 𝓀[E] p := (expChar_prime_iff 𝓀[E] hp_prime).mp hExpE
      have hdvd : p ∣ Monoid.exponent Qp := (CharP.cast_eq_zero_iff 𝓀[E] p _).mp h0
      exact hp_prime.not_dvd_one (hexp_cop.gcd_eq_one ▸ Nat.dvd_gcd hdvd dvd_rfl)
    · have hE1 : ExpChar 𝓀[E] 1 := hp_one ▸ hExpE
      cases hE1 with
      | zero => exact hexp_pos.ne' (Nat.cast_eq_zero.mp h0)
      | prime hp1 => exact hp1.ne_one rfl
  let algCl := AlgebraicClosure 𝓀[E]
  let post : (Qp →* 𝓀[E]ˣ) →* (Qp →* algClˣ) :=
    { toFun := fun χ ↦ (Units.map (algebraMap 𝓀[E] algCl).toMonoidHom).comp χ
      map_one' := by ext q; simp
      map_mul' := fun χ₁ χ₂ ↦ by ext q; simp }
  have hpost_inj : Function.Injective post := by
    intro χ₁ χ₂ h
    refine MonoidHom.ext fun q ↦ Units.ext ?_
    have h1 := congrArg (fun f : Qp →* algClˣ ↦ (f q : algCl)) h
    exact (algebraMap 𝓀[E] algCl).injective h1
  have hcard_dual : Nat.card (Qp →* algClˣ) = Nat.card Qp :=
    CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity Qp algCl
  have hdual_fin : Finite (Qp →* algClˣ) :=
    Nat.finite_of_card_ne_zero (by rw [hcard_dual]; exact Nat.card_pos.ne')
  have hhomE_fin : Finite (Qp →* 𝓀[E]ˣ) := Finite.of_injective post hpost_inj
  have h1 : Module.finrank F E ≤ Nat.card (Qp →* 𝓀[E]ˣ) := by
    rw [← IsGalois.card_aut_eq_finrank F E]
    exact Nat.card_le_card_of_injective φ hφ_inj
  have h2 : Nat.card (Qp →* 𝓀[E]ˣ) ≤ Nat.card (Qp →* algClˣ) :=
    Nat.card_le_card_of_injective post hpost_inj
  have h3 : Nat.card Qp ≤ ramificationIdx F E :=
    Nat.card_le_card_of_injective (pPrimeQuotientIncl p H) hincl_inj
  have hfin_eq_e : Module.finrank F E = ramificationIdx F E := by omega
  have hf_eq_1 : inertiaDeg F E = 1 := by nlinarith
  have hcard_Qp_eq : Nat.card Qp = Nat.card (valueGroupQuotient F E) := by
    change Nat.card Qp = ramificationIdx F E
    omega
  have hincl_bij : Function.Bijective (pPrimeQuotientIncl p H) :=
    bijective_of_injective_of_card_eq hincl_inj hcard_Qp_eq
  let eIncl : Qp ≃* valueGroupQuotient F E := MulEquiv.ofBijective _ hincl_bij
  have hQ_p' : ValuativeRel.IsPPrimeGroup p (valueGroupQuotient F E) := hQp_p'.of_equiv eIncl
  have hcard_φ : Nat.card (E ≃ₐ[F] E) = Nat.card (Qp →* 𝓀[E]ˣ) := by
    rw [IsGalois.card_aut_eq_finrank F E]
    omega
  have hφ_bij : Function.Bijective φ := bijective_of_injective_of_card_eq hφ_inj hcard_φ
  have hcard_post : Nat.card (Qp →* 𝓀[E]ˣ) = Nat.card (Qp →* algClˣ) := by omega
  have hpost_bij : Function.Bijective post := bijective_of_injective_of_card_eq hpost_inj hcard_post
  have hpair_bij : Function.Bijective (fun σ : E ≃ₐ[F] E ↦
      inertiaPairingHom F E ⟨σ, mem_inertiaGroup_of_eq_top hGi σ⟩) := by
    let eComp : (valueGroupQuotient F E →* 𝓀[E]ˣ) ≃* (Qp →* 𝓀[E]ˣ) :=
      { toFun := fun χ ↦ χ.comp eIncl.toMonoidHom
        invFun := fun χ ↦ χ.comp eIncl.symm.toMonoidHom
        left_inv := fun χ ↦ MonoidHom.ext fun q ↦ by simp
        right_inv := fun χ ↦ MonoidHom.ext fun q ↦ by simp
        map_mul' := fun _ _ ↦ MonoidHom.ext fun _ ↦ rfl }
    have hcomp_eq : (fun σ : E ≃ₐ[F] E ↦
        inertiaPairingHom F E ⟨σ, mem_inertiaGroup_of_eq_top hGi σ⟩) = eComp.symm ∘ φ := by
      ext σ q
      simp [eComp, φ, eIncl]
    rw [hcomp_eq]
    exact eComp.symm.bijective.comp hφ_bij
  obtain ⟨eDual⟩ := CommGroup.monoidHom_mulEquiv_of_hasEnoughRootsOfUnity Qp algCl
  let eGal : (E ≃ₐ[F] E) ≃* valueGroupQuotient F E :=
    ((MulEquiv.ofBijective φ hφ_bij).trans (MulEquiv.ofBijective post hpost_bij)).trans
      (eDual.trans eIncl)
  exact ⟨hfin_eq_e, hf_eq_1, hQ_p', hpair_bij, ⟨eGal⟩⟩

end FiniteTameCore

section AbelianTameCore

variable {F E : Type*} [Field F] [Field E] [Algebra F E] [IsGalois F E]
  [ValuativeRel F] [ValuativeRel E] [ValuativeExtension F E]

/-- Pull back a character `χ : vE / vF →* 𝓀[E]ˣ` to a subextension `M` of `E/F` when
`𝓀[F] → 𝓀[E]` is surjective. -/
private noncomputable def pullbackChar
    {F E : Type*} [Field F] [Field E] [Algebra F E]
    [ValuativeRel F] [ValuativeRel E] [ValuativeExtension F E]
    (hres_surj : Function.Surjective (algebraMap 𝓀[F] 𝓀[E]))
    (χ : valueGroupQuotient F E →* 𝓀[E]ˣ)
    (M : IntermediateField F E) :
    letI := ValuativeRel.comap (algebraMap M E)
    haveI : ValuativeExtension F M := valuativeExtension_of_intermediateField M
    valueGroupQuotient F M →* 𝓀[M]ˣ :=
  letI := ValuativeRel.comap (algebraMap M E)
  haveI : ValuativeExtension F M := valuativeExtension_of_intermediateField M
  haveI : ValuativeExtension M E := ValuativeExtension.of_comap M E
  let eResME : 𝓀[M] ≃+* 𝓀[E] := RingEquiv.ofBijective (algebraMap 𝓀[M] 𝓀[E])
    ⟨(algebraMap 𝓀[M] 𝓀[E]).injective, fun y ↦ by
      obtain ⟨c, rfl⟩ := hres_surj y
      exact ⟨algebraMap 𝓀[F] 𝓀[M] c, (IsScalarTower.algebraMap_apply 𝓀[F] 𝓀[M] 𝓀[E] c).symm⟩⟩
  let qMap : valueGroupQuotient F M →* valueGroupQuotient F E :=
    QuotientGroup.map (valueGroupSubgroup F M) (valueGroupSubgroup F E)
      (Units.map (mapValueGroupWithZero M E).toMonoidHom) (by
        rintro _ ⟨u, rfl⟩
        refine ⟨u, Units.ext ?_⟩
        exact (congrArg (fun f : _ →*₀ _ ↦ f u.1)
          (mapValueGroupWithZero_comp (K := F) (F := M) (L := E))).symm)
  (Units.map eResME.symm.toRingHom.toMonoidHom).comp (χ.comp qMap)

/-- Evaluating `pullbackChar` at `v_M(a)` and mapping to `𝓀[E]` recovers `χ(v_E(a))`. -/
private lemma algebraMap_pullbackChar_apply
    {F E : Type*} [Field F] [Field E] [Algebra F E]
    [ValuativeRel F] [ValuativeRel E] [ValuativeExtension F E]
    (hres_surj : Function.Surjective (algebraMap 𝓀[F] 𝓀[E]))
    (χ : valueGroupQuotient F E →* 𝓀[E]ˣ)
    (M : IntermediateField F E) (a : Mˣ) (haE : (a.1 : E) ≠ 0) :
    letI := ValuativeRel.comap (algebraMap M E)
    haveI : ValuativeExtension F M := valuativeExtension_of_intermediateField M
    haveI : ValuativeExtension M E := ValuativeExtension.of_comap M E
    algebraMap 𝓀[M] 𝓀[E] ((pullbackChar hres_surj χ M
      (QuotientGroup.mk (Units.mk0 (ValuativeRel.valuation M a.1)
        ((Valuation.ne_zero_iff _).mpr a.ne_zero))) : 𝓀[M])) =
      (χ (QuotientGroup.mk (Units.mk0 (ValuativeRel.valuation E (a.1 : E))
        ((Valuation.ne_zero_iff _).mpr haE))) : 𝓀[E]) := by
  let := ValuativeRel.comap (algebraMap M E)
  have : ValuativeExtension F M := valuativeExtension_of_intermediateField M
  have : ValuativeExtension M E := ValuativeExtension.of_comap M E
  let eResME : 𝓀[M] ≃+* 𝓀[E] := RingEquiv.ofBijective (algebraMap 𝓀[M] 𝓀[E])
    ⟨(algebraMap 𝓀[M] 𝓀[E]).injective, fun y ↦ by
      obtain ⟨c, rfl⟩ := hres_surj y
      exact ⟨algebraMap 𝓀[F] 𝓀[M] c, (IsScalarTower.algebraMap_apply 𝓀[F] 𝓀[M] 𝓀[E] c).symm⟩⟩
  dsimp only [pullbackChar]
  rw [MonoidHom.comp_apply, Units.coe_map]
  change eResME (eResME.symm _) = _
  rw [eResME.apply_symm_apply, MonoidHom.comp_apply]
  congr 2
  apply QuotientGroup.eq.mpr
  have heq : Units.map (mapValueGroupWithZero M E).toMonoidHom
      (Units.mk0 (ValuativeRel.valuation M a.1) ((Valuation.ne_zero_iff _).mpr a.ne_zero)) =
      Units.mk0 (ValuativeRel.valuation E (a.1 : E)) ((Valuation.ne_zero_iff _).mpr haE) := by
    apply Units.ext
    change mapValueGroupWithZero M E (ValuativeRel.valuation M a.1) = _
    rw [mapValueGroupWithZero_valuation]
    rfl
  rw [heq, inv_mul_cancel]
  exact one_mem _

/-- Two inertia pairings on intermediate fields `M₁, M₂` agree after mapping into `𝓀[E]` whenever
the automorphisms agree on the element `a`. -/
private lemma algebraMap_inertiaPairingHom_congr
    {F E : Type*} [Field F] [Field E] [Algebra F E] [Algebra.IsAlgebraic F E]
    [ValuativeRel F] [ValuativeRel E] [ValuativeExtension F E]
    (M₁ M₂ : IntermediateField F E)
    (σ₁ : M₁ ≃ₐ[F] M₁) (σ₂ : M₂ ≃ₐ[F] M₂)
    (h₁ : letI := ValuativeRel.comap (algebraMap M₁ E)
      σ₁ ∈ (ValuativeRel.valuation M₁).valuationSubring.inertiaGroup F)
    (h₂ : letI := ValuativeRel.comap (algebraMap M₂ E)
      σ₂ ∈ (ValuativeRel.valuation M₂).valuationSubring.inertiaGroup F)
    (a₁ : M₁ˣ) (a₂ : M₂ˣ) (ha : (a₁.1 : E) = (a₂.1 : E))
    (hσa : (σ₁ a₁.1 : E) = (σ₂ a₂.1 : E)) :
    letI := ValuativeRel.comap (algebraMap M₁ E)
    letI := ValuativeRel.comap (algebraMap M₂ E)
    haveI : ValuativeExtension F M₁ := valuativeExtension_of_intermediateField M₁
    haveI : ValuativeExtension F M₂ := valuativeExtension_of_intermediateField M₂
    haveI : ValuativeExtension M₁ E := ValuativeExtension.of_comap M₁ E
    haveI : ValuativeExtension M₂ E := ValuativeExtension.of_comap M₂ E
    algebraMap 𝓀[M₁] 𝓀[E] ((inertiaPairingHom F M₁ ⟨σ₁, h₁⟩
      (QuotientGroup.mk (Units.mk0 (ValuativeRel.valuation M₁ a₁.1)
        ((Valuation.ne_zero_iff _).mpr a₁.ne_zero))) : 𝓀[M₁])) =
    algebraMap 𝓀[M₂] 𝓀[E] ((inertiaPairingHom F M₂ ⟨σ₂, h₂⟩
      (QuotientGroup.mk (Units.mk0 (ValuativeRel.valuation M₂ a₂.1)
        ((Valuation.ne_zero_iff _).mpr a₂.ne_zero))) : 𝓀[M₂])) := by
  let := ValuativeRel.comap (algebraMap M₁ E)
  let := ValuativeRel.comap (algebraMap M₂ E)
  have : ValuativeExtension F M₁ := valuativeExtension_of_intermediateField M₁
  have : ValuativeExtension F M₂ := valuativeExtension_of_intermediateField M₂
  have : ValuativeExtension M₁ E := ValuativeExtension.of_comap M₁ E
  have : ValuativeExtension M₂ E := ValuativeExtension.of_comap M₂ E
  rw [inertiaPairingHom_apply_valuation, inertiaPairingHom_apply_valuation]
  change IsLocalRing.residue (ValuativeRel.valuation E).integer
      ⟨((σ₁ a₁.1 / a₁.1 : M₁) : E), _⟩ =
    IsLocalRing.residue (ValuativeRel.valuation E).integer
      ⟨((σ₂ a₂.1 / a₂.1 : M₂) : E), _⟩
  congr 1
  exact Subtype.ext
    (by change (σ₁ a₁.1 : E) / (a₁.1 : E) = (σ₂ a₂.1 : E) / (a₂.1 : E); rw [hσa, ha])

/-- Glue a compatible family of automorphisms on all finite intermediate fields of an algebraic
extension `E/F` into a global automorphism `σ : E ≃ₐ[F] E`. -/
private noncomputable def glueAlgEquiv
    {F E : Type*} [Field F] [Field E] [Algebra F E] [Algebra.IsAlgebraic F E]
    (σM : ∀ (M : IntermediateField F E), FiniteDimensional F M → (M ≃ₐ[F] M))
    (hcompat : ∀ (M₁ M₂ : IntermediateField F E) (h1 : FiniteDimensional F M₁)
      (h2 : FiniteDimensional F M₂) (hle : M₁ ≤ M₂) (x : M₁),
      (σM M₂ h2 ⟨x.1, hle x.2⟩).1 = (σM M₁ h1 x).1) :
    { σ : E ≃ₐ[F] E // ∀ (M : IntermediateField F E) (hM : FiniteDimensional F M) (x : M),
      σ x.1 = (σM M hM x).1 } := by
  classical
  have hfin_adj : ∀ s : Finset E, FiniteDimensional F (IntermediateField.adjoin F (s : Set E)) :=
    fun s ↦ IntermediateField.finiteDimensional_adjoin fun z _ ↦
      (Algebra.IsAlgebraic.isAlgebraic (R := F) z).isIntegral
  let f : E → E := fun x ↦
    (σM (IntermediateField.adjoin F (({x} : Finset E) : Set E)) (hfin_adj {x})
      ⟨x, IntermediateField.subset_adjoin F _ (by simp)⟩).1
  have hf_eq : ∀ (M : IntermediateField F E) (hM : FiniteDimensional F M) (x : E) (hx : x ∈ M),
      f x = (σM M hM ⟨x, hx⟩).1 := by
    intro M hM x hx
    have hle : IntermediateField.adjoin F (({x} : Finset E) : Set E) ≤ M :=
      IntermediateField.adjoin_le_iff.mpr (by simpa using hx)
    exact (hcompat _ M (hfin_adj {x}) hM hle
      ⟨x, IntermediateField.subset_adjoin F _ (by simp)⟩).symm
  let g : E → E := fun x ↦
    ((σM (IntermediateField.adjoin F (({x} : Finset E) : Set E)) (hfin_adj {x})).symm
      ⟨x, IntermediateField.subset_adjoin F _ (by simp)⟩).1
  have hg_eq : ∀ (M : IntermediateField F E) (hM : FiniteDimensional F M) (x : E) (hx : x ∈ M),
      g x = ((σM M hM).symm ⟨x, hx⟩).1 := by
    intro M hM x hx
    let y : M := (σM M hM).symm ⟨x, hx⟩
    have hxy : (σM M hM y).1 = x := congrArg Subtype.val ((σM M hM).apply_symm_apply ⟨x, hx⟩)
    have hle : IntermediateField.adjoin F (({x} : Finset E) : Set E) ≤ M :=
      IntermediateField.adjoin_le_iff.mpr (by simpa using hx)
    let y₀ : IntermediateField.adjoin F (({x} : Finset E) : Set E) :=
      (σM _ (hfin_adj {x})).symm ⟨x, IntermediateField.subset_adjoin F _ (by simp)⟩
    have h1 : (σM M hM ⟨y₀.1, hle y₀.2⟩).1 = x := by
      rw [hcompat _ M (hfin_adj {x}) hM hle y₀]
      exact congrArg Subtype.val ((σM _ (hfin_adj {x})).apply_symm_apply _)
    have h2 : (⟨y₀.1, hle y₀.2⟩ : M) = y := (σM M hM).injective (Subtype.ext (h1.trans hxy.symm))
    exact congrArg Subtype.val h2
  refine ⟨
    { toFun := f
      invFun := g
      left_inv := fun x ↦ by
        let M := IntermediateField.adjoin F (({x, f x} : Finset E) : Set E)
        have hM := hfin_adj {x, f x}
        have hxM : x ∈ M := IntermediateField.subset_adjoin F _ (by simp)
        have hfxM : f x ∈ M := IntermediateField.subset_adjoin F _ (by simp)
        rw [hg_eq M hM (f x) hfxM]
        have h1 : (⟨f x, hfxM⟩ : M) = σM M hM ⟨x, hxM⟩ := Subtype.ext (hf_eq M hM x hxM)
        rw [h1, AlgEquiv.symm_apply_apply]
      right_inv := fun x ↦ by
        let M := IntermediateField.adjoin F (({x, g x} : Finset E) : Set E)
        have hM := hfin_adj {x, g x}
        have hxM : x ∈ M := IntermediateField.subset_adjoin F _ (by simp)
        have hgxM : g x ∈ M := IntermediateField.subset_adjoin F _ (by simp)
        rw [hf_eq M hM (g x) hgxM]
        have h1 : (⟨g x, hgxM⟩ : M) = (σM M hM).symm ⟨x, hxM⟩ := Subtype.ext (hg_eq M hM x hxM)
        rw [h1, AlgEquiv.apply_symm_apply]
      map_mul' := fun x y ↦ by
        let M := IntermediateField.adjoin F (({x, y} : Finset E) : Set E)
        have hM := hfin_adj {x, y}
        have hxM : x ∈ M := IntermediateField.subset_adjoin F _ (by simp)
        have hyM : y ∈ M := IntermediateField.subset_adjoin F _ (by simp)
        rw [hf_eq M hM x hxM, hf_eq M hM y hyM, hf_eq M hM (x * y) (mul_mem hxM hyM)]
        exact congrArg Subtype.val (map_mul (σM M hM) ⟨x, hxM⟩ ⟨y, hyM⟩)
      map_add' := fun x y ↦ by
        let M := IntermediateField.adjoin F (({x, y} : Finset E) : Set E)
        have hM := hfin_adj {x, y}
        have hxM : x ∈ M := IntermediateField.subset_adjoin F _ (by simp)
        have hyM : y ∈ M := IntermediateField.subset_adjoin F _ (by simp)
        rw [hf_eq M hM x hxM, hf_eq M hM y hyM, hf_eq M hM (x + y) (add_mem hxM hyM)]
        exact congrArg Subtype.val (map_add (σM M hM) ⟨x, hxM⟩ ⟨y, hyM⟩)
      commutes' := fun c ↦ by
        let M := IntermediateField.adjoin F ((∅ : Finset E) : Set E)
        have hM := hfin_adj ∅
        rw [hf_eq M hM (algebraMap F E c) (M.algebraMap_mem c)]
        exact congrArg Subtype.val ((σM M hM).commutes c) },
    fun M hM x ↦ hf_eq M hM x.1 x.2⟩

/-- Surjectivity of `inertiaPairingHom F E` in an abelian pro-`p'` Galois extension `E/F` with
`G^i(E/F) = ⊤` and `𝓀[F] → 𝓀[E]` surjective. -/
private theorem tame_abelian_inertiaPairingHom_surjective
    (hcomm : IsMulCommutative (E ≃ₐ[F] E))
    (hGi : ValuativeRel.inertiaGroup F (L := E) = ⊤)
    (hp' : ValuativeRel.IsProPPrimeGroup (ringExpChar 𝓀[F]) (E ≃ₐ[F] E))
    (hres_surj : Function.Surjective (algebraMap 𝓀[F] 𝓀[E])) :
    Function.Surjective (fun σ : E ≃ₐ[F] E ↦
      inertiaPairingHom F E ⟨σ, mem_inertiaGroup_of_eq_top hGi σ⟩) := by
  have hM_bij : ∀ (M : IntermediateField F E) [FiniteDimensional F M],
      letI := ValuativeRel.comap (algebraMap M E)
      haveI : ValuativeExtension F M := valuativeExtension_of_intermediateField M
      haveI : IsGalois F M := isGalois_intermediateField_of_comm hcomm M
      Function.Bijective (fun σ : M ≃ₐ[F] M ↦
        inertiaPairingHom F M ⟨σ,
          mem_inertiaGroup_of_eq_top (inertiaGroup_eq_top_of_normal_subextension hGi M) σ⟩) := by
    intro M _
    let := ValuativeRel.comap (algebraMap M E)
    have : ValuativeExtension F M := valuativeExtension_of_intermediateField M
    have : IsGalois F M := isGalois_intermediateField_of_comm hcomm M
    exact (tame_finite_galois_core (F := F) (E := M)
      (inertiaGroup_eq_top_of_normal_subextension hGi M)
      (coprime_finrank_of_isProPPrimeGroup hcomm hp' M)).2.2.2.1
  intro χ
  have hexM : ∀ (M : IntermediateField F E) [FiniteDimensional F M],
      letI := ValuativeRel.comap (algebraMap M E)
      haveI : ValuativeExtension F M := valuativeExtension_of_intermediateField M
      haveI : IsGalois F M := isGalois_intermediateField_of_comm hcomm M
      ∃ σ : M ≃ₐ[F] M,
        inertiaPairingHom F M ⟨σ,
          mem_inertiaGroup_of_eq_top (inertiaGroup_eq_top_of_normal_subextension hGi M) σ⟩ =
          pullbackChar hres_surj χ M := fun M _ ↦ (hM_bij M).2 (pullbackChar hres_surj χ M)
  have hchoice : ∃ σM : ∀ (M : IntermediateField F E), FiniteDimensional F M → (M ≃ₐ[F] M),
      ∀ (M : IntermediateField F E) (hM : FiniteDimensional F M),
        letI := ValuativeRel.comap (algebraMap M E)
        haveI : ValuativeExtension F M := valuativeExtension_of_intermediateField M
        haveI : IsGalois F M := isGalois_intermediateField_of_comm hcomm M
        inertiaPairingHom F M ⟨σM M hM,
          mem_inertiaGroup_of_eq_top (inertiaGroup_eq_top_of_normal_subextension hGi M) _⟩ =
          pullbackChar hres_surj χ M :=
    ⟨fun M hM ↦ (@hexM M hM).choose, fun M hM ↦ (@hexM M hM).choose_spec⟩
  obtain ⟨σM, hσM⟩ := hchoice
  have hcompat : ∀ (M₁ M₂ : IntermediateField F E) (h1 : FiniteDimensional F M₁)
      (h2 : FiniteDimensional F M₂) (hle : M₁ ≤ M₂) (x : M₁),
      (σM M₂ h2 ⟨x.1, hle x.2⟩).1 = (σM M₁ h1 x).1 := by
    intro M₁ M₂ h1 h2 hle
    have : IsGalois F M₁ := isGalois_intermediateField_of_comm hcomm M₁
    have : IsGalois F M₂ := isGalois_intermediateField_of_comm hcomm M₂
    let : Algebra M₁ M₂ := RingHom.toAlgebra (IntermediateField.inclusion hle)
    have : IsScalarTower F M₁ M₂ := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    let res : M₁ ≃ₐ[F] M₁ := AlgEquiv.restrictNormalHom M₁ (σM M₂ h2)
    have hres_eq : res = σM M₁ h1 := by
      let := ValuativeRel.comap (algebraMap M₁ E)
      let := ValuativeRel.comap (algebraMap M₂ E)
      have : ValuativeExtension F M₁ := valuativeExtension_of_intermediateField M₁
      have : ValuativeExtension F M₂ := valuativeExtension_of_intermediateField M₂
      have : ValuativeExtension M₁ E := ValuativeExtension.of_comap M₁ E
      have : ValuativeExtension M₂ E := ValuativeExtension.of_comap M₂ E
      apply (hM_bij M₁).1
      dsimp only
      rw [hσM M₁ h1]
      refine MonoidHom.ext fun q ↦ Units.ext ?_
      obtain ⟨γ, rfl⟩ := QuotientGroup.mk_surjective q
      obtain ⟨a, ha⟩ := ValuativeRel.valuation_surjective (K := M₁) γ.1
      have ha0 : a ≠ 0 := by rintro rfl; rw [map_zero] at ha; exact γ.ne_zero ha.symm
      let a₁ : M₁ˣ := Units.mk0 a ha0
      let a₂ : M₂ˣ := Units.mk0 ⟨a.1, hle a.2⟩
        (fun h0 ↦ ha0 (Subtype.ext (congrArg (fun z : M₂ ↦ (z : E)) h0)))
      have haE : (a.1 : E) ≠ 0 := fun h0 ↦ ha0 (Subtype.ext h0)
      have hγ_eq : γ = Units.mk0 (ValuativeRel.valuation M₁ a₁)
          ((Valuation.ne_zero_iff _).mpr a₁.ne_zero) := Units.ext ha.symm
      rw [hγ_eq]
      apply (algebraMap 𝓀[M₁] 𝓀[E]).injective
      have hL := algebraMap_inertiaPairingHom_congr M₁ M₂ res (σM M₂ h2)
        (mem_inertiaGroup_of_eq_top (inertiaGroup_eq_top_of_normal_subextension hGi M₁) res)
        (mem_inertiaGroup_of_eq_top (inertiaGroup_eq_top_of_normal_subextension hGi M₂) _)
        a₁ a₂ rfl
        (congrArg Subtype.val (AlgEquiv.restrictNormal_commutes (σM M₂ h2) M₁ a₁.1))
      rw [hL, hσM M₂ h2, algebraMap_pullbackChar_apply hres_surj χ M₂ a₂ haE,
        algebraMap_pullbackChar_apply hres_surj χ M₁ a₁ haE]
      rfl
    intro x
    have hrc := AlgEquiv.restrictNormal_commutes (σM M₂ h2) M₁ x
    have h1 : (res x).1 = (σM M₁ h1 x).1 := congrArg (fun f : M₁ ≃ₐ[F] M₁ ↦ (f x).1) hres_eq
    exact (congrArg Subtype.val hrc).symm.trans h1
  obtain ⟨σ, hσ_eq⟩ := glueAlgEquiv σM hcompat
  refine ⟨σ, MonoidHom.ext fun q ↦ Units.ext ?_⟩
  obtain ⟨γ, rfl⟩ := QuotientGroup.mk_surjective q
  obtain ⟨a, ha⟩ := ValuativeRel.valuation_surjective (K := E) γ.1
  have ha0 : a ≠ 0 := by rintro rfl; rw [map_zero] at ha; exact γ.ne_zero ha.symm
  let M : IntermediateField F E := IntermediateField.adjoin F ({a} : Set E)
  have hM : FiniteDimensional F M :=
    IntermediateField.finiteDimensional_adjoin fun z _ ↦
      (Algebra.IsAlgebraic.isAlgebraic (R := F) z).isIntegral
  have : IsGalois F M := isGalois_intermediateField_of_comm hcomm M
  have haM : a ∈ M := IntermediateField.subset_adjoin F ({a} : Set E) rfl
  let := ValuativeRel.comap (algebraMap M E)
  have : ValuativeExtension F M := valuativeExtension_of_intermediateField M
  have : ValuativeExtension M E := ValuativeExtension.of_comap M E
  let aE : Eˣ := Units.mk0 a ha0
  let aM : Mˣ := Units.mk0 ⟨a, haM⟩ (fun h0 ↦ ha0 (congrArg Subtype.val h0))
  have hγ_eq : γ = Units.mk0 (ValuativeRel.valuation E aE)
      ((Valuation.ne_zero_iff _).mpr aE.ne_zero) := Units.ext ha.symm
  rw [hγ_eq, inertiaPairingHom_apply_valuation F E ⟨σ, mem_inertiaGroup_of_eq_top hGi σ⟩ aE]
  have hσa : σ a = (σM M hM ⟨a, haM⟩).1 := hσ_eq M hM ⟨a, haM⟩
  have h1 := congrArg (fun g : valueGroupQuotient F M →* 𝓀[M]ˣ ↦
    algebraMap 𝓀[M] 𝓀[E] (g (QuotientGroup.mk (Units.mk0 (ValuativeRel.valuation M aM)
      ((Valuation.ne_zero_iff _).mpr aM.ne_zero))) : 𝓀[M])) (hσM M hM)
  rw [inertiaPairingHom_apply_valuation] at h1
  have hLHS : algebraMap 𝓀[M] 𝓀[E] ((residueFieldEquivOfValuativeRel M)
      (ValuationSubring.ramificationPairingHom F (ValuativeRel.valuation M).valuationSubring
        ⟨σM M hM,
          mem_inertiaGroup_of_eq_top (inertiaGroup_eq_top_of_normal_subextension hGi M) _⟩
        aM : IsLocalRing.ResidueField (ValuativeRel.valuation M).valuationSubring)) =
      (residueFieldEquivOfValuativeRel E)
      (ValuationSubring.ramificationPairingHom F (ValuativeRel.valuation E).valuationSubring
        ⟨σ, mem_inertiaGroup_of_eq_top hGi σ⟩ aE :
        IsLocalRing.ResidueField (ValuativeRel.valuation E).valuationSubring) := by
    change IsLocalRing.residue (ValuativeRel.valuation E).integer
        ⟨((σM M hM aM.1 / aM.1 : M) : E), _⟩ =
      IsLocalRing.residue (ValuativeRel.valuation E).integer ⟨σ aE.1 / aE.1, _⟩
    congr 1
    exact Subtype.ext (by change (σM M hM ⟨a, haM⟩).1 / a = σ a / a; rw [hσa])
  have hRHS := algebraMap_pullbackChar_apply hres_surj χ M aM ha0
  exact hLHS.symm.trans (h1.trans hRHS)

/-- Arbitrary-degree core of **Kuhlmann, Theorem 7.19** on an abstract abelian pro-`p'` Galois
extension `E/F` with `G^i(E/F) = ⊤`. -/
theorem tame_abelian_galois_properties
    (hcomm : IsMulCommutative (E ≃ₐ[F] E))
    (hGi : ValuativeRel.inertiaGroup F (L := E) = ⊤)
    (hp' : ValuativeRel.IsProPPrimeGroup (ringExpChar 𝓀[F]) (E ≃ₐ[F] E)) :
    Function.Surjective (algebraMap 𝓀[F] 𝓀[E]) ∧
    ValuativeRel.IsPPrimeGroup (ringExpChar 𝓀[F]) (valueGroupQuotient F E) ∧
    Function.Surjective (fun σ : E ≃ₐ[F] E ↦
      inertiaPairingHom F E ⟨σ, mem_inertiaGroup_of_eq_top hGi σ⟩) := by
  let p := ringExpChar 𝓀[F]
  have hM_core : ∀ (M : IntermediateField F E) [FiniteDimensional F M],
      letI := ValuativeRel.comap (algebraMap M E)
      haveI : ValuativeExtension F M := valuativeExtension_of_intermediateField M
      haveI : IsGalois F M := isGalois_intermediateField_of_comm hcomm M
      inertiaDeg F M = 1 ∧ ValuativeRel.IsPPrimeGroup p (valueGroupQuotient F M) := by
    intro M _
    let := ValuativeRel.comap (algebraMap M E)
    have : ValuativeExtension F M := valuativeExtension_of_intermediateField M
    have : IsGalois F M := isGalois_intermediateField_of_comm hcomm M
    obtain ⟨_, h2, h3, _, _⟩ := tame_finite_galois_core (F := F) (E := M)
      (inertiaGroup_eq_top_of_normal_subextension hGi M)
      (coprime_finrank_of_isProPPrimeGroup hcomm hp' M)
    exact ⟨h2, h3⟩
  have hres_surj : Function.Surjective (algebraMap 𝓀[F] 𝓀[E]) := by
    intro y
    obtain ⟨⟨x, hx⟩, rfl⟩ := IsLocalRing.residue_surjective y
    let M : IntermediateField F E := IntermediateField.adjoin F ({x} : Set E)
    have : FiniteDimensional F M :=
      IntermediateField.finiteDimensional_adjoin fun z _ ↦
        (Algebra.IsAlgebraic.isAlgebraic (R := F) z).isIntegral
    let := ValuativeRel.comap (algebraMap M E)
    have : ValuativeExtension F M := valuativeExtension_of_intermediateField M
    have : ValuativeExtension M E := ValuativeExtension.of_comap M E
    have hresM : Function.Surjective (algebraMap 𝓀[F] 𝓀[M]) :=
      inertiaDeg_eq_one_iff.mp (hM_core M).1
    have hxM : x ∈ M := IntermediateField.subset_adjoin F ({x} : Set E) rfl
    have hx_intM : (⟨x, hxM⟩ : M) ∈ (ValuativeRel.valuation M).integer := by
      rw [Valuation.mem_integer_iff, ← map_one (ValuativeRel.valuation M),
        ← (ValuativeRel.valuation M).vle_iff_le, ValuativeRel.comap_vle_iff]
      exact (ValuativeRel.valuation E).vle_iff_le.mpr
        (by simpa [Valuation.mem_integer_iff] using hx)
    obtain ⟨c, hc⟩ := hresM (IsLocalRing.residue _ ⟨⟨x, hxM⟩, hx_intM⟩)
    refine ⟨c, ?_⟩
    have hmap := congrArg (algebraMap 𝓀[M] 𝓀[E]) hc
    rw [← IsScalarTower.algebraMap_apply 𝓀[F] 𝓀[M] 𝓀[E]] at hmap
    exact hmap
  have hv_p' : ValuativeRel.IsPPrimeGroup p (valueGroupQuotient F E) := by
    intro q
    obtain ⟨γ, rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨x, hx⟩ := ValuativeRel.valuation_surjective (K := E)
      (γ : ValuativeRel.ValueGroupWithZero E)
    have hx0 : x ≠ 0 := by rintro rfl; rw [map_zero] at hx; exact γ.ne_zero hx.symm
    let M : IntermediateField F E := IntermediateField.adjoin F ({x} : Set E)
    have : FiniteDimensional F M :=
      IntermediateField.finiteDimensional_adjoin fun z _ ↦
        (Algebra.IsAlgebraic.isAlgebraic (R := F) z).isIntegral
    let := ValuativeRel.comap (algebraMap M E)
    have : ValuativeExtension F M := valuativeExtension_of_intermediateField M
    have : ValuativeExtension M E := ValuativeExtension.of_comap M E
    have hxM : x ∈ M := IntermediateField.subset_adjoin F ({x} : Set E) rfl
    have hxM0 : (⟨x, hxM⟩ : M) ≠ 0 := fun h0 ↦ hx0 (congrArg Subtype.val h0)
    let γM : (ValuativeRel.ValueGroupWithZero M)ˣ :=
      Units.mk0 (ValuativeRel.valuation M ⟨x, hxM⟩) ((Valuation.ne_zero_iff _).mpr hxM0)
    obtain ⟨m, hm_pos, hm_cop, hm_pow⟩ := (hM_core M).2 (QuotientGroup.mk γM)
    refine ⟨m, hm_pos, hm_cop, ?_⟩
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff] at hm_pow ⊢
    obtain ⟨u, hu⟩ := hm_pow
    refine ⟨u, Units.ext ?_⟩
    have h1 := congrArg (fun z : (ValuativeRel.ValueGroupWithZero M)ˣ ↦
      mapValueGroupWithZero M E (z : ValuativeRel.ValueGroupWithZero M)) hu
    change mapValueGroupWithZero M E (mapValueGroupWithZero F M u.1) =
      mapValueGroupWithZero M E ((ValuativeRel.valuation M ⟨x, hxM⟩) ^ m) at h1
    have hcomp : mapValueGroupWithZero M E (mapValueGroupWithZero F M u.1) =
        mapValueGroupWithZero F E u.1 :=
      congrArg (fun f : _ →*₀ _ ↦ f u.1) (mapValueGroupWithZero_comp (K := F) (F := M) (L := E))
    rw [hcomp, map_pow, mapValueGroupWithZero_valuation (A := M) (B := E)] at h1
    simpa [hx] using h1
  exact ⟨hres_surj, hv_p', tame_abelian_inertiaPairingHom_surjective hcomm hGi hp' hres_surj⟩

/-- Abstract subextension correspondence for **Kuhlmann, Theorem 7.19**: in an abelian pro-`p'`
Galois extension `E/F` with `G^i(E/F) = ⊤`, an automorphism `σ ∈ Gal(E/F)` fixes `K'` iff
`inertiaPairingHom F E σ` vanishes on `vK' / vF`. -/
theorem tame_abelian_mem_fixingSubgroup_iff
    (hcomm : IsMulCommutative (E ≃ₐ[F] E))
    (hGi : ValuativeRel.inertiaGroup F (L := E) = ⊤)
    (hp' : ValuativeRel.IsProPPrimeGroup (ringExpChar 𝓀[F]) (E ≃ₐ[F] E))
    (K' : IntermediateField F E) (σ : E ≃ₐ[F] E) :
    letI := ValuativeRel.comap (algebraMap K' E)
    haveI : ValuativeExtension K' E := ValuativeExtension.of_comap K' E
    σ ∈ K'.fixingSubgroup ↔
      ∀ γ ∈ valueGroupSubgroup K' E,
        inertiaPairingHom F E ⟨σ, mem_inertiaGroup_of_eq_top hGi σ⟩ (QuotientGroup.mk γ) = 1 := by
  let := ValuativeRel.comap (algebraMap K' E)
  have hK'E : ValuativeExtension K' E := ValuativeExtension.of_comap K' E
  constructor
  · intro hσ γ hγ
    obtain ⟨u, rfl⟩ := hγ
    obtain ⟨c, hc⟩ := ValuativeRel.valuation_surjective (K := K') u.1
    have hc0 : c ≠ 0 := by rintro rfl; rw [map_zero] at hc; exact u.ne_zero hc.symm
    have hcE0 : (c : E) ≠ 0 := fun h0 ↦ hc0 (Subtype.ext h0)
    have hσc : σ c.1 = c.1 := (IntermediateField.mem_fixingSubgroup_iff K' σ).mp hσ c.1 c.2
    have hγeq : Units.map (mapValueGroupWithZero K' E).toMonoidHom u =
        Units.mk0 (ValuativeRel.valuation E (Units.mk0 c.1 hcE0 : E))
          ((Valuation.ne_zero_iff _).mpr hcE0) := by
      apply Units.ext
      change mapValueGroupWithZero K' E u.1 = ValuativeRel.valuation E c.1
      rw [← hc, mapValueGroupWithZero_valuation]
      rfl
    rw [hγeq]
    apply Units.ext
    rw [inertiaPairingHom_apply_valuation F E ⟨σ, mem_inertiaGroup_of_eq_top hGi σ⟩
      (Units.mk0 c.1 hcE0)]
    have hdiv : σ c.1 / c.1 = 1 := by rw [hσc, div_self hcE0]
    have hres : (ValuationSubring.ramificationPairingHom F
        (ValuativeRel.valuation E).valuationSubring ⟨σ, mem_inertiaGroup_of_eq_top hGi σ⟩
        (Units.mk0 c.1 hcE0) :
        IsLocalRing.ResidueField (ValuativeRel.valuation E).valuationSubring) = 1 := by
      change IsLocalRing.residue (ValuativeRel.valuation E).valuationSubring
        ⟨σ c.1 / c.1, _⟩ = 1
      have hsub :
          (⟨σ c.1 / c.1, by simp [hdiv]⟩ : (ValuativeRel.valuation E).valuationSubring) = 1 :=
        Subtype.ext hdiv
      simp [hsub]
    rw [hres, map_one]
    rfl
  · intro hvanish
    rw [IntermediateField.mem_fixingSubgroup_iff]
    intro x hxK'
    let M : IntermediateField F E := IntermediateField.adjoin F ({x} : Set E)
    have hMK' : M ≤ K' := IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr hxK')
    have : FiniteDimensional F M :=
      IntermediateField.finiteDimensional_adjoin fun z _ ↦
        (Algebra.IsAlgebraic.isAlgebraic (R := F) z).isIntegral
    have : IsGalois F M := isGalois_intermediateField_of_comm hcomm M
    let := ValuativeRel.comap (algebraMap M E)
    have hFM : ValuativeExtension F M := valuativeExtension_of_intermediateField M
    have hME : ValuativeExtension M E := ValuativeExtension.of_comap M E
    have hcopM := coprime_finrank_of_isProPPrimeGroup hcomm hp' M
    have hGiM := inertiaGroup_eq_top_of_normal_subextension hGi M
    have hinjM := (tame_finite_galois_core (F := F) (E := M) hGiM hcopM).2.2.2.1.1
    let σM : M ≃ₐ[F] M := AlgEquiv.restrictNormalHom M σ
    have hσM1 : σM = 1 := by
      apply hinjM
      refine MonoidHom.ext fun q ↦ Units.ext ?_
      obtain ⟨γ, rfl⟩ := QuotientGroup.mk_surjective q
      obtain ⟨a, ha⟩ := ValuativeRel.valuation_surjective (K := M) γ.1
      have ha0 : a ≠ 0 := by rintro rfl; rw [map_zero] at ha; exact γ.ne_zero ha.symm
      let aM : Mˣ := Units.mk0 a ha0
      let aE : Eˣ := Units.mk0 a.1 (fun h0 ↦ ha0 (Subtype.ext h0))
      have hγeq : γ = Units.mk0 (ValuativeRel.valuation M aM)
          ((Valuation.ne_zero_iff _).mpr aM.ne_zero) := Units.ext ha.symm
      rw [hγeq]
      have h1 : (inertiaPairingHom F M ⟨1, mem_inertiaGroup_of_eq_top hGiM 1⟩
          (QuotientGroup.mk (Units.mk0 (ValuativeRel.valuation M aM)
            ((Valuation.ne_zero_iff _).mpr aM.ne_zero))) : 𝓀[M]) = 1 := by
        have h1' : (⟨1, mem_inertiaGroup_of_eq_top hGiM 1⟩ :
            (ValuativeRel.valuation M).valuationSubring.inertiaGroup F) = 1 := rfl
        rw [h1', map_one]; rfl
      rw [h1]
      apply (algebraMap 𝓀[M] 𝓀[E]).injective
      rw [map_one]
      have hγK' : Units.mk0 (ValuativeRel.valuation E aE)
          ((Valuation.ne_zero_iff _).mpr aE.ne_zero) ∈ valueGroupSubgroup K' E := by
        let aK' : K' := ⟨a.1, hMK' a.2⟩
        have haK'0 : aK' ≠ 0 := fun h0 ↦ ha0 (Subtype.ext (congrArg (fun z : K' ↦ (z : E)) h0))
        refine ⟨Units.mk0 (ValuativeRel.valuation K' aK') ((Valuation.ne_zero_iff _).mpr haK'0),
          Units.ext ?_⟩
        change mapValueGroupWithZero K' E (ValuativeRel.valuation K' aK') = _
        rw [mapValueGroupWithZero_valuation]
        rfl
      have hv := congrArg Units.val (hvanish _ hγK')
      rw [inertiaPairingHom_apply_valuation F E ⟨σ, mem_inertiaGroup_of_eq_top hGi σ⟩ aE] at hv
      rw [inertiaPairingHom_apply_valuation F M ⟨σM, mem_inertiaGroup_of_eq_top hGiM σM⟩ aM]
      have hcomm_a : (σM aM.1).1 = σ aM.1.1 := AlgEquiv.restrictNormal_commutes σ M aM.1
      have hres_eq : algebraMap 𝓀[M] 𝓀[E] ((residueFieldEquivOfValuativeRel M)
          (ValuationSubring.ramificationPairingHom F (ValuativeRel.valuation M).valuationSubring
            ⟨σM, mem_inertiaGroup_of_eq_top hGiM σM⟩ aM :
            IsLocalRing.ResidueField (ValuativeRel.valuation M).valuationSubring)) =
          (residueFieldEquivOfValuativeRel E)
          (ValuationSubring.ramificationPairingHom F (ValuativeRel.valuation E).valuationSubring
            ⟨σ, mem_inertiaGroup_of_eq_top hGi σ⟩ aE :
            IsLocalRing.ResidueField (ValuativeRel.valuation E).valuationSubring) := by
        change IsLocalRing.residue (ValuativeRel.valuation E).integer
            ⟨((σM aM.1 / aM.1 : M) : E), _⟩ =
          IsLocalRing.residue (ValuativeRel.valuation E).integer ⟨σ aE.1 / aE.1, _⟩
        congr 1
        exact Subtype.ext (by change (σM aM.1).1 / aM.1.1 = σ aM.1.1 / aM.1.1; rw [hcomm_a])
      exact hres_eq.trans hv
    have hxM : x ∈ M := IntermediateField.subset_adjoin F ({x} : Set E) rfl
    have hrc := AlgEquiv.restrictNormal_commutes σ M ⟨x, hxM⟩
    change σ (algebraMap M E ⟨x, hxM⟩) = x
    rw [← hrc, show σ.restrictNormal M = σM from rfl, hσM1]
    rfl

/-- In an abelian pro-`p'` Galois extension `E/F` with `G^i(E/F) = ⊤`, for any intermediate fields
`F ≤ K₀ ≤ K₁ ≤ E` with `K₁ / K₀` finite, `[K₁ : K₀] = ramificationIdx K₀ K₁` and
`inertiaDeg K₀ K₁ = 1`. -/
theorem tame_abelian_intermediate_finrank_eq_ramificationIdx
    (hcomm : IsMulCommutative (E ≃ₐ[F] E))
    (hGi : ValuativeRel.inertiaGroup F (L := E) = ⊤)
    (hp' : ValuativeRel.IsProPPrimeGroup (ringExpChar 𝓀[F]) (E ≃ₐ[F] E))
    (K₀ : IntermediateField F E) (K₁ : IntermediateField K₀ E) [FiniteDimensional K₀ K₁] :
    letI := ValuativeRel.comap (algebraMap K₀ E)
    letI := ValuativeRel.comap (algebraMap K₁ E)
    haveI : ValuativeExtension K₀ E := ValuativeExtension.of_comap K₀ E
    haveI : ValuativeExtension K₀ K₁ := valuativeExtension_of_intermediateField K₁
    Module.finrank K₀ K₁ = ramificationIdx K₀ K₁ ∧ inertiaDeg K₀ K₁ = 1 := by
  let := ValuativeRel.comap (algebraMap K₀ E)
  let := ValuativeRel.comap (algebraMap K₁ E)
  have hFK₀ : ValuativeExtension F K₀ := valuativeExtension_of_intermediateField K₀
  have hK₀E : ValuativeExtension K₀ E := ValuativeExtension.of_comap K₀ E
  have hK₀K₁ : ValuativeExtension K₀ K₁ := valuativeExtension_of_intermediateField K₁
  have hchar : ringExpChar 𝓀[K₀] = ringExpChar 𝓀[F] := by
    have : ExpChar 𝓀[K₀] (ringExpChar 𝓀[F]) :=
      expChar_of_injective_ringHom (algebraMap 𝓀[F] 𝓀[K₀]).injective (ringExpChar 𝓀[F])
    exact ringExpChar.eq 𝓀[K₀] (ringExpChar 𝓀[F])
  have hcomm0 : IsMulCommutative (E ≃ₐ[K₀] E) := by
    constructor; constructor
    intro σ τ
    let e := ValuativeRel.fixingSubgroupEquivContinuous K₀
    apply e.symm.injective
    rw [map_mul, map_mul]
    exact Subtype.ext (hcomm.is_comm.comm _ _)
  have hp'0 : ValuativeRel.IsProPPrimeGroup (ringExpChar 𝓀[K₀]) (E ≃ₐ[K₀] E) := by
    rw [hchar]
    let e := ValuativeRel.fixingSubgroupEquivContinuous K₀
    have hsub : ValuativeRel.IsProPPrimeGroup (ringExpChar 𝓀[F]) K₀.fixingSubgroup := by
      intro N _ hNopen
      obtain ⟨U, hUopen, hUN⟩ := isOpen_induced_iff.mp hNopen
      have h1U : (1 : E ≃ₐ[F] E) ∈ U := by
        have h1 : (1 : K₀.fixingSubgroup) ∈ Subtype.val ⁻¹' U := by rw [hUN]; exact one_mem N
        exact h1
      obtain ⟨M, hMU⟩ :=
        (InfiniteGalois.krullTopology_mem_nhds_one_iff_of_isGalois (k := F) (K := E) U).mp
          (hUopen.mem_nhds h1U)
      have hMopen : IsOpen (M.fixingSubgroup : Set (E ≃ₐ[F] E)) :=
        ((InfiniteGalois.isOpen_and_normal_iff_finite_and_isGalois M.1).mpr
          ⟨inferInstance, inferInstance⟩).1
      have hMnorm : M.fixingSubgroup.Normal :=
        ((InfiniteGalois.isOpen_and_normal_iff_finite_and_isGalois M.1).mpr
          ⟨inferInstance, inferInstance⟩).2
      have hleN : M.fixingSubgroup.subgroupOf K₀.fixingSubgroup ≤ N := fun g hg ↦ by
        have hgU : g ∈ Subtype.val ⁻¹' U := hMU hg
        rwa [hUN] at hgU
      have hqM := hp' M.fixingSubgroup hMopen
      let φ : K₀.fixingSubgroup →* ((E ≃ₐ[F] E) ⧸ M.fixingSubgroup) :=
        (QuotientGroup.mk' M.fixingSubgroup).comp K₀.fixingSubgroup.subtype
      have hker : φ.ker = M.fixingSubgroup.subgroupOf K₀.fixingSubgroup := by
        ext g
        simp only [MonoidHom.mem_ker, φ, MonoidHom.comp_apply, QuotientGroup.mk'_apply,
          Subgroup.coe_subtype, QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf]
      have hq1 : ValuativeRel.IsPPrimeGroup (ringExpChar 𝓀[F])
          (K₀.fixingSubgroup ⧸ M.fixingSubgroup.subgroupOf K₀.fixingSubgroup) :=
        (hqM.to_subgroup φ.range).of_equiv
          ((QuotientGroup.quotientMulEquivOfEq hker).symm.trans
            (QuotientGroup.quotientKerEquivRange φ)).symm
      let ψ : (K₀.fixingSubgroup ⧸ M.fixingSubgroup.subgroupOf K₀.fixingSubgroup) →*
          (K₀.fixingSubgroup ⧸ N) :=
        QuotientGroup.map _ N (MonoidHom.id _) hleN
      exact hq1.of_surjective (φ := ψ) fun q ↦ by
        obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
        exact ⟨QuotientGroup.mk g, rfl⟩
    exact hsub.of_continuousMulEquiv e
  have hGi0 : ValuativeRel.inertiaGroup K₀ (L := E) = ⊤ := by
    rw [eq_top_iff]
    intro σ _
    change σ ∈ (ValuativeRel.valuation E).valuationSubring.inertiaGroup K₀
    rw [ValuationSubring.mem_inertiaGroup_iff]
    intro x hx
    let e := ValuativeRel.fixingSubgroupEquivContinuous K₀
    exact (ValuationSubring.mem_inertiaGroup_iff.mp
      (mem_inertiaGroup_of_eq_top hGi (e.symm σ).1)) x hx
  have hgalK₁ : IsGalois K₀ K₁ := isGalois_intermediateField_of_comm hcomm0 K₁
  have hcopK₁ : Nat.Coprime (Module.finrank K₀ K₁) (ringExpChar 𝓀[K₀]) :=
    coprime_finrank_of_isProPPrimeGroup hcomm0 hp'0 K₁
  have hGiK₁ : ValuativeRel.inertiaGroup K₀ (L := K₁) = ⊤ :=
    inertiaGroup_eq_top_of_normal_subextension hGi0 K₁
  obtain ⟨h1, h2, _, _, _⟩ := tame_finite_galois_core (F := K₀) (E := K₁) hGiK₁ hcopK₁
  exact ⟨h1, h2⟩

end AbelianTameCore

end ValuativeExtension
