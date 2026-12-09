/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import FundamentalInequality.Ramification.RamificationFieldP

/-!
# The descended ramification pairing (Kuhlmann, §7.5, (7.11)–(7.14))

For any algebraic valuative field extension `(E/F, v)`, this file descends Stage 7A's
`ValuationSubring.ramificationPairingHom` to the value-group quotient `vE / vF`:

* `ValuativeExtension.inertiaPairingHom` : for any algebraic `ValuativeExtension F E`, the
  homomorphism `G^i(E/F) →* (((ValueGroupWithZero E)ˣ ⧸ valueGroupSubgroup F E) →* 𝓀[E]ˣ)`
  (**Kuhlmann, §7.5, (7.11)**).
* `ValuativeExtension.ker_inertiaPairingHom` : its kernel is `G^r(E/F)` inside `G^i(E/F)`.
* `ValuativeExtension.inertiaQuotientRamificationEquivGal` : for a normal algebraic `L/K`,
  `G^i(L/K) / G^r(L/K) ≃* Gal(V/T)`.
* `ValuativeExtension.inertiaGroup_ramificationField_over_inertiaField` : `G^i(V/T) = ⊤`.
* `ValuativeExtension.ramificationPairingVHom` : `Gal(V/T) →* ((vV / vT) →* 𝓀[V]ˣ)`
  (**Kuhlmann, §7.5, (7.13)**).
* `ValuativeExtension.ramificationCharHomPPrime` and
  `ValuativeExtension.ramificationCharHomPPrime_injective` (**Kuhlmann, §7.5, (7.14)**):
  the injective homomorphism `Gal(V/T) ↪ Hom((vV / vT)_{p'}, 𝓀[V]ˣ)`.
* `ValuativeExtension.isMulCommutative_gal_ramificationField_over_inertiaField` and
  `ValuativeExtension.isMulCommutative_inertiaQuotientRamification` : `Gal(V/T) ≃* G^i / G^r`
  is abelian (**Kuhlmann, §7.5, p. 181**).

## References

* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §7.5 ((7.11)–(7.14), p. 180–181).
-/

@[expose] public section

open scoped Pointwise ValuativeRel

namespace ValuativeExtension

section GeneralPairing

variable (F E : Type*) [Field F] [Field E] [Algebra F E] [Algebra.IsAlgebraic F E]
  [ValuativeRel F] [ValuativeRel E] [ValuativeExtension F E]

/-- Every element of `vE / vF` has finite order in an algebraic valuative extension `E/F`. -/
theorem isOfFinOrder_valueGroupQuotient
    (q : (ValuativeRel.ValueGroupWithZero E)ˣ ⧸ valueGroupSubgroup F E) :
    IsOfFinOrder q := by
  obtain ⟨γ, rfl⟩ := QuotientGroup.mk_surjective q
  obtain ⟨a, ha⟩ := ValuativeRel.valuation_surjective (K := E)
    (γ : ValuativeRel.ValueGroupWithZero E)
  have ha0 : a ≠ 0 := by
    rintro rfl; rw [map_zero] at ha; exact γ.ne_zero ha.symm
  let M : IntermediateField F E := IntermediateField.adjoin F ({a} : Set E)
  have hM_fin : FiniteDimensional F M :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsAlgebraic.isAlgebraic a).isIntegral
  let := ValuativeRel.comap (algebraMap M E)
  have hFM : ValuativeExtension F M := valuativeExtension_of_intermediateField M
  have hME : ValuativeExtension M E := ValuativeExtension.of_comap M E
  have : Finite ((ValuativeRel.ValueGroupWithZero M)ˣ ⧸ valueGroupSubgroup F M) :=
    finite_valueGroup_quotient (K := F) (L := M)
  let aM : M := ⟨a, IntermediateField.mem_adjoin_simple_self F a⟩
  have haM0 : aM ≠ 0 := fun h ↦ ha0 (congrArg Subtype.val h)
  let γM : (ValuativeRel.ValueGroupWithZero M)ˣ :=
    Units.mk0 (ValuativeRel.valuation M aM) ((Valuation.ne_zero_iff _).mpr haM0)
  have hfin_aM : IsOfFinOrder (QuotientGroup.mk γM :
      (ValuativeRel.ValueGroupWithZero M)ˣ ⧸ valueGroupSubgroup F M) :=
    isOfFinOrder_of_finite _
  obtain ⟨n, hn_pos, hn_pow⟩ := isOfFinOrder_iff_pow_eq_one.mp hfin_aM
  rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff] at hn_pow
  obtain ⟨u, hu⟩ := hn_pow
  refine isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn_pos, ?_⟩
  rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
  refine ⟨u, ?_⟩
  apply Units.ext
  have h1 := congrArg (fun z : (ValuativeRel.ValueGroupWithZero M)ˣ ↦
    mapValueGroupWithZero M E (z : ValuativeRel.ValueGroupWithZero M)) hu
  have hγM : mapValueGroupWithZero M E (γM : ValuativeRel.ValueGroupWithZero M) = γ := by
    change mapValueGroupWithZero M E (ValuativeRel.valuation M aM) = γ
    rw [mapValueGroupWithZero_valuation]
    exact ha
  have hu_comp : mapValueGroupWithZero M E
      (mapValueGroupWithZero F M (u : ValuativeRel.ValueGroupWithZero F)) =
      mapValueGroupWithZero F E (u : ValuativeRel.ValueGroupWithZero F) := by
    obtain ⟨c, hc⟩ := ValuativeRel.valuation_surjective (K := F)
      (u : ValuativeRel.ValueGroupWithZero F)
    rw [← hc, mapValueGroupWithZero_valuation, mapValueGroupWithZero_valuation,
      mapValueGroupWithZero_valuation, ← IsScalarTower.algebraMap_apply F M E]
  change mapValueGroupWithZero F E (u : ValuativeRel.ValueGroupWithZero F) = (γ : _) ^ n
  rw [← hu_comp]
  simpa [map_pow, hγM] using h1

/-- Canonical ring isomorphism `IsLocalRing.ResidueField B ≃+* 𝓀[E]` where `B = valuationSubring`.
-/
noncomputable def residueFieldEquivOfValuativeRel (E : Type*) [Field E] [ValuativeRel E] :
    IsLocalRing.ResidueField (ValuativeRel.valuation E).valuationSubring ≃+* 𝓀[E] :=
  let e := (integerEquivValuationSubring E).symm
  haveI : IsLocalHom e.toRingHom :=
    ⟨fun _ hx ↦ by simpa [e] using hx.map e.symm.toRingHom⟩
  IsLocalRing.ResidueField.mapEquiv e

/-- Canonical surjection `Eˣ →* (ValueGroupWithZero E)ˣ ⧸ valueGroupSubgroup F E`. -/
noncomputable def unitsValuationQuotMap :
    Eˣ →* ((ValuativeRel.ValueGroupWithZero E)ˣ ⧸ valueGroupSubgroup F E) :=
  (QuotientGroup.mk' (valueGroupSubgroup F E)).comp
    { toFun := fun a ↦ Units.mk0 (ValuativeRel.valuation E a.1)
        ((Valuation.ne_zero_iff _).mpr a.ne_zero)
      map_one' := Units.ext (map_one _)
      map_mul' := fun _ _ ↦ Units.ext (map_mul _ _ _) }

omit [Algebra.IsAlgebraic F E] in
theorem unitsValuationQuotMap_surjective :
    Function.Surjective (unitsValuationQuotMap F E) := by
  intro q
  obtain ⟨γ, rfl⟩ := QuotientGroup.mk_surjective q
  obtain ⟨a, ha⟩ := ValuativeRel.valuation_surjective (K := E)
    (γ : ValuativeRel.ValueGroupWithZero E)
  have ha0 : a ≠ 0 := by
    rintro rfl; rw [map_zero] at ha; exact γ.ne_zero ha.symm
  exact ⟨Units.mk0 a ha0, congrArg QuotientGroup.mk (Units.ext ha)⟩

/-- **Kuhlmann, §7.5, (7.11)**: for any algebraic `ValuativeExtension F E`, the ramification
pairing descends to `G^i(E/F) →* ((vE / vF) →* 𝓀[E]ˣ)`. -/
noncomputable def inertiaPairingHom :
    ValuativeRel.inertiaGroup F (L := E) →*
      (((ValuativeRel.ValueGroupWithZero E)ˣ ⧸ valueGroupSubgroup F E) →* 𝓀[E]ˣ) := by
  let B := (ValuativeRel.valuation E).valuationSubring
  let eRes : (IsLocalRing.ResidueField B)ˣ ≃* 𝓀[E]ˣ :=
    Units.mapEquiv (residueFieldEquivOfValuativeRel E).toMulEquiv
  let qMap := unitsValuationQuotMap F E
  have hsurj := unitsValuationQuotMap_surjective F E
  let eQ : (Eˣ ⧸ qMap.ker) ≃*
      ((ValuativeRel.ValueGroupWithZero E)ˣ ⧸ valueGroupSubgroup F E) :=
    QuotientGroup.quotientKerEquivOfSurjective qMap hsurj
  have hker_le : ∀ g : ValuativeRel.inertiaGroup F (L := E),
      qMap.ker ≤ (eRes.toMonoidHom.comp (ValuationSubring.ramificationPairingHom F B g)).ker := by
    intro g a ha
    rw [MonoidHom.mem_ker] at ha ⊢
    obtain ⟨u, hu⟩ := (QuotientGroup.eq_one_iff _).mp ha
    obtain ⟨c, hc⟩ := ValuativeRel.valuation_surjective (K := F)
      (u : ValuativeRel.ValueGroupWithZero F)
    have hc0 : c ≠ 0 := by
      rintro rfl; rw [map_zero] at hc; exact u.ne_zero hc.symm
    have hval_eq : ValuativeRel.valuation E (algebraMap F E c) =
        ValuativeRel.valuation E a.1 := by
      rw [← mapValueGroupWithZero_valuation (A := F) (B := E), hc]
      exact congrArg Units.val hu
    let b : E := a.1 / algebraMap F E c
    have hb_val : ValuativeRel.valuation E b = 1 := by
      rw [map_div₀, hval_eq, div_self ((Valuation.ne_zero_iff _).mpr a.ne_zero)]
    have hbB : b ∈ B := by change ValuativeRel.valuation E b ≤ 1; rw [hb_val]
    have hbinvB : b⁻¹ ∈ B := by
      change ValuativeRel.valuation E b⁻¹ ≤ 1; rw [map_inv₀, hb_val, inv_one]
    have hgb_nu : g.1 b - b ∈ B.nonunits := (ValuationSubring.mem_inertiaGroup_iff.mp g.2) b hbB
    have hga_div : g.1 a.1 / a.1 = g.1 b / b := by
      have hc_ne : algebraMap F E c ≠ 0 :=
        (map_ne_zero_iff _ (algebraMap F E).injective).mpr hc0
      simp only [b, map_div₀, AlgEquiv.commutes]
      field_simp
    have hdiff : g.1 a.1 / a.1 - 1 ∈ B.nonunits := by
      have hb0 : b ≠ 0 := by
        intro h0; have : ValuativeRel.valuation E b = 0 := by rw [h0, map_zero]
        rw [hb_val] at this; exact one_ne_zero this
      have heq : g.1 a.1 / a.1 - 1 = (g.1 b - b) * b⁻¹ := by rw [hga_div]; field_simp
      rw [heq, ValuativeRel.mem_nonunits_valuationSubring_iff_valuation_lt_one, map_mul]
      exact mul_lt_one_of_lt_of_le
        (ValuativeRel.mem_nonunits_valuationSubring_iff_valuation_lt_one.mp hgb_nu) hbinvB
    rw [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, map_eq_one_iff _ eRes.injective]
    apply Units.ext
    change IsLocalRing.residue B ⟨g.1 a.1 / a.1, _⟩ = 1
    rw [← sub_eq_zero, ← map_one (IsLocalRing.residue B), ← map_sub,
      IsLocalRing.residue_eq_zero_iff, ← ValuationSubring.coe_mem_nonunits_iff]
    exact hdiff
  refine
    { toFun := fun g ↦
        (QuotientGroup.lift qMap.ker
          (eRes.toMonoidHom.comp (ValuationSubring.ramificationPairingHom F B g))
          (hker_le g)).comp eQ.symm.toMonoidHom
      map_one' := by
        refine MonoidHom.ext fun q ↦ ?_
        obtain ⟨a, rfl⟩ := hsurj q
        have h1 : eQ.symm (qMap a) = QuotientGroup.mk a := eQ.symm_apply_apply (QuotientGroup.mk a)
        change QuotientGroup.lift qMap.ker _ (hker_le 1) (eQ.symm (qMap a)) = 1
        rw [h1, QuotientGroup.lift_mk, MonoidHom.comp_apply, map_one, MonoidHom.one_apply, map_one]
      map_mul' := fun g₁ g₂ ↦ by
        refine MonoidHom.ext fun q ↦ ?_
        obtain ⟨a, rfl⟩ := hsurj q
        have h1 : eQ.symm (qMap a) = QuotientGroup.mk a := eQ.symm_apply_apply (QuotientGroup.mk a)
        change QuotientGroup.lift qMap.ker _ (hker_le (g₁ * g₂)) (eQ.symm (qMap a)) =
          QuotientGroup.lift qMap.ker _ (hker_le g₁) (eQ.symm (qMap a)) *
          QuotientGroup.lift qMap.ker _ (hker_le g₂) (eQ.symm (qMap a))
        rw [h1, QuotientGroup.lift_mk, QuotientGroup.lift_mk, QuotientGroup.lift_mk,
          MonoidHom.comp_apply, MonoidHom.comp_apply, MonoidHom.comp_apply, map_mul,
          MonoidHom.mul_apply, map_mul] }

/-- Evaluating `inertiaPairingHom F E` on the coset of `v(a)` (`a ∈ Eˣ`) agrees with
`ValuationSubring.ramificationPairingHom F B` under `residueFieldEquivOfValuativeRel`. -/
theorem inertiaPairingHom_apply_valuation (g : ValuativeRel.inertiaGroup F (L := E)) (a : Eˣ) :
    (inertiaPairingHom F E g
        (QuotientGroup.mk (Units.mk0 (ValuativeRel.valuation E a.1)
          ((Valuation.ne_zero_iff _).mpr a.ne_zero))) : 𝓀[E]) =
      residueFieldEquivOfValuativeRel E
        (ValuationSubring.ramificationPairingHom F
          (ValuativeRel.valuation E).valuationSubring g a) := by
  unfold inertiaPairingHom
  dsimp only [MonoidHom.coe_mk, OneHom.coe_mk, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
  have h1 : (QuotientGroup.quotientKerEquivOfSurjective (unitsValuationQuotMap F E)
      (unitsValuationQuotMap_surjective F E)).symm
      (unitsValuationQuotMap F E a) = QuotientGroup.mk a :=
    MulEquiv.symm_apply_apply _ (QuotientGroup.mk a)
  have h2 : (QuotientGroup.mk (Units.mk0 (ValuativeRel.valuation E a.1)
      ((Valuation.ne_zero_iff _).mpr a.ne_zero)) :
      (ValuativeRel.ValueGroupWithZero E)ˣ ⧸ valueGroupSubgroup F E) =
      unitsValuationQuotMap F E a := rfl
  rw [h2, h1]
  rfl

/-- **Kuhlmann, Theorem 7.2(c) / §7.5**: the kernel of `inertiaPairingHom F E` is
`(G^r(E/F)).subgroupOf (G^i(E/F))`. -/
theorem ker_inertiaPairingHom :
    (inertiaPairingHom F E).ker =
      (ValuativeRel.ramificationGroup F (L := E)).subgroupOf
        (ValuativeRel.inertiaGroup F (L := E)) := by
  let B := (ValuativeRel.valuation E).valuationSubring
  rw [← ValuationSubring.ker_ramificationPairingHom (K := F) B]
  ext g
  simp only [MonoidHom.mem_ker, MonoidHom.ext_iff, MonoidHom.one_apply]
  constructor
  · intro h a
    have h1 := congrArg Units.val (h (QuotientGroup.mk (Units.mk0 (ValuativeRel.valuation E a.1)
      ((Valuation.ne_zero_iff _).mpr a.ne_zero))))
    rw [inertiaPairingHom_apply_valuation, Units.val_one] at h1
    apply Units.ext
    exact (residueFieldEquivOfValuativeRel E).injective (h1.trans (map_one _).symm)
  · intro h q
    obtain ⟨a, rfl⟩ := unitsValuationQuotMap_surjective F E q
    apply Units.ext
    change (inertiaPairingHom F E g (QuotientGroup.mk (Units.mk0 (ValuativeRel.valuation E a.1)
      ((Valuation.ne_zero_iff _).mpr a.ne_zero))) : 𝓀[E]) = 1
    rw [inertiaPairingHom_apply_valuation, h a, Units.val_one, map_one]

/-- Every character `χ : (vE / vF) →* 𝓀[E]ˣ` is determined by its restriction to `p'`-torsion when
`ExpChar 𝓀[E] p`, and vanishes on `p`-elements. -/
theorem eq_one_of_pow_expChar_pow_eq_one {k : Type*} [Field k] (p : ℕ) [ExpChar k p]
    {u : kˣ} {n : ℕ} (h : u ^ p ^ n = 1) : u = 1 := by
  apply Units.ext
  have hval : (u : k) ^ p ^ n = 1 := congrArg Units.val h
  have hsub : ((u : k) - 1) ^ p ^ n = 0 := by
    rw [sub_pow_expChar_pow (p := p), one_pow, hval, sub_self]
  exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero hsub)

end GeneralPairing

section RamificationFieldPairing

variable {K L : Type*} [Field K] [Field L] [Algebra K L] [Normal K L]
  [ValuativeRel K] [ValuativeRel L] [ValuativeExtension K L]

/-- **Kuhlmann, §7.5, p. 180**: the canonical group isomorphism `G^i / G^r ≃* Gal(V/T)`. -/
noncomputable def inertiaQuotientRamificationEquivGal :
    (ValuativeRel.inertiaGroup K (L := L) ⧸
        (ValuativeRel.ramificationGroup K (L := L)).subgroupOf
          (ValuativeRel.inertiaGroup K (L := L))) ≃*
      (IntermediateField.extendScalars
          (ValuativeRel.inertiaField_le_ramificationField (K := K) (L := L)) ≃ₐ[
            ValuativeRel.inertiaField K (L := L)]
        IntermediateField.extendScalars
          (ValuativeRel.inertiaField_le_ramificationField (K := K) (L := L))) := by
  let B := (ValuativeRel.valuation L).valuationSubring
  let T := ValuativeRel.inertiaField K (L := L)
  let VT := IntermediateField.extendScalars
    (ValuativeRel.inertiaField_le_ramificationField (K := K) (L := L))
  haveI : IsGalois T VT := ValuationSubring.isGalois_ramificationField_over_inertiaField B
  have hTfix : T.fixingSubgroup = B.inertiaGroup K := ValuationSubring.fixingSubgroup_inertiaField B
  let eIT : B.inertiaGroup K ≃* (L ≃ₐ[T] L) :=
    (MulEquiv.subgroupCongr hTfix.symm).trans T.fixingSubgroupEquiv
  let res : B.inertiaGroup K →* (VT ≃ₐ[T] VT) :=
    (AlgEquiv.restrictNormalHom VT).comp eIT.toMonoidHom
  have hres_surj : Function.Surjective res :=
    (AlgEquiv.restrictNormalHom_surjective L).comp eIT.surjective
  have hres_ker : res.ker = (B.ramificationGroup K).subgroupOf (B.inertiaGroup K) := by
    ext g
    rw [MonoidHom.mem_ker, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, AlgEquiv.ext_iff,
      Subgroup.mem_subgroupOf, ← ValuationSubring.fixingSubgroup_ramificationField B,
      IntermediateField.mem_fixingSubgroup_iff]
    constructor
    · intro h x hx
      have h1 := congrArg Subtype.val (h ⟨x, hx⟩)
      have hcomm := AlgEquiv.restrictNormal_commutes (eIT g) VT ⟨x, hx⟩
      change ((AlgEquiv.restrictNormalHom VT (eIT g)) ⟨x, hx⟩ : L) = (eIT g) x at hcomm
      have heIT : (eIT g) x = g.1 x := rfl
      rw [← heIT, ← hcomm]
      exact h1
    · intro h y
      apply Subtype.ext
      have hcomm := AlgEquiv.restrictNormal_commutes (eIT g) VT y
      change ((AlgEquiv.restrictNormalHom VT (eIT g)) y : L) = (eIT g) y.1 at hcomm
      have heIT : (eIT g) y.1 = g.1 y.1 := rfl
      rw [hcomm, heIT]
      exact h y.1 y.2
  exact (QuotientGroup.quotientMulEquivOfEq hres_ker.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective res hres_surj)

omit [ValuativeRel K] [ValuativeExtension K L] in
/-- Every `σ : Gal(V/T)` lifts to an element of `G^i(L/K)`. -/
theorem exists_mem_inertiaGroup_restrictNormal_eq
    (σ : IntermediateField.extendScalars
          (ValuativeRel.inertiaField_le_ramificationField (K := K) (L := L))
        ≃ₐ[ValuativeRel.inertiaField K (L := L)]
      IntermediateField.extendScalars
          (ValuativeRel.inertiaField_le_ramificationField (K := K) (L := L))) :
    ∃ g : ValuativeRel.inertiaGroup K (L := L),
      ∀ x : IntermediateField.extendScalars
        (ValuativeRel.inertiaField_le_ramificationField (K := K) (L := L)),
        g.1 x.1 = (σ x).1 := by
  let B := (ValuativeRel.valuation L).valuationSubring
  let T := ValuativeRel.inertiaField K (L := L)
  let VT := IntermediateField.extendScalars
    (ValuativeRel.inertiaField_le_ramificationField (K := K) (L := L))
  have : IsGalois T VT := ValuationSubring.isGalois_ramificationField_over_inertiaField B
  let σL : L ≃ₐ[T] L := σ.liftNormal L
  let σ' : T.fixingSubgroup := T.fixingSubgroupEquiv.symm σL
  have hσ'_i : σ'.1 ∈ ValuativeRel.inertiaGroup K (L := L) :=
    (ValuativeRel.fixingSubgroup_inertiaField (K := K) (L := L)) ▸ σ'.2
  refine ⟨⟨σ'.1, hσ'_i⟩, fun x ↦ ?_⟩
  have h1 : σ'.1 x.1 = σL x.1 := congrFun (T.coe_fixingSubgroupEquiv_symm_apply σL) x.1
  rw [h1]
  exact AlgEquiv.liftNormal_commutes σ L x

omit [ValuativeRel K] [ValuativeExtension K L] in
/-- For the extension `V/T`, every automorphism lies in `G^i(V/T)`. -/
theorem inertiaGroup_ramificationField_over_inertiaField_eq_top :
    letI := ValuativeRel.comap (algebraMap (IntermediateField.extendScalars
      (ValuativeRel.inertiaField_le_ramificationField (K := K) (L := L))) L)
    ValuativeRel.inertiaGroup (ValuativeRel.inertiaField K (L := L))
        (L := IntermediateField.extendScalars
          (ValuativeRel.inertiaField_le_ramificationField (K := K) (L := L))) = ⊤ := by
  let T := ValuativeRel.inertiaField K (L := L)
  let VT := IntermediateField.extendScalars
    (ValuativeRel.inertiaField_le_ramificationField (K := K) (L := L))
  let := ValuativeRel.comap (algebraMap VT L)
  rw [eq_top_iff]
  intro σ _
  obtain ⟨g, hg⟩ := exists_mem_inertiaGroup_restrictNormal_eq σ
  rw [ValuativeRel.inertiaGroup, ValuationSubring.mem_inertiaGroup_iff]
  intro x hx
  have hxL : x.1 ∈ (ValuativeRel.valuation L).valuationSubring := by
    rw [ValuativeRel.valuationSubring_comap] at hx
    exact hx
  have hnuL : g.1 x.1 - x.1 ∈ (ValuativeRel.valuation L).valuationSubring.nonunits :=
    (ValuationSubring.mem_inertiaGroup_iff.mp g.2) x.1 hxL
  rw [ValuativeRel.mem_nonunits_valuationSubring_iff_valuation_lt_one] at hnuL ⊢
  rw [← map_one (ValuativeRel.valuation VT), ← (ValuativeRel.valuation VT).vlt_iff_lt,
    ← ValuativeRel.not_vle, ValuativeRel.comap_vle_iff]
  intro hge
  have hge' : (1 : L) ≤ᵥ (σ x).1 - x.1 := hge
  rw [← hg x, (ValuativeRel.valuation L).vle_iff_le, map_one] at hge'
  exact hnuL.not_ge hge'

/-- **Kuhlmann, §7.5, (7.13)**: the pairing homomorphism `Gal(V/T) →* ((vV / vT) →* 𝓀[V]ˣ)`,
obtained by composing `inertiaPairingHom T VT` with `G^i(V/T) = ⊤`. -/
noncomputable def ramificationPairingVHom :
    letI := ValuativeRel.comap (algebraMap (ValuativeRel.inertiaField K (L := L)) L)
    letI := ValuativeRel.comap (algebraMap (IntermediateField.extendScalars
      (ValuativeRel.inertiaField_le_ramificationField (K := K) (L := L))) L)
    haveI : ValuativeExtension (ValuativeRel.inertiaField K (L := L))
      (IntermediateField.extendScalars
        (ValuativeRel.inertiaField_le_ramificationField (K := K) (L := L))) :=
      valuativeExtension_extendScalars _
    (IntermediateField.extendScalars
        (ValuativeRel.inertiaField_le_ramificationField (K := K) (L := L)) ≃ₐ[
          ValuativeRel.inertiaField K (L := L)]
      IntermediateField.extendScalars
        (ValuativeRel.inertiaField_le_ramificationField (K := K) (L := L))) →*
      (((ValuativeRel.ValueGroupWithZero (IntermediateField.extendScalars
          (ValuativeRel.inertiaField_le_ramificationField (K := K) (L := L))))ˣ ⧸
        valueGroupSubgroup (ValuativeRel.inertiaField K (L := L))
          (IntermediateField.extendScalars
            (ValuativeRel.inertiaField_le_ramificationField (K := K) (L := L)))) →*
        (𝓀[IntermediateField.extendScalars
          (ValuativeRel.inertiaField_le_ramificationField (K := K) (L := L))])ˣ) :=
  letI := ValuativeRel.comap (algebraMap (ValuativeRel.inertiaField K (L := L)) L)
  letI := ValuativeRel.comap (algebraMap (IntermediateField.extendScalars
    (ValuativeRel.inertiaField_le_ramificationField (K := K) (L := L))) L)
  haveI : ValuativeExtension (ValuativeRel.inertiaField K (L := L))
    (IntermediateField.extendScalars
      (ValuativeRel.inertiaField_le_ramificationField (K := K) (L := L))) :=
    valuativeExtension_extendScalars _
  (inertiaPairingHom (ValuativeRel.inertiaField K (L := L))
    (IntermediateField.extendScalars
      (ValuativeRel.inertiaField_le_ramificationField (K := K) (L := L)))).comp
    { toFun := fun σ ↦
        ⟨σ, inertiaGroup_ramificationField_over_inertiaField_eq_top (K := K) (L := L) ▸
          Subgroup.mem_top σ⟩
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl }

/-- Canonical inclusion of the `p'`-torsion quotient `pPrimeDivisibleClosure p H ⧸ H` into
`G ⧸ H`. -/
def pPrimeQuotientIncl (p : ℕ) {G : Type*} [CommGroup G] (H : Subgroup G) :
    (ValuativeRel.pPrimeDivisibleClosure p H ⧸
        H.subgroupOf (ValuativeRel.pPrimeDivisibleClosure p H)) →*
      (G ⧸ H) :=
  QuotientGroup.lift (H.subgroupOf (ValuativeRel.pPrimeDivisibleClosure p H))
    ((QuotientGroup.mk' H).comp (ValuativeRel.pPrimeDivisibleClosure p H).subtype) fun _ hx ↦
    (QuotientGroup.eq_one_iff _).mpr hx

/-- **Kuhlmann, §7.5, (7.14)**: restricting `ramificationPairingVHom` to the `p'`-divisible closure
of `vT` in `vV`. -/
noncomputable def ramificationCharHomPPrime :
    letI := ValuativeRel.comap (algebraMap (ValuativeRel.inertiaField K (L := L)) L)
    letI := ValuativeRel.comap (algebraMap (IntermediateField.extendScalars
      (ValuativeRel.inertiaField_le_ramificationField (K := K) (L := L))) L)
    haveI : ValuativeExtension (ValuativeRel.inertiaField K (L := L))
      (IntermediateField.extendScalars
        (ValuativeRel.inertiaField_le_ramificationField (K := K) (L := L))) :=
      valuativeExtension_extendScalars _
    let H := valueGroupSubgroup (ValuativeRel.inertiaField K (L := L))
      (IntermediateField.extendScalars
        (ValuativeRel.inertiaField_le_ramificationField (K := K) (L := L)))
    let P := ValuativeRel.pPrimeDivisibleClosure (ringExpChar 𝓀[K]) H
    (IntermediateField.extendScalars
        (ValuativeRel.inertiaField_le_ramificationField (K := K) (L := L)) ≃ₐ[
          ValuativeRel.inertiaField K (L := L)]
      IntermediateField.extendScalars
        (ValuativeRel.inertiaField_le_ramificationField (K := K) (L := L))) →*
      ((P ⧸ H.subgroupOf P) →*
        (𝓀[IntermediateField.extendScalars
          (ValuativeRel.inertiaField_le_ramificationField (K := K) (L := L))])ˣ) :=
  letI := ValuativeRel.comap (algebraMap (ValuativeRel.inertiaField K (L := L)) L)
  letI := ValuativeRel.comap (algebraMap (IntermediateField.extendScalars
    (ValuativeRel.inertiaField_le_ramificationField (K := K) (L := L))) L)
  haveI : ValuativeExtension (ValuativeRel.inertiaField K (L := L))
    (IntermediateField.extendScalars
      (ValuativeRel.inertiaField_le_ramificationField (K := K) (L := L))) :=
    valuativeExtension_extendScalars _
  let H := valueGroupSubgroup (ValuativeRel.inertiaField K (L := L))
    (IntermediateField.extendScalars
      (ValuativeRel.inertiaField_le_ramificationField (K := K) (L := L)))
  { toFun := fun σ ↦
      (ramificationPairingVHom (K := K) (L := L) σ).comp
        (pPrimeQuotientIncl (ringExpChar 𝓀[K]) H)
    map_one' := by ext; simp
    map_mul' := fun _ _ ↦ by ext; simp }

/-- **Kuhlmann, §7.5, (7.14)** (injectivity): `ramificationCharHomPPrime` is injective. -/
theorem ramificationCharHomPPrime_injective :
    letI := ValuativeRel.comap (algebraMap (ValuativeRel.inertiaField K (L := L)) L)
    letI := ValuativeRel.comap (algebraMap (IntermediateField.extendScalars
      (ValuativeRel.inertiaField_le_ramificationField (K := K) (L := L))) L)
    haveI : ValuativeExtension (ValuativeRel.inertiaField K (L := L))
      (IntermediateField.extendScalars
        (ValuativeRel.inertiaField_le_ramificationField (K := K) (L := L))) :=
      valuativeExtension_extendScalars _
    Function.Injective (ramificationCharHomPPrime (K := K) (L := L)) := by
  let B := (ValuativeRel.valuation L).valuationSubring
  let T := ValuativeRel.inertiaField K (L := L)
  let V := ValuativeRel.ramificationField K (L := L)
  let VT := IntermediateField.extendScalars
    (ValuativeRel.inertiaField_le_ramificationField (K := K) (L := L))
  let := ValuativeRel.comap (algebraMap T L)
  let := ValuativeRel.comap (algebraMap V L)
  let := ValuativeRel.comap (algebraMap VT L)
  have hKT : ValuativeExtension K T := valuativeExtension_of_intermediateField T
  have hKV : ValuativeExtension K V := valuativeExtension_of_intermediateField V
  have hTV : ValuativeExtension T VT := valuativeExtension_extendScalars _
  have hVL : ValuativeExtension V L := ValuativeExtension.of_comap V L
  have hVTL : ValuativeExtension VT L := ValuativeExtension.of_comap VT L
  let p := ringExpChar 𝓀[K]
  have hExpL : ExpChar 𝓀[L] p :=
    expChar_of_injective_ringHom (algebraMap 𝓀[K] 𝓀[L]).injective p
  rw [injective_iff_map_eq_one]
  intro σ hσ
  obtain ⟨g, hg⟩ := exists_mem_inertiaGroup_restrictNormal_eq σ
  have hg_gr : g.1 ∈ B.ramificationGroup K := by
    rw [← Subgroup.mem_subgroupOf (K := B.inertiaGroup K),
      ← ValuationSubring.ker_ramificationPairingHom B, MonoidHom.mem_ker]
    refine MonoidHom.ext fun a ↦ ?_
    let γ : (ValuativeRel.ValueGroupWithZero L)ˣ :=
      Units.mk0 (ValuativeRel.valuation L (a : L)) ((Valuation.ne_zero_iff _).mpr a.ne_zero)
    have hfin : IsOfFinOrder (QuotientGroup.mk γ :
        (ValuativeRel.ValueGroupWithZero L)ˣ ⧸ valueGroupSubgroup K L) :=
      isOfFinOrder_valueGroupQuotient K L _
    let N := orderOf (QuotientGroup.mk γ :
      (ValuativeRel.ValueGroupWithZero L)ˣ ⧸ valueGroupSubgroup K L)
    have hN_pos : 0 < N := hfin.orderOf_pos
    have hN_pow : γ ^ N ∈ valueGroupSubgroup K L := by
      rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow]
      exact pow_orderOf_eq_one _
    have hsplit : ∃ (k m : ℕ), N = p ^ k * m ∧ 0 < m ∧ Nat.Coprime m p := by
      have hExp : ExpChar 𝓀[K] p := inferInstance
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
    have hγpk_mem : γ ^ p ^ k ∈
        ValuativeRel.pPrimeDivisibleClosure p (valueGroupSubgroup K L) :=
      ⟨m, hm_pos, hm_cop, by rw [← pow_mul, ← hN_eq]; exact hN_pow⟩
    have hle_VL : ValuativeRel.pPrimeDivisibleClosure p (valueGroupSubgroup K L) ≤
        valueGroupSubgroup V L :=
      ValuativeRel.pPrimeDivisibleClosure_le_of_isPGroup_quotient
        (fun x ⟨u, hu⟩ ↦ by
          obtain ⟨c, hc⟩ := ValuativeRel.valuation_surjective (K := K)
            (u : ValuativeRel.ValueGroupWithZero K)
          have hc0 : c ≠ 0 := by rintro rfl; rw [map_zero] at hc; exact u.ne_zero hc.symm
          refine ⟨Units.mk0 (ValuativeRel.valuation V (algebraMap K V c))
            ((Valuation.ne_zero_iff _).mpr
              ((map_ne_zero_iff _ (algebraMap K V).injective).mpr hc0)), ?_⟩
          apply Units.ext
          change mapValueGroupWithZero V L (ValuativeRel.valuation V (algebraMap K V c)) = (x : _)
          rw [mapValueGroupWithZero_valuation, ← IsScalarTower.algebraMap_apply K V L,
            ← mapValueGroupWithZero_valuation (A := K) (B := L), hc]
          exact congrArg Units.val hu)
        (isPGroup_valueGroupQuotient_ramificationField (K := K) (L := L))
    obtain ⟨vγ, hvγ⟩ := hle_VL hγpk_mem
    obtain ⟨b, hb⟩ := ValuativeRel.valuation_surjective (K := V)
      (vγ : ValuativeRel.ValueGroupWithZero V)
    have hb0 : b ≠ 0 := by rintro rfl; rw [map_zero] at hb; exact vγ.ne_zero hb.symm
    let bVT : VTˣ := Units.mk0 ⟨b.1, b.2⟩ (fun h0 ↦ hb0 (Subtype.ext (congrArg Subtype.val h0)))
    have hb_valL : ValuativeRel.valuation L bVT.1.1 = ValuativeRel.valuation L (a.1 ^ p ^ k) := by
      have h1 := congrArg Units.val hvγ
      change mapValueGroupWithZero V L (vγ : ValuativeRel.ValueGroupWithZero V) =
        (ValuativeRel.valuation L a.1) ^ p ^ k at h1
      rw [← hb, mapValueGroupWithZero_valuation, ← map_pow] at h1
      exact h1
    let γbVT : (ValuativeRel.ValueGroupWithZero VT)ˣ :=
      Units.mk0 (ValuativeRel.valuation VT bVT.1) ((Valuation.ne_zero_iff _).mpr bVT.ne_zero)
    have hγbVT_mem : γbVT ∈ ValuativeRel.pPrimeDivisibleClosure p (valueGroupSubgroup T VT) := by
      refine ⟨m, hm_pos, hm_cop, ?_⟩
      obtain ⟨uK, huK⟩ := hN_pow
      obtain ⟨c, hc⟩ := ValuativeRel.valuation_surjective (K := K)
        (uK : ValuativeRel.ValueGroupWithZero K)
      have hc0 : c ≠ 0 := by rintro rfl; rw [map_zero] at hc; exact uK.ne_zero hc.symm
      refine ⟨Units.mk0 (ValuativeRel.valuation T (algebraMap K T c))
        ((Valuation.ne_zero_iff _).mpr
          ((map_ne_zero_iff _ (algebraMap K T).injective).mpr hc0)), ?_⟩
      apply Units.ext
      apply (mapValueGroupWithZero_strictMono (A := VT) (B := L)).injective
      change mapValueGroupWithZero VT L
          (mapValueGroupWithZero T VT (ValuativeRel.valuation T (algebraMap K T c))) =
        mapValueGroupWithZero VT L ((ValuativeRel.valuation VT bVT.1) ^ m)
      rw [mapValueGroupWithZero_valuation (A := T) (B := VT),
        mapValueGroupWithZero_valuation (A := VT) (B := L),
        map_pow, mapValueGroupWithZero_valuation (A := VT) (B := L)]
      change ValuativeRel.valuation L (algebraMap K L c) = (ValuativeRel.valuation L bVT.1.1) ^ m
      rw [hb_valL, ← map_pow, ← pow_mul, ← hN_eq, map_pow]
      have h1 := congrArg Units.val huK
      change mapValueGroupWithZero K L (uK : ValuativeRel.ValueGroupWithZero K) =
        (ValuativeRel.valuation L a.1) ^ N at h1
      rw [← hc, mapValueGroupWithZero_valuation] at h1
      exact h1
    have hσb_eq1 : (ramificationPairingVHom (K := K) (L := L) σ (QuotientGroup.mk γbVT) : 𝓀[VT]) =
        1 :=
      congrArg Units.val (congrArg (fun f ↦ f (QuotientGroup.mk ⟨γbVT, hγbVT_mem⟩)) hσ)
    have hσb_nu : (σ bVT.1).1 / bVT.1.1 - 1 ∈ B.nonunits := by
      change (inertiaPairingHom T VT ⟨σ, _⟩ (QuotientGroup.mk γbVT) : 𝓀[VT]) = 1 at hσb_eq1
      rw [inertiaPairingHom_apply_valuation] at hσb_eq1
      have hres1 : (ValuationSubring.ramificationPairingHom T
          (ValuativeRel.valuation VT).valuationSubring ⟨σ, _⟩ bVT :
          IsLocalRing.ResidueField (ValuativeRel.valuation VT).valuationSubring) = 1 :=
        (residueFieldEquivOfValuativeRel VT).injective (hσb_eq1.trans (map_one _).symm)
      change IsLocalRing.residue (ValuativeRel.valuation VT).valuationSubring
        ⟨σ bVT.1 / bVT.1, _⟩ = 1 at hres1
      rw [← sub_eq_zero, ← map_one (IsLocalRing.residue _), ← map_sub,
        IsLocalRing.residue_eq_zero_iff, ← ValuationSubring.coe_mem_nonunits_iff] at hres1
      rw [ValuativeRel.mem_nonunits_valuationSubring_iff_valuation_lt_one] at hres1 ⊢
      rw [← map_one (ValuativeRel.valuation L), ← (ValuativeRel.valuation L).vlt_iff_lt,
        ← ValuativeRel.not_vle]
      intro hge
      have hge' : (1 : VT) ≤ᵥ σ bVT.1 / bVT.1 - 1 := by
        rw [ValuativeRel.comap_vle_iff]
        exact hge
      rw [(ValuativeRel.valuation VT).vle_iff_le, map_one] at hge'
      exact hres1.not_ge hge'
    have hExpB : ExpChar (IsLocalRing.ResidueField B) p :=
      expChar_of_injective_ringHom (residueFieldEquivOfValuativeRel L).symm.toRingHom.injective p
    apply eq_one_of_pow_expChar_pow_eq_one p (n := k)
    rw [← map_pow]
    let bL : Lˣ := Units.mk0 bVT.1.1 (fun h0 ↦ bVT.ne_zero (Subtype.ext h0))
    let r : Lˣ := a ^ p ^ k * bL⁻¹
    have hr_val : ValuativeRel.valuation L (r : L) = 1 := by
      change ValuativeRel.valuation L (a.1 ^ p ^ k * bVT.1.1⁻¹) = 1
      rw [map_mul, map_inv₀, hb_valL,
        mul_inv_cancel₀ ((Valuation.ne_zero_iff _).mpr (pow_ne_zero _ a.ne_zero))]
    have hr_one : ValuationSubring.ramificationPairingHom K B g r = 1 := by
      apply Units.ext
      change IsLocalRing.residue B ⟨g.1 r.1 / r.1, _⟩ = 1
      rw [← sub_eq_zero, ← map_one (IsLocalRing.residue B), ← map_sub,
        IsLocalRing.residue_eq_zero_iff, ← ValuationSubring.coe_mem_nonunits_iff]
      have hrB : r.1 ∈ B := by change ValuativeRel.valuation L r.1 ≤ 1; rw [hr_val]
      have hrinvB : r.1⁻¹ ∈ B := by
        change ValuativeRel.valuation L r.1⁻¹ ≤ 1; rw [map_inv₀, hr_val, inv_one]
      have hgr_nu : g.1 r.1 - r.1 ∈ B.nonunits :=
        (ValuationSubring.mem_inertiaGroup_iff.mp g.2) r.1 hrB
      have hsub : g.1 r.1 / r.1 - 1 = (g.1 r.1 - r.1) * r.1⁻¹ := by field_simp
      change g.1 r.1 / r.1 - 1 ∈ B.nonunits
      rw [hsub, ValuativeRel.mem_nonunits_valuationSubring_iff_valuation_lt_one, map_mul]
      exact mul_lt_one_of_lt_of_le
        (ValuativeRel.mem_nonunits_valuationSubring_iff_valuation_lt_one.mp hgr_nu) hrinvB
    have hbL_one : ValuationSubring.ramificationPairingHom K B g bL = 1 := by
      apply Units.ext
      change IsLocalRing.residue B ⟨g.1 bL.1 / bL.1, _⟩ = 1
      rw [← sub_eq_zero, ← map_one (IsLocalRing.residue B), ← map_sub,
        IsLocalRing.residue_eq_zero_iff, ← ValuationSubring.coe_mem_nonunits_iff]
      change g.1 bVT.1.1 / bVT.1.1 - 1 ∈ B.nonunits
      rwa [hg bVT.1]
    have hmul : a ^ p ^ k = r * bL := by simp [r]
    rw [hmul, map_mul, hr_one, hbL_one, mul_one]
  ext x
  have hfix : g.1 x.1 = x.1 :=
    (IntermediateField.mem_fixingSubgroup_iff _ g.1).mp
      ((ValuativeRel.fixingSubgroup_ramificationField (K := K) (L := L)).symm ▸ hg_gr) x.1 x.2
  exact (hg x).symm.trans hfix

/-- **Kuhlmann, §7.5, p. 181**: `ramificationPairingVHom` is injective. -/
theorem ramificationPairingVHom_injective :
    letI := ValuativeRel.comap (algebraMap (ValuativeRel.inertiaField K (L := L)) L)
    letI := ValuativeRel.comap (algebraMap (IntermediateField.extendScalars
      (ValuativeRel.inertiaField_le_ramificationField (K := K) (L := L))) L)
    haveI : ValuativeExtension (ValuativeRel.inertiaField K (L := L))
      (IntermediateField.extendScalars
        (ValuativeRel.inertiaField_le_ramificationField (K := K) (L := L))) :=
      valuativeExtension_extendScalars _
    Function.Injective (ramificationPairingVHom (K := K) (L := L)) := by
  intro σ τ h
  apply ramificationCharHomPPrime_injective (K := K) (L := L)
  exact congrArg (fun f ↦ f.comp (pPrimeQuotientIncl (ringExpChar 𝓀[K]) _)) h

omit [ValuativeRel K] [ValuativeExtension K L] in
/-- **Kuhlmann, Lemma 7.18**: `G^i / G^r` is abelian. -/
theorem isMulCommutative_inertiaQuotientRamification :
    IsMulCommutative
      (ValuativeRel.inertiaGroup K (L := L) ⧸
        (ValuativeRel.ramificationGroup K (L := L)).subgroupOf
          (ValuativeRel.inertiaGroup K (L := L))) := by
  let B := (ValuativeRel.valuation L).valuationSubring
  let φ := ValuationSubring.ramificationPairingHom K B
  have hker := ValuationSubring.ker_ramificationPairingHom (K := K) B
  let emb : (B.inertiaGroup K ⧸ (B.ramificationGroup K).subgroupOf (B.inertiaGroup K)) →*
      (Lˣ →* (IsLocalRing.ResidueField B)ˣ) :=
    (QuotientGroup.kerLift φ).comp (QuotientGroup.quotientMulEquivOfEq hker.symm).toMonoidHom
  have hemb_inj : Function.Injective emb :=
    (QuotientGroup.kerLift_injective φ).comp
      (QuotientGroup.quotientMulEquivOfEq hker.symm).injective
  refine ⟨⟨fun a b ↦ hemb_inj ?_⟩⟩
  rw [map_mul, map_mul]
  exact MonoidHom.ext fun x ↦ mul_comm _ _

omit [ValuativeRel K] [ValuativeExtension K L] in
/-- **Kuhlmann, §7.5, p. 181, Lemma 7.18**: `Gal(V/T)` is abelian. -/
theorem isMulCommutative_gal_ramificationField_over_inertiaField :
    IsMulCommutative
      (IntermediateField.extendScalars
          (ValuativeRel.inertiaField_le_ramificationField (K := K) (L := L)) ≃ₐ[
            ValuativeRel.inertiaField K (L := L)]
        IntermediateField.extendScalars
          (ValuativeRel.inertiaField_le_ramificationField (K := K) (L := L))) := by
  have hcomm := isMulCommutative_inertiaQuotientRamification (K := K) (L := L)
  let e := inertiaQuotientRamificationEquivGal (K := K) (L := L)
  refine ⟨⟨fun σ τ ↦ e.symm.injective ?_⟩⟩
  rw [map_mul, map_mul]
  exact hcomm.is_comm.comm _ _

end RamificationFieldPairing

end ValuativeExtension
