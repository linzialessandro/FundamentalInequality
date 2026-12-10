/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import FundamentalInequality.Ramification.AbsoluteProps
public import Mathlib.FieldTheory.SeparableDegree

/-!
# Intersections of algebraic extensions with `K^i` and `K^r` (Kuhlmann, Lemma 7.32)

Let `(K, v)` be a henselian valued field with residue characteristic exponent
`p = ringExpChar 𝓀[K]`, and let `L : IntermediateField K (AlgebraicClosure K)` be a finite
extension (not necessarily normal or separable). Writing `T₀ = L ⊓ K^i` and `V₀ = L ⊓ K^r`,
this file proves **Kuhlmann, Lemma 7.32**:

* **Part (a)**:
  - `ValuativeExtension.mapValueGroupWithZero_inf_absoluteInertiaField_surjective` :
    `v(L ∩ K^i) = vK`.
  - `ValuativeExtension.isPurelyInseparable_residueField_over_inf_absoluteInertiaField` and
    `ValuativeExtension.fieldRange_residueField_inf_absoluteInertiaField_eq_separableClosure` :
    `𝓀[L ∩ K^i]` is the relative separable closure of `𝓀[K]` in `𝓀[L]`.
  - `ValuativeExtension.finrank_inf_absoluteInertiaField_eq_finSepDegree` :
    `[L ∩ K^i : K] = Field.finSepDegree 𝓀[K] 𝓀[L]`.
* **Part (b)**:
  - `ValuativeExtension.residueField_inf_absoluteRamificationField_surjective` :
    `𝓀[L ∩ K^r] = 𝓀[L ∩ K^i]`.
  - `ValuativeExtension.valueGroupSubgroup_inf_absoluteRamificationField_eq_pPrimeDivisibleClosure`:
    `v(L ∩ K^r)` is the relative `p'`-divisible closure of `vK` in `vL`.
  - `ValuativeExtension.finrank_inf_absoluteRamificationField_over_inertia_eq` :
    if `e(L / K) = p ^ μ * e₀` with `Nat.Coprime e₀ p`, then `[L ∩ K^r : L ∩ K^i] = e₀`.

## References

* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §7.7, Lemma 7.32.
-/

@[expose] public section

open scoped ValuativeRel

universe u

namespace ValuativeExtension

section Helpers

/-- In a finite Galois extension `E / F`, a subgroup whose fixed field is `⊥` equals `⊤`. -/
private theorem eq_top_of_fixedField_eq_bot {F E : Type*} [Field F] [Field E] [Algebra F E]
    [FiniteDimensional F E] [IsGalois F E] (H : Subgroup (E ≃ₐ[F] E))
    (h : IntermediateField.fixedField H = ⊥) : H = ⊤ := by
  have hcard : Nat.card H = Nat.card (E ≃ₐ[F] E) := by
    have h1 : Module.finrank (IntermediateField.fixedField H) E = Nat.card H :=
      IntermediateField.finrank_fixedField_eq_card H
    have hfin_bot : Module.finrank F (IntermediateField.fixedField H) = 1 := by
      rw [h, IntermediateField.finrank_bot]
    have h2 := Module.finrank_mul_finrank F (IntermediateField.fixedField H) E
    rw [hfin_bot, one_mul] at h2
    rw [← h1, h2, IsGalois.card_aut_eq_finrank F E]
  have : Finite (E ≃ₐ[F] E) := Finite.of_fintype _
  exact Subgroup.eq_top_of_card_eq H hcard

/-- Galois diamond degree identity: if `E / K` is a finite Galois intermediate field of `Ω / K`
and `L ⊔ E` is finite Galois over `L`, then `[L ⊔ E : L] = [E : L ⊓ E]`. -/
private theorem finrank_sup_eq_finrank_inf_of_isGalois {K Ω : Type*} [Field K] [Field Ω]
    [Algebra K Ω] (L E : IntermediateField K Ω) [FiniteDimensional K E] [IsGalois K E]
    [FiniteDimensional L (IntermediateField.extendScalars (le_sup_left : L ≤ L ⊔ E))]
    [IsGalois L (IntermediateField.extendScalars (le_sup_left : L ≤ L ⊔ E))] :
    Module.finrank L (IntermediateField.extendScalars (le_sup_left : L ≤ L ⊔ E)) =
      Module.finrank (L ⊓ E : IntermediateField K Ω)
        (IntermediateField.extendScalars (inf_le_right : L ⊓ E ≤ E)) := by
  let E₀ : IntermediateField K Ω := L ⊓ E
  let EE : IntermediateField E₀ Ω := IntermediateField.extendScalars (inf_le_right : E₀ ≤ E)
  let LE : IntermediateField L Ω := IntermediateField.extendScalars (le_sup_left : L ≤ L ⊔ E)
  let : Algebra E₀ E :=
    RingHom.toAlgebra (IntermediateField.inclusion (inf_le_right : E₀ ≤ E)).toRingHom
  have : IsScalarTower K E₀ E := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let eEE : E ≃ₐ[E₀] EE :=
    { toFun := fun x ↦ ⟨x.1, x.2⟩, invFun := fun x ↦ ⟨x.1, x.2⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl, map_add' := fun _ _ ↦ rfl, commutes' := fun _ ↦ rfl }
  have hgal_EE : IsGalois E₀ EE := by
    have : IsGalois E₀ E := IsGalois.tower_top_of_isGalois K E₀ E
    exact IsGalois.of_algEquiv eEE
  have hfin_EE : FiniteDimensional E₀ EE := by
    have : FiniteDimensional E₀ E := Module.Finite.of_restrictScalars_finite K E₀ E
    exact eEE.toLinearEquiv.finiteDimensional
  have hpres : ∀ (σ : LE ≃ₐ[L] LE) (x : EE), (σ ⟨x.1, (le_sup_right : E ≤ L ⊔ E) x.2⟩).1 ∈ E := by
    intro σ x
    have hsplit : ((minpoly K (⟨x.1, x.2⟩ : E)).map (algebraMap K E)).Splits :=
      Normal.splits ‹IsGalois K E›.to_normal ⟨x.1, x.2⟩
    have hroot : Polynomial.aeval (σ ⟨x.1, (le_sup_right : E ≤ L ⊔ E) x.2⟩)
        (minpoly K (⟨x.1, x.2⟩ : E)) = 0 := by
      have h1 : Polynomial.aeval (⟨x.1, (le_sup_right : E ≤ L ⊔ E) x.2⟩ : LE)
          (minpoly K (⟨x.1, x.2⟩ : E)) = 0 := by
        have hmin : minpoly K (⟨x.1, (le_sup_right : E ≤ L ⊔ E) x.2⟩ : LE) =
            minpoly K (⟨x.1, x.2⟩ : E) := by
          rw [← minpoly.algHom_eq (LE.val.restrictScalars K) Subtype.val_injective]
          exact minpoly.algHom_eq E.val Subtype.val_injective ⟨x.1, x.2⟩
        rw [← hmin, minpoly.aeval]
      have h2 := congrArg (σ.restrictScalars K) h1
      rwa [map_zero, ← Polynomial.aeval_algHom_apply] at h2
    rw [Polynomial.splits_iff_exists_multiset] at hsplit
    obtain ⟨s, hs⟩ := hsplit
    have hrootΩ : Polynomial.aeval (σ ⟨x.1, (le_sup_right : E ≤ L ⊔ E) x.2⟩).1
        (minpoly K (⟨x.1, x.2⟩ : E)) = 0 := by
      have h2 := congrArg (LE.val.restrictScalars K) hroot
      rwa [map_zero, ← Polynomial.aeval_algHom_apply] at h2
    have hmap : (minpoly K (⟨x.1, x.2⟩ : E)).map (algebraMap K Ω) =
        ((minpoly K (⟨x.1, x.2⟩ : E)).map (algebraMap K E)).map E.val.toRingHom := by
      rw [Polynomial.map_map]; rfl
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, hmap, hs, Polynomial.map_mul,
      Polynomial.map_C, Polynomial.map_multiset_prod, Multiset.map_map,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_multiset_prod,
      Multiset.map_map] at hrootΩ
    have hlc : E.val ((minpoly K (⟨x.1, x.2⟩ : E)).map (algebraMap K E)).leadingCoeff ≠ 0 := by
      rw [Polynomial.leadingCoeff_map_of_injective (algebraMap K E).injective,
        (minpoly.monic (Algebra.IsIntegral.isIntegral (R := K) (⟨x.1, x.2⟩ : E))).leadingCoeff,
        map_one, map_one]
      exact one_ne_zero
    have hprod0 := (mul_eq_zero.mp hrootΩ).resolve_left hlc
    obtain ⟨b, _, hb⟩ := Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp hprod0)
    have heq : (σ ⟨x.1, (le_sup_right : E ≤ L ⊔ E) x.2⟩).1 = b.1 :=
      sub_eq_zero.mp (by simpa [Function.comp] using hb)
    exact heq ▸ b.2
  let res : (LE ≃ₐ[L] LE) →* (EE ≃ₐ[E₀] EE) :=
    { toFun := fun σ ↦
        { toFun := fun x ↦ ⟨(σ ⟨x.1, (le_sup_right : E ≤ L ⊔ E) x.2⟩).1, hpres σ x⟩
          invFun := fun x ↦ ⟨(σ.symm ⟨x.1, (le_sup_right : E ≤ L ⊔ E) x.2⟩).1, hpres σ.symm x⟩
          left_inv := fun x ↦ Subtype.ext (congrArg (fun z : LE ↦ z.1)
            (σ.symm_apply_apply ⟨x.1, (le_sup_right : E ≤ L ⊔ E) x.2⟩))
          right_inv := fun x ↦ Subtype.ext (congrArg (fun z : LE ↦ z.1)
            (σ.apply_symm_apply ⟨x.1, (le_sup_right : E ≤ L ⊔ E) x.2⟩))
          map_mul' := fun x y ↦ Subtype.ext (congrArg (fun z : LE ↦ z.1)
            (map_mul σ ⟨x.1, (le_sup_right : E ≤ L ⊔ E) x.2⟩
              ⟨y.1, (le_sup_right : E ≤ L ⊔ E) y.2⟩))
          map_add' := fun x y ↦ Subtype.ext (congrArg (fun z : LE ↦ z.1)
            (map_add σ ⟨x.1, (le_sup_right : E ≤ L ⊔ E) x.2⟩
              ⟨y.1, (le_sup_right : E ≤ L ⊔ E) y.2⟩))
          commutes' := fun c ↦ Subtype.ext (congrArg (fun z : LE ↦ z.1)
            (σ.commutes ⟨c.1, c.2.1⟩)) }
      map_one' := by ext x; rfl
      map_mul' := fun σ τ ↦ by ext x; rfl }
  have hres_inj : Function.Injective res := by
    intro σ τ hστ
    let F : IntermediateField K Ω :=
      ((IntermediateField.fixedField (Subgroup.zpowers (τ⁻¹ * σ))).restrictScalars K).map
        (LE.val.restrictScalars K)
    have hfix : L ⊔ E ≤ F := by
      refine sup_le ?_ ?_
      · intro x hx
        refine ⟨⟨x, (le_sup_left : L ≤ L ⊔ E) hx⟩, ?_, rfl⟩
        intro ⟨g, hg⟩
        obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp hg
        exact ((τ⁻¹ * σ) ^ n).commutes ⟨x, hx⟩
      · intro x hx
        refine ⟨⟨x, (le_sup_right : E ≤ L ⊔ E) hx⟩, ?_, rfl⟩
        have h1 : (τ⁻¹ * σ) ⟨x, (le_sup_right : E ≤ L ⊔ E) hx⟩ =
            ⟨x, (le_sup_right : E ≤ L ⊔ E) hx⟩ := by
          have h2 := congrArg (fun f : EE ≃ₐ[E₀] EE ↦ (f ⟨x, hx⟩).1) hστ
          change (σ ⟨x, _⟩).1 = (τ ⟨x, _⟩).1 at h2
          apply Subtype.ext
          change (τ.symm (σ ⟨x, _⟩)).1 = x
          rw [show σ ⟨x, _⟩ = τ ⟨x, _⟩ from Subtype.ext h2, τ.symm_apply_apply]
        intro ⟨g, hg⟩
        obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp hg
        change ((τ⁻¹ * σ) ^ n) ⟨x, (le_sup_right : E ≤ L ⊔ E) hx⟩ =
          ⟨x, (le_sup_right : E ≤ L ⊔ E) hx⟩
        clear hg
        induction n using Int.induction_on with
        | zero => simp
        | succ k ih => rw [zpow_add_one, AlgEquiv.mul_apply, h1, ih]
        | pred k ih =>
          rw [zpow_sub_one, AlgEquiv.mul_apply]
          have h1' : (τ⁻¹ * σ)⁻¹ ⟨x, (le_sup_right : E ≤ L ⊔ E) hx⟩ =
              ⟨x, (le_sup_right : E ≤ L ⊔ E) hx⟩ := by
            have h2 := congrArg (fun z ↦ (τ⁻¹ * σ)⁻¹ z) h1
            rw [← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply] at h2
            exact h2.symm
          rw [h1', ih]
    ext x
    obtain ⟨y, hy, hyx⟩ := hfix x.2
    have hxy : y = x := Subtype.ext hyx
    subst hxy
    have h1 : (τ⁻¹ * σ) y = y := hy ⟨τ⁻¹ * σ, Subgroup.mem_zpowers _⟩
    change τ.symm (σ y) = y at h1
    have h2 := congrArg τ h1
    rw [τ.apply_symm_apply] at h2
    exact congrArg Subtype.val h2
  have hres_surj : Function.Surjective res := by
    rw [← MonoidHom.range_eq_top]
    refine eq_top_of_fixedField_eq_bot res.range ?_
    rw [eq_bot_iff]
    intro x hx
    have hfixL : ∀ σ : LE ≃ₐ[L] LE, σ ⟨x.1, (le_sup_right : E ≤ L ⊔ E) x.2⟩ =
        ⟨x.1, (le_sup_right : E ≤ L ⊔ E) x.2⟩ := by
      intro σ
      have h1 : res σ x = x := hx ⟨res σ, ⟨σ, rfl⟩⟩
      exact Subtype.ext (congrArg (fun z : EE ↦ z.1) h1)
    have hxL : (⟨x.1, (le_sup_right : E ≤ L ⊔ E) x.2⟩ : LE) ∈
        (⊥ : IntermediateField L LE) := by
      rw [← IsGalois.fixedField_top (F := L) (E := LE)]
      intro ⟨σ, _⟩
      exact hfixL σ
    obtain ⟨l, hl⟩ := IntermediateField.mem_bot.mp hxL
    exact IntermediateField.mem_bot.mpr ⟨⟨x.1, ⟨(congrArg Subtype.val hl) ▸ l.2, x.2⟩⟩, rfl⟩
  let eGal : (LE ≃ₐ[L] LE) ≃* (EE ≃ₐ[E₀] EE) := MulEquiv.ofBijective res ⟨hres_inj, hres_surj⟩
  rw [← IsGalois.card_aut_eq_finrank L LE, ← IsGalois.card_aut_eq_finrank E₀ EE]
  exact Nat.card_congr eGal.toEquiv

private theorem map_eq_self_of_normal {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω]
    (E : IntermediateField K Ω) [Normal K E] (σ : Ω ≃ₐ[K] Ω) :
    E.map σ.toAlgHom = E := by
  ext y
  rw [IntermediateField.mem_map]
  constructor
  · rintro ⟨x, hx, rfl⟩
    have h := AlgEquiv.restrictNormal_commutes σ E ⟨x, hx⟩
    exact h ▸ (σ.restrictNormal E ⟨x, hx⟩).2
  · intro hy
    refine ⟨σ.symm y, ?_, σ.apply_symm_apply y⟩
    have h := AlgEquiv.restrictNormal_commutes σ.symm E ⟨y, hy⟩
    exact h ▸ (σ.symm.restrictNormal E ⟨y, hy⟩).2

/-- For a henselian field `K` and a normal intermediate field `N` of `AlgebraicClosure K / K`,
both `N ⊓ K^i` and `N ⊓ K^r` are Galois over `K`. -/
private theorem isGalois_inf_of_isGalois {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω]
    [Normal K Ω] (N E : IntermediateField K Ω) [Normal K N] [IsGalois K E] :
    IsGalois K (N ⊓ E : IntermediateField K Ω) := by
  have hsep : Algebra.IsSeparable K (N ⊓ E : IntermediateField K Ω) := by
    refine ⟨fun x ↦ ?_⟩
    have h1 := Algebra.IsSeparable.isSeparable K (⟨x.1, x.2.2⟩ : E)
    have hmin : minpoly K x = minpoly K (⟨x.1, x.2.2⟩ : E) := by
      rw [← minpoly.algHom_eq (N ⊓ E).val Subtype.val_injective]
      exact minpoly.algHom_eq E.val Subtype.val_injective ⟨x.1, x.2.2⟩
    rwa [IsSeparable, hmin]
  have hnorm : Normal K (N ⊓ E : IntermediateField K Ω) := by
    refine ⟨fun x ↦ ?_⟩
    have hmin_eq : minpoly K x = minpoly K (x.1 : Ω) :=
      (minpoly.algHom_eq (N ⊓ E).val Subtype.val_injective x).symm
    have hsplits : ((minpoly K x).map (algebraMap K Ω)).Splits := by
      rw [hmin_eq]; exact Normal.splits ‹Normal K Ω› x.1
    rw [Polynomial.splits_iff_exists_multiset] at hsplits ⊢
    obtain ⟨s, hs⟩ := hsplits
    have hs_mem : ∀ y ∈ s, y ∈ N ⊓ E := by
      intro y hy
      have hy_aeval : Polynomial.aeval y (minpoly K (x.1 : Ω)) = 0 := by
        rw [← hmin_eq, Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, hs,
          Polynomial.eval_mul, Polynomial.eval_multiset_prod, Multiset.map_map]
        have h0 : (0 : Ω) ∈ s.map (Polynomial.eval y ∘ fun r ↦ Polynomial.X - Polynomial.C r) :=
          Multiset.mem_map.mpr ⟨y, hy, by simp⟩
        rw [Multiset.prod_eq_zero h0, mul_zero]
      obtain ⟨σ, hσ⟩ := minpoly.exists_algEquiv_of_root'
        (Algebra.IsAlgebraic.isAlgebraic (R := K) (x.1 : Ω)) hy_aeval
      constructor
      · have : y ∈ N.map σ.toAlgHom := (IntermediateField.mem_map _).mpr ⟨x.1, x.2.1, hσ⟩
        rwa [map_eq_self_of_normal N σ] at this
      · have : y ∈ E.map σ.toAlgHom := (IntermediateField.mem_map _).mpr ⟨x.1, x.2.2, hσ⟩
        rwa [map_eq_self_of_normal E σ] at this
    let sNE : Multiset (N ⊓ E : IntermediateField K Ω) :=
      s.pmap (fun y hy ↦ ⟨y, hs_mem y hy⟩) (fun _ h ↦ h)
    refine ⟨sNE, ?_⟩
    apply Polynomial.map_injective (algebraMap (N ⊓ E : IntermediateField K Ω) Ω)
      Subtype.val_injective
    rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq K _ Ω, hs, Polynomial.map_mul,
      Polynomial.map_C, Polynomial.map_multiset_prod, Multiset.map_map]
    congr 1
    · congr 1
      simp [Polynomial.leadingCoeff_map_of_injective (algebraMap K _).injective]
    · congr 1
      symm
      dsimp only [sNE]
      rw [Multiset.map_pmap]
      simp only [Function.comp_apply, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
      exact Multiset.pmap_eq_map (p := (· ∈ s)) (fun r ↦ Polynomial.X - Polynomial.C r) s
        (fun _ h ↦ h)
  exact ⟨⟩

/-- If `E` is Galois over `K` inside `Ω` and `L` is any intermediate field of `Ω / K`, then
`L ⊔ E` is Galois over `L`. -/
private theorem isGalois_sup_of_isGalois {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω]
    [Normal K Ω] (L E : IntermediateField K Ω) [IsGalois K E] :
    IsGalois L (IntermediateField.extendScalars (le_sup_left : L ≤ L ⊔ E)) := by
  let LE := IntermediateField.extendScalars (le_sup_left : L ≤ L ⊔ E)
  have hsep : Algebra.IsSeparable L LE := by
    have hle : L ⊔ E ≤ (separableClosure L Ω).restrictScalars K := by
      refine sup_le (fun x hx ↦ ?_) (fun x hx ↦ ?_)
      · exact (separableClosure L Ω).algebraMap_mem ⟨x, hx⟩
      · have hxK : IsSeparable K x := by
          have := Algebra.IsSeparable.isSeparable K (⟨x, hx⟩ : E)
          rwa [IsSeparable, ← minpoly.algHom_eq E.val Subtype.val_injective] at this
        exact IsSeparable.tower_top L hxK
    refine ⟨fun x ↦ ?_⟩
    have := mem_separableClosure_iff.mp (hle x.2)
    rwa [IsSeparable, ← minpoly.algHom_eq LE.val Subtype.val_injective]
  have hnorm : Normal L LE := by
    refine ⟨fun x ↦ ?_⟩
    have hmin_eq : minpoly L x = minpoly L (x.1 : Ω) :=
      (minpoly.algHom_eq LE.val Subtype.val_injective x).symm
    have hsplits : ((minpoly L x).map (algebraMap L Ω)).Splits := by
      rw [hmin_eq]; exact Normal.splits (Normal.tower_top_of_normal K L Ω) x.1
    rw [Polynomial.splits_iff_exists_multiset] at hsplits ⊢
    obtain ⟨s, hs⟩ := hsplits
    have hs_mem : ∀ y ∈ s, y ∈ LE := by
      intro y hy
      have hy_aeval : Polynomial.aeval y (minpoly L (x.1 : Ω)) = 0 := by
        rw [← hmin_eq, Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, hs,
          Polynomial.eval_mul, Polynomial.eval_multiset_prod, Multiset.map_map]
        have h0 : (0 : Ω) ∈ s.map (Polynomial.eval y ∘ fun r ↦ Polynomial.X - Polynomial.C r) :=
          Multiset.mem_map.mpr ⟨y, hy, by simp⟩
        rw [Multiset.prod_eq_zero h0, mul_zero]
      obtain ⟨σ, hσ⟩ := minpoly.exists_algEquiv_of_root'
        (Algebra.IsAlgebraic.isAlgebraic (R := L) (x.1 : Ω)) hy_aeval
      have hstab : (L ⊔ E).map (σ.restrictScalars K).toAlgHom = L ⊔ E := by
        rw [IntermediateField.map_sup]
        congr 1
        · ext z
          simp only [IntermediateField.mem_map, AlgEquiv.coe_toAlgHom,
            AlgEquiv.restrictScalars_apply]
          exact ⟨fun ⟨a, ha, hza⟩ ↦ hza ▸ (σ.commutes ⟨a, ha⟩).symm ▸ ha,
            fun hz ↦ ⟨z, hz, σ.commutes ⟨z, hz⟩⟩⟩
        · exact map_eq_self_of_normal E (σ.restrictScalars K)
      have hmem : y ∈ (L ⊔ E).map (σ.restrictScalars K).toAlgHom :=
        (IntermediateField.mem_map _).mpr ⟨x.1, x.2, hσ⟩
      rwa [hstab] at hmem
    let sLE : Multiset LE := s.pmap (fun y hy ↦ ⟨y, hs_mem y hy⟩) (fun _ h ↦ h)
    refine ⟨sLE, ?_⟩
    apply Polynomial.map_injective (algebraMap LE Ω) Subtype.val_injective
    rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq L LE Ω, hs, Polynomial.map_mul,
      Polynomial.map_C, Polynomial.map_multiset_prod, Multiset.map_map]
    congr 1
    · congr 1
      simp [Polynomial.leadingCoeff_map_of_injective (algebraMap L LE).injective]
    · congr 1
      symm
      dsimp only [sLE]
      rw [Multiset.map_pmap]
      simp only [Function.comp_apply, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
      exact Multiset.pmap_eq_map (p := (· ∈ s)) (fun r ↦ Polynomial.X - Polynomial.C r) s
        (fun _ h ↦ h)
  exact ⟨⟩

/-- A purely inseparable extension `E / F` has `Field.finSepDegree F E = 1`. -/
private theorem finSepDegree_eq_one_of_isPurelyInseparable (F E : Type*) [Field F] [Field E]
    [Algebra F E] [IsPurelyInseparable F E] : Field.finSepDegree F E = 1 := by
  have : Nonempty (Field.Emb F E) := ⟨IsAlgClosed.lift⟩
  have : Subsingleton (Field.Emb F E) := by
    refine ⟨fun f g ↦ ?_⟩
    ext x
    let p := ringExpChar F
    obtain ⟨n, a, ha⟩ := IsPurelyInseparable.pow_mem F p x
    have h1 : (f x) ^ (p ^ n) = (g x) ^ (p ^ n) := by
      rw [← map_pow, ← map_pow, ← ha, f.commutes, g.commutes]
    have : ExpChar (AlgebraicClosure E) p :=
      expChar_of_injective_ringHom
        ((algebraMap E (AlgebraicClosure E)).comp (algebraMap F E)).injective p
    have hsub : (f x - g x) ^ (p ^ n) = 0 := by
      rw [sub_pow_expChar_pow, h1, sub_self]
    exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero hsub)
  exact Nat.card_unique

/-- A valuation-preserving `K`-algebra equivalence `A ≃ₐ[K] B` induces a `𝓀[K]`-algebra
equivalence `𝓀[A] ≃ₐ[𝓀[K]] 𝓀[B]` on residue fields. -/
private noncomputable def residueFieldAlgEquivOfVal {K A B : Type*} [Field K] [Field A] [Field B]
    [Algebra K A] [Algebra K B] [ValuativeRel K] [ValuativeRel A] [ValuativeRel B]
    [ValuativeExtension K A] [ValuativeExtension K B] (e : A ≃ₐ[K] B)
    (he : ∀ x y : A, e x ≤ᵥ e y ↔ x ≤ᵥ y) : 𝓀[A] ≃ₐ[𝓀[K]] 𝓀[B] := by
  let eInt : 𝒪[A] ≃+* 𝒪[B] :=
    { toFun := fun x ↦ ⟨e x.1, by
        have hx : ValuativeRel.valuation A x.1 ≤ 1 := x.2
        change ValuativeRel.valuation B (e x.1) ≤ 1
        rw [← map_one (ValuativeRel.valuation B), ← (ValuativeRel.valuation B).vle_iff_le,
          ← map_one e, he]
        rwa [← map_one (ValuativeRel.valuation A), ← (ValuativeRel.valuation A).vle_iff_le] at hx⟩
      invFun := fun y ↦ ⟨e.symm y.1, by
        have hy : ValuativeRel.valuation B y.1 ≤ 1 := y.2
        change ValuativeRel.valuation A (e.symm y.1) ≤ 1
        rw [← map_one (ValuativeRel.valuation A), ← (ValuativeRel.valuation A).vle_iff_le,
          ← he, map_one, e.apply_symm_apply]
        rwa [← map_one (ValuativeRel.valuation B), ← (ValuativeRel.valuation B).vle_iff_le] at hy⟩
      left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext (e.apply_symm_apply y.1)
      map_mul' := fun x y ↦ Subtype.ext (map_mul e x.1 y.1)
      map_add' := fun x y ↦ Subtype.ext (map_add e x.1 y.1) }
  let eRes : 𝓀[A] ≃+* 𝓀[B] := IsLocalRing.ResidueField.mapEquiv eInt
  exact
    { eRes with
      commutes' := fun z ↦ by
        obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective z
        change IsLocalRing.residue 𝒪[B] ⟨e (algebraMap K A a.1), _⟩ =
          IsLocalRing.residue 𝒪[B] ⟨algebraMap K B a.1, _⟩
        congr 1; apply Subtype.ext; exact e.commutes a.1 }

/-- When `decompositionField F (L := Ω) = ⊥`, any finite normal intermediate field `E ≤ inertiaField F`
satisfies `[E : F] = inertiaDeg F E` (from **Kuhlmann, Theorem 7.13**). -/
private theorem finrank_eq_inertiaDeg_of_finite_normal_le_inertiaField_bot
    {F Ω : Type*} [Field F] [Field Ω] [Algebra F Ω] [Normal F Ω]
    [ValuativeRel F] [ValuativeRel Ω] [ValuativeExtension F Ω]
    (hZ : ValuativeRel.decompositionField F (L := Ω) = ⊥)
    (E : IntermediateField F Ω) (hET : E ≤ ValuativeRel.inertiaField F (L := Ω))
    [FiniteDimensional F E] [Normal F E] :
    letI := ValuativeRel.comap (algebraMap E Ω)
    haveI : ValuativeExtension F E := valuativeExtension_of_intermediateField E
    Module.finrank F E = inertiaDeg F E := by
  let botF : IntermediateField F Ω := ⊥
  have hbot : botF ≤ E := bot_le
  let E_bot := IntermediateField.extendScalars hbot
  let eE : E ≃ₐ[F] E_bot :=
    { toFun := fun x ↦ ⟨x.1, x.2⟩, invFun := fun x ↦ ⟨x.1, x.2⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl, map_add' := fun _ _ ↦ rfl, commutes' := fun _ ↦ rfl }
  have hfin_bot : FiniteDimensional botF E_bot := by
    have : FiniteDimensional F E_bot := eE.toLinearEquiv.finiteDimensional
    exact Module.Finite.of_restrictScalars_finite F botF E_bot
  have hnorm_bot : Normal botF E_bot := by
    have : Normal F E_bot := Normal.of_algEquiv eE
    exact Normal.tower_top_of_normal F botF E_bot
  have h1 := finrank_eq_inertiaDeg_of_finite_normal_le_inertiaField
    (K := F) (L := Ω) (hZ ▸ le_rfl) hbot hET
  let := ValuativeRel.comap (algebraMap E Ω)
  let := ValuativeRel.comap (algebraMap botF Ω)
  let := ValuativeRel.comap (algebraMap E_bot Ω)
  have hFE : ValuativeExtension F E := valuativeExtension_of_intermediateField E
  have hFbot : ValuativeExtension F botF := valuativeExtension_of_intermediateField botF
  have hbotE : ValuativeExtension botF E_bot := valuativeExtension_extendScalars hbot
  have hFEbot : ValuativeExtension F E_bot := ValuativeExtension.comp (K := F) (F := botF) (L := E_bot)
  have hfin_Fbot : Module.finrank F botF = 1 := IntermediateField.finrank_bot
  have hf_Fbot : inertiaDeg F botF = 1 := by
    rw [ValuativeExtension.inertiaDeg]
    have hsurj : Function.Surjective (algebraMap 𝓀[F] 𝓀[botF]) := by
      intro α
      obtain ⟨⟨⟨x, hx⟩, hmem⟩, rfl⟩ := IsLocalRing.residue_surjective α
      obtain ⟨a, ha⟩ := IntermediateField.mem_bot.mp hx
      refine ⟨IsLocalRing.residue 𝒪[F] ⟨a, ?_⟩, ?_⟩
      · have ha' : ValuativeRel.valuation botF ⟨x, hx⟩ ≤ 1 := hmem
        change ValuativeRel.valuation F a ≤ 1
        rw [← map_one (ValuativeRel.valuation F), ← (ValuativeRel.valuation F).vle_iff_le]
        rw [← map_one (ValuativeRel.valuation botF), ← (ValuativeRel.valuation botF).vle_iff_le]
          at ha'
        rw [ValuativeRel.comap_vle_iff] at ha'
        rw [← ValuativeExtension.vle_iff_vle (A := F) (B := Ω), map_one]
        simpa [ha] using ha'
      · change IsLocalRing.residue 𝒪[botF] ⟨algebraMap F botF a, _⟩ =
          IsLocalRing.residue 𝒪[botF] ⟨⟨x, hx⟩, hmem⟩
        congr 1; apply Subtype.ext; exact Subtype.ext ha
    exact (LinearEquiv.ofBijective (Algebra.linearMap 𝓀[F] 𝓀[botF])
      ⟨(algebraMap 𝓀[F] 𝓀[botF]).injective, hsurj⟩).symm.finrank_eq.trans
      (Module.finrank_self 𝓀[F])
  have hfin_eq : Module.finrank F E = Module.finrank botF E_bot := by
    have hm := Module.finrank_mul_finrank F botF E_bot
    rw [hfin_Fbot, one_mul] at hm
    exact eE.toLinearEquiv.finrank_eq.trans hm.symm
  have hf_eq : inertiaDeg F E = inertiaDeg botF E_bot := by
    have hm := inertiaDeg_mul_inertiaDeg (K := F) (F := botF) (L := E_bot)
    rw [hf_Fbot, one_mul] at hm
    let eRes := residueFieldAlgEquivOfVal eE fun _ _ ↦ by
      rw [ValuativeRel.comap_vle_iff, ValuativeRel.comap_vle_iff]; rfl
    rw [ValuativeExtension.inertiaDeg, eRes.toLinearEquiv.finrank_eq,
      ← ValuativeExtension.inertiaDeg, ← hm]
  rw [hfin_eq, hf_eq, h1]

end Helpers

section Lemma732

variable {K : Type u} [Field K] [ValuativeRel K] [ValuativeRel.IsHenselian K]

/-- **Kuhlmann, Lemma 7.32(a)** (`v(L ∩ K^i) = vK`): for any algebraic intermediate extension `L`
of `AlgebraicClosure K / K`, the value-group map `vK → v(L ∩ K^i)` is surjective. -/
theorem mapValueGroupWithZero_inf_absoluteInertiaField_surjective
    (L : IntermediateField K (AlgebraicClosure K)) :
    letI := ValuativeRel.absoluteValuativeRel K
    haveI : ValuativeExtension K (AlgebraicClosure K) := ValuativeRel.absoluteValuativeExtension K
    letI := ValuativeRel.comap (algebraMap (L ⊓ ValuativeRel.absoluteInertiaField K :
      IntermediateField K (AlgebraicClosure K)) (AlgebraicClosure K))
    haveI : ValuativeExtension K (L ⊓ ValuativeRel.absoluteInertiaField K :
        IntermediateField K (AlgebraicClosure K)) :=
      valuativeExtension_of_intermediateField _
    Function.Surjective (mapValueGroupWithZero K
      (L ⊓ ValuativeRel.absoluteInertiaField K : IntermediateField K (AlgebraicClosure K))) := by
  let := ValuativeRel.absoluteValuativeRel K
  have := ValuativeRel.absoluteValuativeExtension K
  let T₀ : IntermediateField K (AlgebraicClosure K) := L ⊓ ValuativeRel.absoluteInertiaField K
  let := ValuativeRel.comap (algebraMap T₀ (AlgebraicClosure K))
  let := ValuativeRel.absoluteInertiaFieldValuativeRel K
  have hKT₀ : ValuativeExtension K T₀ := valuativeExtension_of_intermediateField T₀
  have hKKi : ValuativeExtension K (ValuativeRel.absoluteInertiaField K) :=
    valuativeExtension_of_intermediateField _
  let : Algebra T₀ (ValuativeRel.absoluteInertiaField K) :=
    RingHom.toAlgebra (IntermediateField.inclusion
      (inf_le_right : T₀ ≤ ValuativeRel.absoluteInertiaField K)).toRingHom
  have : IsScalarTower K T₀ (ValuativeRel.absoluteInertiaField K) :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have hT₀Ki : ValuativeExtension T₀ (ValuativeRel.absoluteInertiaField K) :=
    ⟨fun _ _ ↦ by rw [ValuativeRel.comap_vle_iff, ValuativeRel.comap_vle_iff]; rfl⟩
  intro γ
  obtain ⟨δ, hδ⟩ := mapValueGroupWithZero_absoluteInertiaField_surjective K
    (mapValueGroupWithZero T₀ (ValuativeRel.absoluteInertiaField K) γ)
  refine ⟨δ, (mapValueGroupWithZero_strictMono
    (A := T₀) (B := ValuativeRel.absoluteInertiaField K)).injective ?_⟩
  rw [← hδ]
  exact congrArg (fun f : _ →*₀ _ ↦ f δ)
    (mapValueGroupWithZero_comp (K := K) (F := T₀) (L := ValuativeRel.absoluteInertiaField K))

set_option maxHeartbeats 800000 in
/-- **Kuhlmann, Lemma 7.32(a)** (`𝓀[L] / 𝓀[L ∩ K^i]` is purely inseparable, finite case):
for a finite extension `L` of a henselian field `K` inside `AlgebraicClosure K`, the residue field
`𝓀[L]` is purely inseparable over `𝓀[L ∩ K^i]`. -/
theorem isPurelyInseparable_residueField_over_inf_absoluteInertiaField
    (L : IntermediateField K (AlgebraicClosure K)) [FiniteDimensional K L] :
    letI := ValuativeRel.absoluteValuativeRel K
    letI := ValuativeRel.comap (algebraMap (L ⊓ ValuativeRel.absoluteInertiaField K :
      IntermediateField K (AlgebraicClosure K)) (AlgebraicClosure K))
    letI := ValuativeRel.comap (algebraMap (IntermediateField.extendScalars
      (inf_le_left : L ⊓ ValuativeRel.absoluteInertiaField K ≤ L)) (AlgebraicClosure K))
    haveI : ValuativeExtension (L ⊓ ValuativeRel.absoluteInertiaField K :
        IntermediateField K (AlgebraicClosure K))
      (IntermediateField.extendScalars
        (inf_le_left : L ⊓ ValuativeRel.absoluteInertiaField K ≤ L)) :=
      valuativeExtension_extendScalars
        (inf_le_left : L ⊓ ValuativeRel.absoluteInertiaField K ≤ L)
    IsPurelyInseparable 𝓀[(L ⊓ ValuativeRel.absoluteInertiaField K :
        IntermediateField K (AlgebraicClosure K))]
      𝓀[IntermediateField.extendScalars
        (inf_le_left : L ⊓ ValuativeRel.absoluteInertiaField K ≤ L)] := by
  let := ValuativeRel.absoluteValuativeRel K
  have := ValuativeRel.absoluteValuativeExtension K
  let Ki := ValuativeRel.absoluteInertiaField K
  let T₀ : IntermediateField K (AlgebraicClosure K) := L ⊓ Ki
  let N : IntermediateField K (AlgebraicClosure K) :=
    IntermediateField.normalClosure K L (AlgebraicClosure K)
  have hLN : L ≤ N := IntermediateField.le_normalClosure L
  let T : IntermediateField K (AlgebraicClosure K) := N ⊓ Ki
  have hT₀T : T₀ ≤ T := inf_le_inf_right Ki hLN
  have hT₀L : T₀ ≤ L := inf_le_left
  have hLT : L ⊓ T = T₀ := by
    dsimp only [T, T₀]
    rw [← inf_assoc, inf_eq_left.mpr hLN]
  have hfinN : FiniteDimensional K N := inferInstance
  have hfinT : FiniteDimensional K T :=
    FiniteDimensional.of_injective (IntermediateField.inclusion (inf_le_left : T ≤ N)).toLinearMap
      (IntermediateField.inclusion (inf_le_left : T ≤ N)).injective
  have hgalT : IsGalois K T := isGalois_inf_of_isGalois N Ki
  let LT : IntermediateField K (AlgebraicClosure K) := L ⊔ T
  have hLTN : LT ≤ N := sup_le hLN inf_le_left
  let LT_L := IntermediateField.extendScalars (le_sup_left : L ≤ LT)
  have hfin_LT_L : FiniteDimensional L LT_L := by
    have hfinLT : FiniteDimensional K LT :=
      FiniteDimensional.of_injective (IntermediateField.inclusion hLTN).toLinearMap
        (IntermediateField.inclusion hLTN).injective
    let : Algebra L LT := RingHom.toAlgebra (IntermediateField.inclusion (le_sup_left : L ≤ LT)).toRingHom
    have : IsScalarTower K L LT := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    have : FiniteDimensional L LT := Module.Finite.of_restrictScalars_finite K L LT
    let e : LT ≃ₐ[L] LT_L :=
      { toFun := fun x ↦ ⟨x.1, x.2⟩, invFun := fun x ↦ ⟨x.1, x.2⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
        map_mul' := fun _ _ ↦ rfl, map_add' := fun _ _ ↦ rfl, commutes' := fun _ ↦ rfl }
    exact e.toLinearEquiv.finiteDimensional
  have hgal_LT_L : IsGalois L LT_L := isGalois_sup_of_isGalois L T
  have hfinT₀ : FiniteDimensional K T₀ :=
    FiniteDimensional.of_injective (IntermediateField.inclusion hT₀L).toLinearMap
      (IntermediateField.inclusion hT₀L).injective
  have hdiam : Module.finrank L LT_L =
      Module.finrank T₀ (IntermediateField.extendScalars hT₀T) := by
    have h1 := finrank_sup_eq_finrank_inf_of_isGalois L T
    let e0 : (L ⊓ T : IntermediateField K (AlgebraicClosure K)) ≃ₐ[K] T₀ :=
      IntermediateField.equivOfEq hLT
    have hfin_eq : Module.finrank (L ⊓ T : IntermediateField K (AlgebraicClosure K))
        (IntermediateField.extendScalars (inf_le_right : L ⊓ T ≤ T)) =
        Module.finrank T₀ (IntermediateField.extendScalars hT₀T) := by
      have : FiniteDimensional K (L ⊓ T : IntermediateField K (AlgebraicClosure K)) :=
        e0.symm.toLinearEquiv.finiteDimensional
      have hfin_T1 : FiniteDimensional (L ⊓ T : IntermediateField K (AlgebraicClosure K))
          (IntermediateField.extendScalars (inf_le_right : L ⊓ T ≤ T)) := by
        have : FiniteDimensional K (IntermediateField.extendScalars (inf_le_right : L ⊓ T ≤ T)) :=
          (show T ≃ₐ[K] IntermediateField.extendScalars (inf_le_right : L ⊓ T ≤ T) from
            { toFun := fun x ↦ ⟨x.1, x.2⟩, invFun := fun x ↦ ⟨x.1, x.2⟩
              left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
              map_mul' := fun _ _ ↦ rfl, map_add' := fun _ _ ↦ rfl,
              commutes' := fun _ ↦ rfl }).toLinearEquiv.finiteDimensional
        exact Module.Finite.of_restrictScalars_finite K _ _
      have hfin_T2 : FiniteDimensional T₀ (IntermediateField.extendScalars hT₀T) := by
        have : FiniteDimensional K (IntermediateField.extendScalars hT₀T) :=
          (show T ≃ₐ[K] IntermediateField.extendScalars hT₀T from
            { toFun := fun x ↦ ⟨x.1, x.2⟩, invFun := fun x ↦ ⟨x.1, x.2⟩
              left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
              map_mul' := fun _ _ ↦ rfl, map_add' := fun _ _ ↦ rfl,
              commutes' := fun _ ↦ rfl }).toLinearEquiv.finiteDimensional
        exact Module.Finite.of_restrictScalars_finite K _ _
      have hm1 := Module.finrank_mul_finrank K (L ⊓ T : IntermediateField K (AlgebraicClosure K))
        (IntermediateField.extendScalars (inf_le_right : L ⊓ T ≤ T))
      have hm2 := Module.finrank_mul_finrank K T₀ (IntermediateField.extendScalars hT₀T)
      have hT_eq1 : Module.finrank K
          (IntermediateField.extendScalars (inf_le_right : L ⊓ T ≤ T)) = Module.finrank K T :=
        (show IntermediateField.extendScalars (inf_le_right : L ⊓ T ≤ T) ≃ₐ[K] T from
          { toFun := fun x ↦ ⟨x.1, x.2⟩, invFun := fun x ↦ ⟨x.1, x.2⟩
            left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
            map_mul' := fun _ _ ↦ rfl, map_add' := fun _ _ ↦ rfl,
            commutes' := fun _ ↦ rfl }).toLinearEquiv.finrank_eq
      have hT_eq2 : Module.finrank K (IntermediateField.extendScalars hT₀T) = Module.finrank K T :=
        (show IntermediateField.extendScalars hT₀T ≃ₐ[K] T from
          { toFun := fun x ↦ ⟨x.1, x.2⟩, invFun := fun x ↦ ⟨x.1, x.2⟩
            left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
            map_mul' := fun _ _ ↦ rfl, map_add' := fun _ _ ↦ rfl,
            commutes' := fun _ ↦ rfl }).toLinearEquiv.finrank_eq
      have h0_eq : Module.finrank K (L ⊓ T : IntermediateField K (AlgebraicClosure K)) =
          Module.finrank K T₀ := e0.toLinearEquiv.finrank_eq
      rw [hT_eq1, h0_eq] at hm1
      rw [hT_eq2] at hm2
      exact Nat.eq_of_mul_eq_mul_left Module.finrank_pos (hm1.trans hm2.symm)
    exact h1.trans hfin_eq
  -- Set up valuative relations on T₀, L, T, LT, N
  let := ValuativeRel.comap (algebraMap T₀ (AlgebraicClosure K))
  let := ValuativeRel.comap (algebraMap L (AlgebraicClosure K))
  let := ValuativeRel.comap (algebraMap T (AlgebraicClosure K))
  let := ValuativeRel.comap (algebraMap LT (AlgebraicClosure K))
  let := ValuativeRel.comap (algebraMap N (AlgebraicClosure K))
  let L_T₀ := IntermediateField.extendScalars hT₀L
  let T_T₀ := IntermediateField.extendScalars hT₀T
  let := ValuativeRel.comap (algebraMap L_T₀ (AlgebraicClosure K))
  let := ValuativeRel.comap (algebraMap T_T₀ (AlgebraicClosure K))
  let := ValuativeRel.comap (algebraMap LT_L (AlgebraicClosure K))
  have hT₀_LT₀ : ValuativeExtension T₀ L_T₀ := valuativeExtension_extendScalars hT₀L
  have hT₀_TT₀ : ValuativeExtension T₀ T_T₀ := valuativeExtension_extendScalars hT₀T
  have hL_LTL : ValuativeExtension L LT_L := valuativeExtension_extendScalars le_sup_left
  -- Embed residue fields into 𝓀[LT]
  let : Algebra T₀ LT := RingHom.toAlgebra (IntermediateField.inclusion (hT₀L.trans le_sup_left)).toRingHom
  let : Algebra L_T₀ LT := RingHom.toAlgebra (IntermediateField.inclusion (le_sup_left : L ≤ LT)).toRingHom
  let : Algebra T_T₀ LT := RingHom.toAlgebra (IntermediateField.inclusion (le_sup_right : T ≤ LT)).toRingHom
  have : IsScalarTower T₀ L_T₀ LT := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower T₀ T_T₀ LT := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have hT₀_LT : ValuativeExtension T₀ LT := ⟨fun _ _ ↦ by rw [ValuativeRel.comap_vle_iff, ValuativeRel.comap_vle_iff]; rfl⟩
  have hLT₀_LT : ValuativeExtension L_T₀ LT := ⟨fun _ _ ↦ by rw [ValuativeRel.comap_vle_iff, ValuativeRel.comap_vle_iff]; rfl⟩
  have hTT₀_LT : ValuativeExtension T_T₀ LT := ⟨fun _ _ ↦ by rw [ValuativeRel.comap_vle_iff, ValuativeRel.comap_vle_iff]; rfl⟩
  -- 1. [T : T₀] = [𝓀[T] : 𝓀[T₀]] and 𝓀[T]/𝓀[T₀] is separable
  have hdeg_TT₀ : Module.finrank T₀ T_T₀ = inertiaDeg T₀ T_T₀ := by
    have hfin_TT₀ : FiniteDimensional T₀ T_T₀ := by
      let : Algebra T₀ T := RingHom.toAlgebra (IntermediateField.inclusion hT₀T).toRingHom
      have : IsScalarTower K T₀ T := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
      have : FiniteDimensional T₀ T := Module.Finite.of_restrictScalars_finite K T₀ T
      exact (show T ≃ₐ[T₀] T_T₀ from
        { toFun := fun x ↦ ⟨x.1, x.2⟩, invFun := fun x ↦ ⟨x.1, x.2⟩
          left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
          map_mul' := fun _ _ ↦ rfl, map_add' := fun _ _ ↦ rfl,
          commutes' := fun _ ↦ rfl }).toLinearEquiv.finiteDimensional
    have h1 := finrank_eq_ramificationIdx_mul_inertiaDeg_of_le_absoluteRamificationField
      hT₀T (inf_le_right.trans (ValuativeRel.absoluteInertiaField_le_absoluteRamificationField K))
    have he1 : ramificationIdx T₀ T_T₀ = 1 := by
      rw [ramificationIdx_eq_one_iff]
      intro γ
      have hKT₀ : ValuativeExtension K T₀ := valuativeExtension_of_intermediateField T₀
      have hKT : ValuativeExtension K T_T₀ := ValuativeExtension.comp (K := K) (F := T₀) (L := T_T₀)
      have hsurj : Function.Surjective (mapValueGroupWithZero K T_T₀) := by
        have := mapValueGroupWithZero_inf_absoluteInertiaField_surjective N
        exact this
      obtain ⟨δ, hδ⟩ := hsurj γ
      refine ⟨mapValueGroupWithZero K T₀ δ, ?_⟩
      rw [← hδ]
      exact congrArg (fun f : _ →*₀ _ ↦ f δ) (mapValueGroupWithZero_comp (K := K) (F := T₀) (L := T_T₀))
    rw [he1, one_mul] at h1
    exact h1
  have hsep_res_TT₀ : Algebra.IsSeparable 𝓀[T₀] 𝓀[T_T₀] := by
    let := ValuativeRel.absoluteInertiaFieldValuativeRel K
    have hKKi : ValuativeExtension K Ki := valuativeExtension_of_intermediateField Ki
    have hsep_Ki : Algebra.IsSeparable 𝓀[K] 𝓀[Ki] :=
      isSeparable_residueField_inertiaField (K := K) (L := AlgebraicClosure K)
    let : Algebra T_T₀ Ki := RingHom.toAlgebra (IntermediateField.inclusion (inf_le_right : T ≤ Ki)).toRingHom
    have : IsScalarTower K T_T₀ Ki := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    have hKT₀ : ValuativeExtension K T₀ := valuativeExtension_of_intermediateField T₀
    have hKT_T₀ : ValuativeExtension K T_T₀ :=
      ValuativeExtension.comp (K := K) (F := T₀) (L := T_T₀)
    have hT_Ki : ValuativeExtension T_T₀ Ki :=
      ⟨fun _ _ ↦ by rw [ValuativeRel.comap_vle_iff, ValuativeRel.comap_vle_iff]; rfl⟩
    have hsep_KTT₀ : Algebra.IsSeparable 𝓀[K] 𝓀[T_T₀] := by
      refine ⟨fun x ↦ ?_⟩
      have hx := hsep_Ki.isSeparable 𝓀[K] (IsScalarTower.toAlgHom 𝓀[K] 𝓀[T_T₀] 𝓀[Ki] x)
      rwa [IsSeparable, minpoly.algHom_eq (IsScalarTower.toAlgHom 𝓀[K] 𝓀[T_T₀] 𝓀[Ki])
        (IsScalarTower.toAlgHom 𝓀[K] 𝓀[T_T₀] 𝓀[Ki]).injective] at hx
    exact ⟨fun x ↦ IsSeparable.tower_top 𝓀[T₀] (hsep_KTT₀.isSeparable 𝓀[K] x)⟩
  -- 2. 𝓀[LT] / 𝓀[T_T₀] is purely inseparable (since LT ≤ N and 𝓀[N] / 𝓀[T] is purely inseparable)
  have hpi_res_LT_T : IsPurelyInseparable 𝓀[T_T₀] 𝓀[LT] := by
    have hKKi : ValuativeExtension K (AlgebraicClosure K) := ValuativeRel.absoluteValuativeExtension K
    have hTN : T ≤ N := inf_le_left
    let : Algebra T_T₀ N := RingHom.toAlgebra (IntermediateField.inclusion hTN).toRingHom
    let : Algebra LT N := RingHom.toAlgebra (IntermediateField.inclusion hLTN).toRingHom
    have : IsScalarTower T_T₀ LT N := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    have hT_N : ValuativeExtension T_T₀ N := ⟨fun _ _ ↦ by rw [ValuativeRel.comap_vle_iff, ValuativeRel.comap_vle_iff]; rfl⟩
    have hLT_N : ValuativeExtension LT N := ⟨fun _ _ ↦ by rw [ValuativeRel.comap_vle_iff, ValuativeRel.comap_vle_iff]; rfl⟩
    have hpi_TN : IsPurelyInseparable 𝓀[T_T₀] 𝓀[N] := by
      have hinf := ValuativeRel.absoluteInertiaField_inf_eq_lift N
      have hT_eq : T = IntermediateField.lift (ValuativeRel.inertiaField K (L := N)) := by
        rw [← hinf, inf_comm]
      have hKN : ValuativeExtension K N := valuativeExtension_of_intermediateField N
      have hpiN := isPurelyInseparable_residueField_inertiaField (K := K) (L := N)
      let eTN : ValuativeRel.inertiaField K (L := N) ≃ₐ[K] T_T₀ :=
        { toFun := fun x ↦ ⟨x.1.1, by
            change x.1.1 ∈ T
            rw [hT_eq]
            exact (IntermediateField.mem_lift x.1).mpr x.2⟩
          invFun := fun x ↦ ⟨⟨x.1, hTN x.2⟩, by
            have hx : x.1 ∈ IntermediateField.lift (ValuativeRel.inertiaField K (L := N)) :=
              hT_eq ▸ x.2
            exact (IntermediateField.mem_lift ⟨x.1, hTN x.2⟩).mp hx⟩
          left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
          map_mul' := fun _ _ ↦ rfl, map_add' := fun _ _ ↦ rfl, commutes' := fun _ ↦ rfl }
      let := ValuativeRel.comap (algebraMap (ValuativeRel.inertiaField K (L := N)) N)
      have : ValuativeExtension (ValuativeRel.inertiaField K (L := N)) N :=
        ValuativeExtension.of_comap _ N
      have hfin_TN : FiniteDimensional T_T₀ N := by
        have hfin_KT : FiniteDimensional K T_T₀ :=
          (show T ≃ₐ[K] T_T₀ from
            { toFun := fun x ↦ ⟨x.1, x.2⟩, invFun := fun x ↦ ⟨x.1, x.2⟩
              left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
              map_mul' := fun _ _ ↦ rfl, map_add' := fun _ _ ↦ rfl,
              commutes' := fun _ ↦ rfl }).toLinearEquiv.finiteDimensional
        have : IsScalarTower K T_T₀ N := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
        exact Module.Finite.of_restrictScalars_finite K T_T₀ N
      have : FiniteDimensional 𝓀[T_T₀] 𝓀[N] :=
        Module.finite_of_finrank_pos (inertiaDeg_pos (K := T_T₀) (L := N))
      rw [isPurelyInseparable_iff_pow_mem 𝓀[T_T₀] (ringExpChar 𝓀[T_T₀])]
      intro α
      obtain ⟨n, a, ha⟩ := IsPurelyInseparable.pow_mem
        𝓀[ValuativeRel.inertiaField K (L := N)] (ringExpChar 𝓀[ValuativeRel.inertiaField K (L := N)]) α
      have hchar : ringExpChar 𝓀[T_T₀] = ringExpChar 𝓀[ValuativeRel.inertiaField K (L := N)] := by
        have h1 : ExpChar 𝓀[N] (ringExpChar 𝓀[T_T₀]) :=
          expChar_of_injective_ringHom (algebraMap 𝓀[T_T₀] 𝓀[N]).injective _
        have h2 : ExpChar 𝓀[N] (ringExpChar 𝓀[ValuativeRel.inertiaField K (L := N)]) :=
          expChar_of_injective_ringHom
            (algebraMap 𝓀[ValuativeRel.inertiaField K (L := N)] 𝓀[N]).injective _
        exact (ringExpChar.eq 𝓀[N] _).symm.trans (ringExpChar.eq 𝓀[N] _)
      obtain ⟨u, rfl⟩ := IsLocalRing.residue_surjective a
      refine ⟨n, IsLocalRing.residue 𝒪[T_T₀] ⟨eTN u.1, ?_⟩, ?_⟩
      · change ValuativeRel.valuation T_T₀ (eTN u.1) ≤ 1
        have hu : ValuativeRel.valuation (ValuativeRel.inertiaField K (L := N)) u.1 ≤ 1 := u.2
        rw [← map_one (ValuativeRel.valuation T_T₀), ← (ValuativeRel.valuation T_T₀).vle_iff_le]
        rw [← map_one (ValuativeRel.valuation _), ← (ValuativeRel.valuation _).vle_iff_le] at hu
        rw [ValuativeRel.comap_vle_iff] at hu ⊢
        rw [ValuativeRel.comap_vle_iff] at hu
        exact hu
      · rw [hchar, ← ha]
        change IsLocalRing.residue 𝒪[N] ⟨(algebraMap T_T₀ N (eTN u.1)), _⟩ =
          IsLocalRing.residue 𝒪[N] ⟨(algebraMap (ValuativeRel.inertiaField K (L := N)) N u.1), _⟩
        congr 1
    have : IsScalarTower 𝓀[T_T₀] 𝓀[LT] 𝓀[N] :=
      IsScalarTower.of_algebraMap_eq fun z ↦ by
        obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective z
        change IsLocalRing.residue 𝒪[N] _ = IsLocalRing.residue 𝒪[N] _
        congr 1
    exact IsPurelyInseparable.tower_bot 𝓀[T_T₀] 𝓀[LT] 𝓀[N]
  -- 3. [LT : L] = [𝓀[LT] : 𝓀[L]] and 𝓀[LT] / 𝓀[L] is separable
  have hLT_le_Li : LT_L ≤ ValuativeRel.inertiaField L (L := AlgebraicClosure K) := by
    have hsup := ValuativeRel.inertiaField_algebraic_restrictScalars_eq_sup_absoluteInertiaField L
    intro x hx
    have hx' : x ∈ L ⊔ Ki := (sup_le_sup_left (inf_le_right : T ≤ Ki) L) hx
    rw [← hsup] at hx'
    exact hx'
  have hZL_bot : ValuativeRel.decompositionField L (L := AlgebraicClosure K) = ⊥ := by
    have hZ := ValuativeRel.decompositionField_intermediateField_restrictScalars
      (K := K) (L := AlgebraicClosure K) L
    have hZK : ValuativeRel.decompositionField K (L := AlgebraicClosure K) = ⊥ :=
      ValuativeRel.decompositionField_algebraicClosure_eq_bot K
    rw [hZK, sup_bot_eq] at hZ
    rw [eq_bot_iff]
    intro x hx
    have hxL : x ∈ L := by rw [← hZ]; exact hx
    exact IntermediateField.mem_bot.mpr ⟨⟨x, hxL⟩, rfl⟩
  have hdeg_LTL : Module.finrank L LT_L = inertiaDeg L LT_L := by
    have hL_bar : ValuativeExtension L (AlgebraicClosure K) := ValuativeExtension.of_comap L _
    exact finrank_eq_inertiaDeg_of_finite_normal_le_inertiaField_bot hZL_bot LT_L hLT_le_Li
  have hsep_res_LTL : Algebra.IsSeparable 𝓀[L] 𝓀[LT_L] := by
    have hL_bar : ValuativeExtension L (AlgebraicClosure K) := ValuativeExtension.of_comap L _
    let Li := ValuativeRel.inertiaField L (L := AlgebraicClosure K)
    let := ValuativeRel.comap (algebraMap Li (AlgebraicClosure K))
    have hLLi : ValuativeExtension L Li := valuativeExtension_of_intermediateField Li
    have hsep_Li : Algebra.IsSeparable 𝓀[L] 𝓀[Li] :=
      isSeparable_residueField_inertiaField (K := L) (L := AlgebraicClosure K)
    let : Algebra LT_L Li := RingHom.toAlgebra (IntermediateField.inclusion hLT_le_Li).toRingHom
    have : IsScalarTower L LT_L Li := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    have hLTL_Li : ValuativeExtension LT_L Li :=
      ⟨fun _ _ ↦ by rw [ValuativeRel.comap_vle_iff, ValuativeRel.comap_vle_iff]; rfl⟩
    refine ⟨fun x ↦ ?_⟩
    have hx := hsep_Li.isSeparable 𝓀[L] (IsScalarTower.toAlgHom 𝓀[L] 𝓀[LT_L] 𝓀[Li] x)
    rwa [IsSeparable, minpoly.algHom_eq (IsScalarTower.toAlgHom 𝓀[L] 𝓀[LT_L] 𝓀[Li])
      (IsScalarTower.toAlgHom 𝓀[L] 𝓀[LT_L] 𝓀[Li]).injective] at hx
  -- 4. Compare Field.finSepDegree 𝓀[T₀] 𝓀[LT] along the two paths T₀ ≤ T ≤ LT and T₀ ≤ L ≤ LT
  have hfin_T₀LT : FiniteDimensional T₀ LT := by
    have : IsScalarTower K T₀ LT := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    have hfinLT : FiniteDimensional K LT :=
      FiniteDimensional.of_injective (IntermediateField.inclusion hLTN).toLinearMap
        (IntermediateField.inclusion hLTN).injective
    exact Module.Finite.of_restrictScalars_finite K T₀ LT
  have hfin_T₀L : FiniteDimensional T₀ L_T₀ := by
    have : FiniteDimensional K L_T₀ :=
      (show L ≃ₐ[K] L_T₀ from
        { toFun := fun x ↦ ⟨x.1, x.2⟩, invFun := fun x ↦ ⟨x.1, x.2⟩
          left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
          map_mul' := fun _ _ ↦ rfl, map_add' := fun _ _ ↦ rfl,
          commutes' := fun _ ↦ rfl }).toLinearEquiv.finiteDimensional
    exact Module.Finite.of_restrictScalars_finite K T₀ L_T₀
  have hfin_T₀T : FiniteDimensional T₀ T_T₀ := by
    have : FiniteDimensional K T_T₀ :=
      (show T ≃ₐ[K] T_T₀ from
        { toFun := fun x ↦ ⟨x.1, x.2⟩, invFun := fun x ↦ ⟨x.1, x.2⟩
          left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
          map_mul' := fun _ _ ↦ rfl, map_add' := fun _ _ ↦ rfl,
          commutes' := fun _ ↦ rfl }).toLinearEquiv.finiteDimensional
    exact Module.Finite.of_restrictScalars_finite K T₀ T_T₀
  have hfin_res_LT : FiniteDimensional 𝓀[T₀] 𝓀[LT] :=
    Module.finite_of_finrank_pos (inertiaDeg_pos (K := T₀) (L := LT))
  have hfin_res_LT₀ : FiniteDimensional 𝓀[T₀] 𝓀[L_T₀] :=
    Module.finite_of_finrank_pos (inertiaDeg_pos (K := T₀) (L := L_T₀))
  have hfin_res_TT₀ : FiniteDimensional 𝓀[T₀] 𝓀[T_T₀] :=
    Module.finite_of_finrank_pos (inertiaDeg_pos (K := T₀) (L := T_T₀))
  have hsep_path1 : Field.finSepDegree 𝓀[T₀] 𝓀[LT] = Module.finrank T₀ T_T₀ := by
    have hmul := Field.finSepDegree_mul_finSepDegree_of_isAlgebraic 𝓀[T₀] 𝓀[T_T₀] 𝓀[LT]
    have h1 : Field.finSepDegree 𝓀[T₀] 𝓀[T_T₀] = Module.finrank 𝓀[T₀] 𝓀[T_T₀] :=
      Field.finSepDegree_eq_finrank_of_isSeparable 𝓀[T₀] 𝓀[T_T₀]
    have h2 : Field.finSepDegree 𝓀[T_T₀] 𝓀[LT] = 1 :=
      finSepDegree_eq_one_of_isPurelyInseparable 𝓀[T_T₀] 𝓀[LT]
    calc Field.finSepDegree 𝓀[T₀] 𝓀[LT]
        = Field.finSepDegree 𝓀[T₀] 𝓀[T_T₀] * Field.finSepDegree 𝓀[T_T₀] 𝓀[LT] := hmul.symm
      _ = Module.finrank 𝓀[T₀] 𝓀[T_T₀] * 1 := by rw [h1, h2]
      _ = Module.finrank T₀ T_T₀ := by rw [mul_one, ← ValuativeExtension.inertiaDeg, ← hdeg_TT₀]
  have hsep_path2 : Field.finSepDegree 𝓀[T₀] 𝓀[LT] =
      Field.finSepDegree 𝓀[T₀] 𝓀[L_T₀] * Module.finrank L LT_L := by
    have hmul := Field.finSepDegree_mul_finSepDegree_of_isAlgebraic 𝓀[T₀] 𝓀[L_T₀] 𝓀[LT]
    have hsep_LT₀_LT : Algebra.IsSeparable 𝓀[L_T₀] 𝓀[LT] := hsep_res_LTL
    have h2 : Field.finSepDegree 𝓀[L_T₀] 𝓀[LT] = Module.finrank 𝓀[L_T₀] 𝓀[LT] :=
      Field.finSepDegree_eq_finrank_of_isSeparable 𝓀[L_T₀] 𝓀[LT]
    calc Field.finSepDegree 𝓀[T₀] 𝓀[LT]
        = Field.finSepDegree 𝓀[T₀] 𝓀[L_T₀] * Field.finSepDegree 𝓀[L_T₀] 𝓀[LT] := hmul.symm
      _ = Field.finSepDegree 𝓀[T₀] 𝓀[L_T₀] * Module.finrank 𝓀[L_T₀] 𝓀[LT] := by rw [h2]
      _ = Field.finSepDegree 𝓀[T₀] 𝓀[L_T₀] * Module.finrank L LT_L := by
        rw [hdeg_LTL, ValuativeExtension.inertiaDeg]
  have hsep1 : Field.finSepDegree 𝓀[T₀] 𝓀[L_T₀] = 1 := by
    have heq : Field.finSepDegree 𝓀[T₀] 𝓀[L_T₀] * Module.finrank L LT_L =
        1 * Module.finrank L LT_L := by
      rw [one_mul, ← hsep_path2, hsep_path1, hdiam]
    exact Nat.eq_of_mul_eq_mul_right Module.finrank_pos heq
  have hsep_bot : separableClosure 𝓀[T₀] 𝓀[L_T₀] = ⊥ := by
    rw [← IntermediateField.finrank_eq_one_iff]
    have hmul := Field.finSepDegree_mul_finSepDegree_of_isAlgebraic 𝓀[T₀]
      (separableClosure 𝓀[T₀] 𝓀[L_T₀]) 𝓀[L_T₀]
    have h1 := Field.finSepDegree_eq_finrank_of_isSeparable 𝓀[T₀] (separableClosure 𝓀[T₀] 𝓀[L_T₀])
    have h2 := finSepDegree_eq_one_of_isPurelyInseparable (separableClosure 𝓀[T₀] 𝓀[L_T₀]) 𝓀[L_T₀]
    rw [h1, h2, mul_one, hsep1] at hmul
    exact hmul
  exact (separableClosure.eq_bot_iff).mp hsep_bot

set_option maxHeartbeats 800000 in
/-- **Kuhlmann, Lemma 7.32(a)** (`𝓀[L ∩ K^i] = (𝓀[L] / 𝓀[K])^sep`, finite case): for a finite
extension `L` of a henselian field `K` inside `AlgebraicClosure K`, the image of `𝓀[L ∩ K^i]` in
`𝓀[L]` equals `separableClosure 𝓀[K] 𝓀[L]`. -/
theorem fieldRange_residueField_inf_absoluteInertiaField_eq_separableClosure
    (L : IntermediateField K (AlgebraicClosure K)) [FiniteDimensional K L] :
    letI := ValuativeRel.absoluteValuativeRel K
    haveI : ValuativeExtension K (AlgebraicClosure K) := ValuativeRel.absoluteValuativeExtension K
    letI := ValuativeRel.comap (algebraMap (L ⊓ ValuativeRel.absoluteInertiaField K :
      IntermediateField K (AlgebraicClosure K)) (AlgebraicClosure K))
    letI := ValuativeRel.comap (algebraMap (IntermediateField.extendScalars
      (inf_le_left : L ⊓ ValuativeRel.absoluteInertiaField K ≤ L)) (AlgebraicClosure K))
    haveI : ValuativeExtension K (L ⊓ ValuativeRel.absoluteInertiaField K :
        IntermediateField K (AlgebraicClosure K)) :=
      valuativeExtension_of_intermediateField _
    haveI : ValuativeExtension (L ⊓ ValuativeRel.absoluteInertiaField K :
        IntermediateField K (AlgebraicClosure K))
      (IntermediateField.extendScalars
        (inf_le_left : L ⊓ ValuativeRel.absoluteInertiaField K ≤ L)) :=
      valuativeExtension_extendScalars
        (inf_le_left : L ⊓ ValuativeRel.absoluteInertiaField K ≤ L)
    haveI : ValuativeExtension K (IntermediateField.extendScalars
        (inf_le_left : L ⊓ ValuativeRel.absoluteInertiaField K ≤ L)) :=
      ValuativeExtension.comp (K := K) (F := (L ⊓ ValuativeRel.absoluteInertiaField K :
        IntermediateField K (AlgebraicClosure K)))
        (L := IntermediateField.extendScalars
          (inf_le_left : L ⊓ ValuativeRel.absoluteInertiaField K ≤ L))
    (IsScalarTower.toAlgHom 𝓀[K] 𝓀[(L ⊓ ValuativeRel.absoluteInertiaField K :
        IntermediateField K (AlgebraicClosure K))]
      𝓀[IntermediateField.extendScalars
        (inf_le_left : L ⊓ ValuativeRel.absoluteInertiaField K ≤ L)]).fieldRange =
      separableClosure 𝓀[K] 𝓀[IntermediateField.extendScalars
        (inf_le_left : L ⊓ ValuativeRel.absoluteInertiaField K ≤ L)] := by
  let := ValuativeRel.absoluteValuativeRel K
  have := ValuativeRel.absoluteValuativeExtension K
  let Ki := ValuativeRel.absoluteInertiaField K
  let T₀ : IntermediateField K (AlgebraicClosure K) := L ⊓ Ki
  let L_T₀ := IntermediateField.extendScalars (inf_le_left : T₀ ≤ L)
  let := ValuativeRel.comap (algebraMap T₀ (AlgebraicClosure K))
  let := ValuativeRel.comap (algebraMap L_T₀ (AlgebraicClosure K))
  have hKT₀ : ValuativeExtension K T₀ := valuativeExtension_of_intermediateField T₀
  have hT₀L : ValuativeExtension T₀ L_T₀ := valuativeExtension_extendScalars (inf_le_left : T₀ ≤ L)
  have hKL : ValuativeExtension K L_T₀ := ValuativeExtension.comp (K := K) (F := T₀) (L := L_T₀)
  have hsepT₀ : Algebra.IsSeparable 𝓀[K] 𝓀[T₀] := by
    let := ValuativeRel.absoluteInertiaFieldValuativeRel K
    have hKKi : ValuativeExtension K Ki := valuativeExtension_of_intermediateField Ki
    have hsep_Ki : Algebra.IsSeparable 𝓀[K] 𝓀[Ki] :=
      isSeparable_residueField_inertiaField (K := K) (L := AlgebraicClosure K)
    let : Algebra T₀ Ki := RingHom.toAlgebra (IntermediateField.inclusion (inf_le_right : T₀ ≤ Ki)).toRingHom
    have : IsScalarTower K T₀ Ki := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    have hT₀Ki : ValuativeExtension T₀ Ki :=
      ⟨fun _ _ ↦ by rw [ValuativeRel.comap_vle_iff, ValuativeRel.comap_vle_iff]; rfl⟩
    refine ⟨fun x ↦ ?_⟩
    have hx := hsep_Ki.isSeparable 𝓀[K] (IsScalarTower.toAlgHom 𝓀[K] 𝓀[T₀] 𝓀[Ki] x)
    rwa [IsSeparable, minpoly.algHom_eq (IsScalarTower.toAlgHom 𝓀[K] 𝓀[T₀] 𝓀[Ki])
      (IsScalarTower.toAlgHom 𝓀[K] 𝓀[T₀] 𝓀[Ki]).injective] at hx
  have hpi : IsPurelyInseparable 𝓀[T₀] 𝓀[L_T₀] :=
    isPurelyInseparable_residueField_over_inf_absoluteInertiaField L
  ext α
  rw [AlgHom.mem_fieldRange, mem_separableClosure_iff]
  constructor
  · rintro ⟨β, rfl⟩
    have hβ := hsepT₀.isSeparable 𝓀[K] β
    rwa [IsSeparable, ← minpoly.algHom_eq (IsScalarTower.toAlgHom 𝓀[K] 𝓀[T₀] 𝓀[L_T₀])
      (IsScalarTower.toAlgHom 𝓀[K] 𝓀[T₀] 𝓀[L_T₀]).injective β] at hβ
  · intro hα_sep
    have hα_sepT₀ : IsSeparable 𝓀[T₀] α := IsSeparable.tower_top 𝓀[T₀] hα_sep
    have hα_mem : α ∈ separableClosure 𝓀[T₀] 𝓀[L_T₀] := mem_separableClosure_iff.mpr hα_sepT₀
    rw [separableClosure.eq_bot_iff.mpr hpi] at hα_mem
    exact IntermediateField.mem_bot.mp hα_mem

set_option maxHeartbeats 800000 in
/-- **Kuhlmann, Lemma 7.32(a)** (`[L ∩ K^i : K] = [𝓀[L] : 𝓀[K]]_sep`): for a finite extension `L`
of a henselian field `K` inside `AlgebraicClosure K`, `[L ∩ K^i : K] = Field.finSepDegree 𝓀[K] 𝓀[L]`. -/
theorem finrank_inf_absoluteInertiaField_eq_finSepDegree
    (L : IntermediateField K (AlgebraicClosure K)) [FiniteDimensional K L] :
    letI := ValuativeRel.absoluteValuativeRel K
    haveI : ValuativeExtension K (AlgebraicClosure K) := ValuativeRel.absoluteValuativeExtension K
    letI := ValuativeRel.comap (algebraMap L (AlgebraicClosure K))
    haveI : ValuativeExtension K L := valuativeExtension_of_intermediateField L
    Module.finrank K (L ⊓ ValuativeRel.absoluteInertiaField K :
        IntermediateField K (AlgebraicClosure K)) =
      Field.finSepDegree 𝓀[K] 𝓀[L] := by
  let := ValuativeRel.absoluteValuativeRel K
  have := ValuativeRel.absoluteValuativeExtension K
  let Ki := ValuativeRel.absoluteInertiaField K
  let T₀ : IntermediateField K (AlgebraicClosure K) := L ⊓ Ki
  let L_T₀ := IntermediateField.extendScalars (inf_le_left : T₀ ≤ L)
  let := ValuativeRel.comap (algebraMap T₀ (AlgebraicClosure K))
  let := ValuativeRel.comap (algebraMap L_T₀ (AlgebraicClosure K))
  let := ValuativeRel.comap (algebraMap L (AlgebraicClosure K))
  have hKT₀ : ValuativeExtension K T₀ := valuativeExtension_of_intermediateField T₀
  have hKL : ValuativeExtension K L := valuativeExtension_of_intermediateField L
  have hT₀L : ValuativeExtension T₀ L_T₀ := valuativeExtension_extendScalars (inf_le_left : T₀ ≤ L)
  have hKLT₀ : ValuativeExtension K L_T₀ := ValuativeExtension.comp (K := K) (F := T₀) (L := L_T₀)
  have hfinT₀ : FiniteDimensional K T₀ :=
    FiniteDimensional.of_injective (IntermediateField.inclusion (inf_le_left : T₀ ≤ L)).toLinearMap
      (IntermediateField.inclusion (inf_le_left : T₀ ≤ L)).injective
  have hdeg : Module.finrank K T₀ = inertiaDeg K T₀ := by
    have hbot : (⊥ : IntermediateField K (AlgebraicClosure K)) ≤ T₀ := bot_le
    let botK : IntermediateField K (AlgebraicClosure K) := ⊥
    let T₀_bot := IntermediateField.extendScalars hbot
    let eT₀ : T₀ ≃ₐ[K] T₀_bot :=
      { toFun := fun x ↦ ⟨x.1, x.2⟩, invFun := fun x ↦ ⟨x.1, x.2⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
        map_mul' := fun _ _ ↦ rfl, map_add' := fun _ _ ↦ rfl, commutes' := fun _ ↦ rfl }
    have hfin_bot : FiniteDimensional botK T₀_bot := by
      have : FiniteDimensional K T₀_bot := eT₀.toLinearEquiv.finiteDimensional
      exact Module.Finite.of_restrictScalars_finite K botK T₀_bot
    have h1 := finrank_eq_ramificationIdx_mul_inertiaDeg_of_le_absoluteRamificationField
      hbot (inf_le_right.trans (ValuativeRel.absoluteInertiaField_le_absoluteRamificationField K))
    have he1 : ramificationIdx K T₀ = 1 :=
      ramificationIdx_eq_one_iff.mpr (mapValueGroupWithZero_inf_absoluteInertiaField_surjective L)
    let := ValuativeRel.comap (algebraMap botK (AlgebraicClosure K))
    let := ValuativeRel.comap (algebraMap T₀_bot (AlgebraicClosure K))
    have hKbot : ValuativeExtension K botK := valuativeExtension_of_intermediateField botK
    have hbotT₀ : ValuativeExtension botK T₀_bot := valuativeExtension_extendScalars hbot
    have hKT₀bot : ValuativeExtension K T₀_bot :=
      ValuativeExtension.comp (K := K) (F := botK) (L := T₀_bot)
    have hfin_Kbot : Module.finrank K botK = 1 := IntermediateField.finrank_bot
    have he_Kbot : ramificationIdx K botK = 1 := by
      rw [ramificationIdx_eq_one_iff]
      intro γ
      obtain ⟨x, hx⟩ := ValuativeRel.valuation_surjective (K := botK) γ
      obtain ⟨k, hk⟩ := IntermediateField.mem_bot.mp x.2
      refine ⟨ValuativeRel.valuation K k, ?_⟩
      rw [mapValueGroupWithZero_valuation, ← hx]
      congr 1; exact Subtype.ext hk
    have hf_Kbot : inertiaDeg K botK = 1 := by
      rw [ValuativeExtension.inertiaDeg]
      have hsurj : Function.Surjective (algebraMap 𝓀[K] 𝓀[botK]) := by
        intro α
        obtain ⟨⟨⟨x, hx⟩, hmem⟩, rfl⟩ := IsLocalRing.residue_surjective α
        obtain ⟨k, hk⟩ := IntermediateField.mem_bot.mp hx
        refine ⟨IsLocalRing.residue 𝒪[K] ⟨k, ?_⟩, ?_⟩
        · have hk' : ValuativeRel.valuation botK ⟨x, hx⟩ ≤ 1 := hmem
          change ValuativeRel.valuation K k ≤ 1
          rw [← map_one (ValuativeRel.valuation K), ← (ValuativeRel.valuation K).vle_iff_le]
          rw [← map_one (ValuativeRel.valuation botK), ← (ValuativeRel.valuation botK).vle_iff_le]
            at hk'
          rw [ValuativeRel.comap_vle_iff] at hk'
          rw [← ValuativeExtension.vle_iff_vle (A := K) (B := AlgebraicClosure K), map_one]
          simpa [hk] using hk'
        · change IsLocalRing.residue 𝒪[botK] ⟨algebraMap K botK k, _⟩ =
            IsLocalRing.residue 𝒪[botK] ⟨⟨x, hx⟩, hmem⟩
          congr 1; apply Subtype.ext; exact Subtype.ext hk
      exact (LinearEquiv.ofBijective (Algebra.linearMap 𝓀[K] 𝓀[botK])
        ⟨(algebraMap 𝓀[K] 𝓀[botK]).injective, hsurj⟩).symm.finrank_eq.trans
        (Module.finrank_self 𝓀[K])
    have hfin_eq : Module.finrank K T₀ = Module.finrank botK T₀_bot := by
      have hm := Module.finrank_mul_finrank K botK T₀_bot
      rw [hfin_Kbot, one_mul] at hm
      exact eT₀.toLinearEquiv.finrank_eq.trans hm.symm
    have he_eq : ramificationIdx K T₀ = ramificationIdx botK T₀_bot := by
      have hm := ramificationIdx_mul_ramificationIdx (K := K) (F := botK) (L := T₀_bot)
      rw [he_Kbot, one_mul] at hm
      exact hm.symm
    have hf_eq : inertiaDeg K T₀ = inertiaDeg botK T₀_bot := by
      have hm := inertiaDeg_mul_inertiaDeg (K := K) (F := botK) (L := T₀_bot)
      rw [hf_Kbot, one_mul] at hm
      exact hm.symm
    rw [hfin_eq, hf_eq, h1, ← he_eq, he1, one_mul]
  have hsepT₀ : Algebra.IsSeparable 𝓀[K] 𝓀[T₀] := by
    let := ValuativeRel.absoluteInertiaFieldValuativeRel K
    have hKKi : ValuativeExtension K Ki := valuativeExtension_of_intermediateField Ki
    have hsep_Ki : Algebra.IsSeparable 𝓀[K] 𝓀[Ki] :=
      isSeparable_residueField_inertiaField (K := K) (L := AlgebraicClosure K)
    let : Algebra T₀ Ki := RingHom.toAlgebra (IntermediateField.inclusion (inf_le_right : T₀ ≤ Ki)).toRingHom
    have : IsScalarTower K T₀ Ki := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    have hT₀Ki : ValuativeExtension T₀ Ki :=
      ⟨fun _ _ ↦ by rw [ValuativeRel.comap_vle_iff, ValuativeRel.comap_vle_iff]; rfl⟩
    refine ⟨fun x ↦ ?_⟩
    have hx := hsep_Ki.isSeparable 𝓀[K] (IsScalarTower.toAlgHom 𝓀[K] 𝓀[T₀] 𝓀[Ki] x)
    rwa [IsSeparable, minpoly.algHom_eq (IsScalarTower.toAlgHom 𝓀[K] 𝓀[T₀] 𝓀[Ki])
      (IsScalarTower.toAlgHom 𝓀[K] 𝓀[T₀] 𝓀[Ki]).injective] at hx
  have hpi : IsPurelyInseparable 𝓀[T₀] 𝓀[L_T₀] :=
    isPurelyInseparable_residueField_over_inf_absoluteInertiaField L
  have hfin_LT₀ : FiniteDimensional K L_T₀ :=
    (show L ≃ₐ[K] L_T₀ from
      { toFun := fun x ↦ ⟨x.1, x.2⟩, invFun := fun x ↦ ⟨x.1, x.2⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
        map_mul' := fun _ _ ↦ rfl, map_add' := fun _ _ ↦ rfl,
        commutes' := fun _ ↦ rfl }).toLinearEquiv.finiteDimensional
  have hfin_res_L : FiniteDimensional 𝓀[K] 𝓀[L_T₀] :=
    Module.finite_of_finrank_pos (inertiaDeg_pos (K := K) (L := L_T₀))
  have hfin_res_T₀ : FiniteDimensional 𝓀[K] 𝓀[T₀] :=
    Module.finite_of_finrank_pos (inertiaDeg_pos (K := K) (L := T₀))
  have hmul := Field.finSepDegree_mul_finSepDegree_of_isAlgebraic 𝓀[K] 𝓀[T₀] 𝓀[L_T₀]
  have h1 : Field.finSepDegree 𝓀[K] 𝓀[T₀] = Module.finrank 𝓀[K] 𝓀[T₀] :=
    Field.finSepDegree_eq_finrank_of_isSeparable 𝓀[K] 𝓀[T₀]
  have h2 : Field.finSepDegree 𝓀[T₀] 𝓀[L_T₀] = 1 :=
    finSepDegree_eq_one_of_isPurelyInseparable 𝓀[T₀] 𝓀[L_T₀]
  rw [h1, h2, mul_one] at hmul
  let eL : L_T₀ ≃ₐ[K] L :=
    { toFun := fun x ↦ ⟨x.1, x.2⟩, invFun := fun x ↦ ⟨x.1, x.2⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl, map_add' := fun _ _ ↦ rfl, commutes' := fun _ ↦ rfl }
  let eRes : 𝓀[L_T₀] ≃ₐ[𝓀[K]] 𝓀[L] :=
    residueFieldAlgEquivOfVal eL fun _ _ ↦ by
      rw [ValuativeRel.comap_vle_iff, ValuativeRel.comap_vle_iff]; rfl
  rw [hdeg, ValuativeExtension.inertiaDeg, hmul]
  exact Field.finSepDegree_eq_of_equiv 𝓀[K] 𝓀[L_T₀] 𝓀[L] eRes

end Lemma732

end ValuativeExtension
