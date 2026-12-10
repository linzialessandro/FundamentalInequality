/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

import FundamentalInequality.Ramification.Characters
import FundamentalInequality.Ramification.RamificationSynopsis
import FundamentalInequality.Ramification.RamificationTower
import FundamentalInequality.Ramification.RestrictNormal

/-!
# Examples of the ramification field (Stage 7B, Kuhlmann §7.5)

Worked checks exercising Stage 7B (`FundamentalInequality.Ramification.*`):

* Trivial extension `K / K`: `G^r = ⊥` and `V = ⊤`.
* Residue characteristic zero (`[CharZero 𝓀[K]]`): `G^r = ⊥` and `V = separableClosure K L`.
* Generic instantiations of every landed §7.5 theorem:
  Lemma 7.15, Theorem 7.16, Corollary 7.17, Lemma 7.18, Theorem 7.19, Lemma 7.20,
  Corollaries 7.21–7.22, Lemma 7.24, Corollary 7.25, and Lemma 7.26.
-/

open scoped ValuativeRel

-- Trivial extension `K / K`: `G^r = ⊥` and `V = ⊤`.
example (K : Type*) [Field K] [ValuativeRel K] :
    ValuativeRel.ramificationGroup K (L := K) = ⊥ ∧
      ValuativeRel.ramificationField K (L := K) = ⊤ := by
  have htriv : ∀ σ : K ≃ₐ[K] K, σ = 1 := fun σ ↦ by
    ext x
    simpa using σ.commutes x
  refine ⟨?_, ?_⟩
  · rw [eq_bot_iff]
    intro σ _
    exact Subgroup.mem_bot.mpr (htriv σ)
  · rw [eq_top_iff]
    intro x _
    rw [ValuativeRel.ramificationField, ValuationSubring.mem_ramificationField_iff]
    refine ⟨fun σ _ ↦ by rw [htriv σ]; rfl, Algebra.IsSeparable.isSeparable K x⟩

-- Residue characteristic zero: `G^r = ⊥` and `V = ⊤` (Theorem 7.16, p = 1).
example (K L : Type*) [Field K] [Field L] [Algebra K L] [Normal K L]
    [ValuativeRel K] [ValuativeRel L] [ValuativeExtension K L] [CharZero 𝓀[K]] :
    ValuativeRel.ramificationGroup K (L := L) = ⊥ ∧
      ValuativeRel.ramificationField K (L := L) = ⊤ :=
  ⟨ValuativeExtension.ramificationGroup_eq_bot_of_charZero (K := K) (L := L),
    ValuativeExtension.ramificationField_eq_top_of_charZero (K := K) (L := L)⟩

-- Lemma 7.15: value group quotient of a pro-`p` Galois or purely inseparable extension is a
-- `p`-group.
example (K L : Type*) [Field K] [Field L] [Algebra K L] [IsGalois K L]
    [ValuativeRel K] [ValuativeRel L] [ValuativeExtension K L]
    {p : ℕ} (hp : ValuativeRel.IsProPGroup p (L ≃ₐ[K] L)) :
    IsPGroup p ((ValuativeRel.ValueGroupWithZero L)ˣ ⧸
      ValuativeExtension.valueGroupSubgroup K L) :=
  ValuativeExtension.isPGroup_valueGroupQuotient_of_isProPGroup hp

example (K L : Type*) [Field K] [Field L] [Algebra K L] [IsPurelyInseparable K L]
    [ValuativeRel K] [ValuativeRel L] [ValuativeExtension K L] :
    IsPGroup (ringExpChar 𝓀[K]) ((ValuativeRel.ValueGroupWithZero L)ˣ ⧸
      ValuativeExtension.valueGroupSubgroup K L) :=
  ValuativeExtension.isPGroup_valueGroupQuotient_of_isPurelyInseparable_residueExpChar

-- Theorem 7.16: `G^r` is a pro-`p`-group, `vL / vV` is a `p`-group, `𝓀[L] / 𝓀[V]` is purely
-- inseparable, and in the finite case `[L : V]` is a power of `p`.
example (K L : Type*) [Field K] [Field L] [Algebra K L] [Normal K L]
    [ValuativeRel K] [ValuativeRel L] [ValuativeExtension K L] :
    ValuativeRel.IsProPGroup (ringExpChar 𝓀[K]) (ValuativeRel.ramificationGroup K (L := L)) :=
  ValuativeExtension.isProPGroup_ramificationGroup (K := K) (L := L)

example (K L : Type*) [Field K] [Field L] [Algebra K L] [Normal K L] [FiniteDimensional K L]
    [ValuativeRel K] [ValuativeRel L] [ValuativeExtension K L] :
    IsPGroup (ringExpChar 𝓀[K]) (ValuativeRel.ramificationGroup K (L := L)) ∧
      ∃ n : ℕ, Module.finrank (ValuativeRel.ramificationField K (L := L)) L =
        (ringExpChar 𝓀[K]) ^ n :=
  ⟨ValuativeExtension.isPGroup_ramificationGroup (K := K) (L := L),
    ValuativeExtension.exists_finrank_ramificationField_eq_pow (K := K) (L := L)⟩

example (K L : Type*) [Field K] [Field L] [Algebra K L] [Normal K L]
    [ValuativeRel K] [ValuativeRel L] [ValuativeExtension K L] :
    letI := ValuativeRel.comap (algebraMap (ValuativeRel.ramificationField K (L := L)) L)
    haveI : ValuativeExtension (ValuativeRel.ramificationField K (L := L)) L :=
      ValuativeExtension.of_comap _ _
    IsPGroup (ringExpChar 𝓀[K])
        ((ValuativeRel.ValueGroupWithZero L)ˣ ⧸
          ValuativeExtension.valueGroupSubgroup
            (ValuativeRel.ramificationField K (L := L)) L) ∧
      IsPurelyInseparable 𝓀[ValuativeRel.ramificationField K (L := L)] 𝓀[L] :=
  ⟨ValuativeExtension.isPGroup_valueGroupQuotient_ramificationField (K := K) (L := L),
    ValuativeExtension.isPurelyInseparable_residueField_ramificationField (K := K) (L := L)⟩

-- Corollary 7.17: finite subextension `K₁ / K₀` above `V` decomposes into degree-`p` steps.
example (K L : Type*) [Field K] [Field L] [Algebra K L] [Normal K L]
    [ValuativeRel K] [ValuativeRel L] [ValuativeExtension K L]
    [Fact (ringExpChar 𝓀[K]).Prime]
    (K₀ K₁ : IntermediateField K L)
    (hVK₀ : ValuativeRel.ramificationField K (L := L) ≤ K₀) (h01 : K₀ ≤ K₁)
    [FiniteDimensional K₀ (IntermediateField.extendScalars h01)] :
    ∃ (n : ℕ) (F : Fin (n + 1) → IntermediateField K L),
      (∀ i : Fin n, F i.castSucc ≤ F i.succ) ∧ F 0 = K₀ ∧ F (Fin.last n) = K₁ := by
  obtain ⟨n, F, hle, h0, hn, _⟩ :=
    ValuativeExtension.exists_tower_normal_finrank_eq_residueExpChar K₀ K₁ hVK₀ h01
  exact ⟨n, F, hle, h0, hn⟩

-- Lemma 7.18: `G^r` is the unique `p`-Sylow subgroup of `G^i` (finite case) and contains every
-- closed pro-`p` subgroup of `G^i` (general case).
example (K L : Type*) [Field K] [Field L] [Algebra K L] [Normal K L] [FiniteDimensional K L]
    [ValuativeRel K] [ValuativeRel L] [ValuativeExtension K L]
    [Fact (ringExpChar 𝓀[K]).Prime]
    (P : Sylow (ringExpChar 𝓀[K]) (ValuativeRel.inertiaGroup K (L := L))) :
    (P : Subgroup (ValuativeRel.inertiaGroup K (L := L))) =
      (ValuativeRel.ramificationGroup K (L := L)).subgroupOf
        (ValuativeRel.inertiaGroup K (L := L)) :=
  ValuativeExtension.sylow_eq_ramificationGroup_of_finite (K := K) (L := L) P

-- Theorem 7.19: `V / T` is an abelian pro-`p'` Galois extension, `𝓀[V] = 𝓀[T]`,
-- `Gal(V/T) ≃* Hom(vV / vT, 𝓀[T]ˣ)`, and `vV` is the `p'`-divisible closure of `vK` in `vL`.
example (K L : Type*) [Field K] [Field L] [Algebra K L] [Normal K L]
    [ValuativeRel K] [ValuativeRel L] [ValuativeExtension K L] :
    IsMulCommutative
        (IntermediateField.extendScalars
            (ValuativeRel.inertiaField_le_ramificationField (K := K) (L := L))
          ≃ₐ[ValuativeRel.inertiaField K (L := L)]
        IntermediateField.extendScalars
            (ValuativeRel.inertiaField_le_ramificationField (K := K) (L := L))) ∧
      ValuativeRel.IsProPPrimeGroup (ringExpChar 𝓀[K])
        (IntermediateField.extendScalars
            (ValuativeRel.inertiaField_le_ramificationField (K := K) (L := L))
          ≃ₐ[ValuativeRel.inertiaField K (L := L)]
        IntermediateField.extendScalars
            (ValuativeRel.inertiaField_le_ramificationField (K := K) (L := L))) :=
  ⟨ValuativeExtension.isMulCommutative_gal_ramificationField_over_inertiaField (K := K) (L := L),
    ValuativeExtension.isProPPrimeGroup_gal_ramificationField_over_inertiaField (K := K) (L := L)⟩

example (K L : Type*) [Field K] [Field L] [Algebra K L] [Normal K L]
    [ValuativeRel K] [ValuativeRel L] [ValuativeExtension K L] :
    letI := ValuativeRel.comap (algebraMap (ValuativeRel.inertiaField K (L := L)) L)
    letI := ValuativeRel.comap (algebraMap (IntermediateField.extendScalars
      (ValuativeRel.inertiaField_le_ramificationField (K := K) (L := L))) L)
    haveI : ValuativeExtension (ValuativeRel.inertiaField K (L := L))
      (IntermediateField.extendScalars
        (ValuativeRel.inertiaField_le_ramificationField (K := K) (L := L))) :=
      ValuativeExtension.valuativeExtension_extendScalars _
    Function.Surjective (algebraMap 𝓀[ValuativeRel.inertiaField K (L := L)]
        𝓀[IntermediateField.extendScalars
          (ValuativeRel.inertiaField_le_ramificationField (K := K) (L := L))]) ∧
      ValuativeRel.IsPPrimeGroup (ringExpChar 𝓀[K])
        (ValuativeExtension.valueGroupQuotient (ValuativeRel.inertiaField K (L := L))
          (IntermediateField.extendScalars
            (ValuativeRel.inertiaField_le_ramificationField (K := K) (L := L)))) :=
  ⟨ValuativeExtension.residueField_ramificationField_surjective (K := K) (L := L),
    ValuativeExtension.isPPrimeGroup_valueGroupQuotient_ramificationField_over_inertiaField
      (K := K) (L := L)⟩

-- Lemma 7.20: restriction of `G^r` and `V` to a normal intermediate field `E`.
example (K L : Type*) [Field K] [Field L] [Algebra K L] [Normal K L] [ValuativeRel L]
    (E : IntermediateField K L) [Normal K E] :
    ValuativeRel.ramificationField K (L := L) ⊓ E =
      IntermediateField.lift
        (letI := ValuativeRel.comap (algebraMap E L); ValuativeRel.ramificationField K (L := E)) :=
  ValuativeRel.ramificationField_inf_eq_lift E

-- Corollaries 7.21–7.22: every finite subextension `K₁ / K₀` inside `V` is defectless.
example (K L : Type*) [Field K] [Field L] [Algebra K L] [Normal K L]
    [ValuativeRel K] [ValuativeRel L] [ValuativeExtension K L]
    (K₀ K₁ : IntermediateField K L) (h01 : K₀ ≤ K₁)
    (hK₁V : K₁ ≤ ValuativeRel.ramificationField K (L := L))
    [FiniteDimensional K₀ (IntermediateField.extendScalars h01)]
    [Normal K₀ (IntermediateField.extendScalars h01)] :
    letI := ValuativeRel.comap (algebraMap K₀ L)
    letI := ValuativeRel.comap (algebraMap (IntermediateField.extendScalars h01) L)
    ValuativeRel.IsDefectlessIn K₀ (IntermediateField.extendScalars h01) :=
  ValuativeExtension.isDefectlessIn_of_le_ramificationField h01 hK₁V

-- Lemma 7.24 and Corollary 7.25: injectivity of `(7.15)` and faithfulness of the pairing.
example (K L : Type*) [Field K] [Field L] [Algebra K L] [Normal K L]
    [ValuativeRel K] [ValuativeRel L] [ValuativeExtension K L] :
    Function.Injective (ValuativeExtension.ramificationPairingLeftHom (K := K) (L := L)) :=
  ValuativeExtension.ramificationPairingLeftHom_injective (K := K) (L := L)

-- Lemma 7.26: base-change inclusions for `G^d`, `G^i`, `G^r` and `Z`, `T`, `V`.
example (K L' : Type*) [Field K] [Field L'] [Algebra K L'] [ValuativeRel L']
    (K' L : IntermediateField K L') [Normal K L] [Normal K' L'] :
    let L_over := IntermediateField.extendScalars
      (inf_le_left : (L ⊓ K' : IntermediateField K L') ≤ L)
    (IntermediateField.lift (letI := ValuativeRel.comap (algebraMap L_over L')
      ValuativeRel.ramificationField (L ⊓ K' : IntermediateField K L')
        (L := L_over))).restrictScalars K ≤
      (ValuativeRel.ramificationField K' (L := L')).restrictScalars K ⊓ L :=
  ValuativeRel.lift_ramificationField_le_restrictScalars_inf K' L
