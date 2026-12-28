import Hilbert.Formula
/-! The two-variable commutant controls the tangent dimension of any finite quotient. -/
noncomputable section
namespace Hilbert
open Module
variable {V : Type} [AddCommGroup V] [Module ℂ V]

def central (Y Z : E V) := LinearMap.ker ((adOp Y).prod (adOp Z))

theorem central_iff (F Y Z : E V) :
    F ∈ central Y Z ↔ F * Y = Y * F ∧ F * Z = Z * F := by
  change (Y*F-F*Y,Z*F-F*Z) = ((0:E V), (0:E V)) ↔ _
  rw [Prod.mk.injEq,sub_eq_zero,sub_eq_zero]
  exact ⟨fun ⟨a,b⟩ => ⟨a.symm,b.symm⟩,fun ⟨a,b⟩ => ⟨a.symm,b.symm⟩⟩

theorem pair_estimate [FiniteDimensional ℂ V] (Y Z : E V) :
    finrank ℂ (LinearMap.ker (diff Y Z)) ≤ finrank ℂ (E V) + finrank ℂ (central Y Z) := by
  let d := diff Y Z
  let b := d.dualMap.comp (tracePair V)
  have hsub : LinearMap.ker b ≤ central Y Z := by
    intro F hF
    have h (G H : E V) : LinearMap.trace ℂ V (F * diff Y Z (G,H)) = 0 :=
      DFunLike.congr_fun (LinearMap.mem_ker.mp hF) (G,H)
    rw [central_iff]
    constructor
    · apply trace_comm
      intro H
      simpa only [diff_apply, mul_zero, zero_mul, sub_zero] using h 0 H
    · apply trace_comm
      intro G
      simpa only [diff_apply, mul_zero, zero_mul, sub_zero, zero_sub, mul_neg,
        map_neg, neg_eq_zero] using h G 0
  have h₁ := Submodule.finrank_mono hsub
  have h₂ : finrank ℂ (LinearMap.range b) ≤ finrank ℂ (LinearMap.range d) := by
    rw [← LinearMap.finrank_range_dualMap_eq_finrank_range d]
    exact Submodule.finrank_mono (LinearMap.range_comp_le_range _ _)
  have h₃ := b.finrank_range_add_finrank_ker
  have h₄ := d.finrank_range_add_finrank_ker
  rw [finrank_prod] at h₄
  change finrank ℂ (LinearMap.ker d) ≤ _
  omega

abbrev PlaneEnd (I : Ideal R) := central (mult I 1) (mult I 2)
variable (I : Ideal R)

def forgetX : Solutions I →ₗ[ℂ] (LinearMap.ker (diff (mult I 1) (mult I 2))) :=
  (((LinearMap.proj 1).prod (LinearMap.proj 2)).domRestrict (Solutions I)).codRestrict _
    (fun D => LinearMap.mem_ker.mpr ((solution_iff D.val).mp D.property 1 2))

theorem noPair {D : Solutions I} (h : D ∈ LinearMap.ker (forgetX I)) :
    D.val 1 = 0 ∧ D.val 2 = 0 := by
  have e := LinearMap.mem_ker.mp h
  exact ⟨congrArg (fun t => t.val.1) e, congrArg (fun t => t.val.2) e⟩

theorem central_x (D : LinearMap.ker (forgetX I)) : D.val.val 0 ∈ PlaneEnd I := by
  obtain ⟨h1,h2⟩ := noPair I D.property
  have h (j : Fin 3) (hj : D.val.val j = 0) :
      D.val.val 0 * mult I j = mult I j * D.val.val 0 := by
    have e := (solution_iff D.val.val).mp D.val.property j 0
    rw [diff_apply,hj,mul_zero,zero_mul,sub_zero,sub_zero,sub_eq_zero] at e
    exact e.symm
  exact (central_iff _ _ _).mpr ⟨h 1 h1,h 2 h2⟩

theorem tangent_central [FiniteDimensional ℂ (A I)] :
    T I ≤ finrank ℂ (A I) + 2 * finrank ℂ (PlaneEnd I) := by
  let v : LinearMap.ker (forgetX I) →ₗ[ℂ] PlaneEnd I :=
    ⟨⟨fun D => ⟨D.val.val 0,central_x I D⟩, by intros; rfl⟩, by intros; rfl⟩
  have hv : Function.Injective v := by
    apply (injective_iff_map_eq_zero _).mpr
    intro D h
    obtain ⟨h1,h2⟩ := noPair I D.property
    apply Subtype.ext
    apply Subtype.ext
    funext i
    fin_cases i
    · exact congrArg Subtype.val h
    · exact h1
    · exact h2
  have h₁ := LinearMap.finrank_le_finrank_of_injective hv
  have h₂ := (LinearMap.range (forgetX I)).finrank_le
  have h₃ := (forgetX I).finrank_range_add_finrank_ker
  have h₄ := pair_estimate (mult I 1) (mult I 2)
  have h₅ := tangent_formula I
  have he : finrank ℂ (E (A I)) = finrank ℂ (A I) * finrank ℂ (A I) :=
    finrank_linearMap ℂ ℂ (A I) (A I)
  unfold PlaneEnd at *
  omega
end Hilbert
