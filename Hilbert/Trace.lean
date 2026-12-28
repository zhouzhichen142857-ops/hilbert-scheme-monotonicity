import Hilbert.Statement

/-! A rank bound for the differential of the commuting-pair equations. -/
noncomputable section
namespace Hilbert
open Module
variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
abbrev E (V : Type) [AddCommGroup V] [Module ℂ V] := Module.End ℂ V

def adOp (Y : E V) : E V →ₗ[ℂ] E V :=
  LinearMap.mul ℂ (E V) Y - (LinearMap.mul ℂ (E V)).flip Y

def diff (Y Z : E V) : E V × E V →ₗ[ℂ] E V :=
  (adOp Y).comp (LinearMap.snd ℂ _ _) - (adOp Z).comp (LinearMap.fst ℂ _ _)

omit [FiniteDimensional ℂ V] in
theorem diff_apply (Y Z F G : E V) :
    diff Y Z (F,G) = Y * G - G * Y - (Z * F - F * Z) := rfl

def tracePair (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] :
    E V →ₗ[ℂ] Dual ℂ (E V) where
  toFun F := (LinearMap.trace ℂ V).comp (LinearMap.mul ℂ (E V) F)
  map_add' F G := by ext H; simp
  map_smul' c F := by ext H; simp

theorem trace_zero (F : E V) (h : ∀ G : E V, LinearMap.trace ℂ V (F * G) = 0) : F = 0 := by
  apply LinearMap.ext
  intro v
  apply (forall_dual_apply_eq_zero_iff ℂ (F v)).mp
  intro φ
  have hh : F * φ.smulRight v = φ.smulRight (F v) := by
    ext u
    simp
  specialize h (φ.smulRight v)
  rwa [hh, LinearMap.trace_smulRight] at h

theorem trace_comm (F Y : E V)
    (h : ∀ G : E V, LinearMap.trace ℂ V (F * (Y * G - G * Y)) = 0) :
    F * Y = Y * F := by
  apply sub_eq_zero.mp
  apply trace_zero
  intro G
  specialize h G
  rw [mul_sub, ← mul_assoc, ← mul_assoc, map_sub,
    LinearMap.trace_mul_cycle ℂ F G Y] at h
  rwa [sub_mul, map_sub]

theorem diff_bound (Y Z : E V) (v : V)
    (cyc : ∀ F : E V, F * Y = Y * F → F * Z = Z * F → F v = 0 → F = 0) :
    finrank ℂ (LinearMap.ker (diff Y Z)) ≤ finrank ℂ (E V) + finrank ℂ V := by
  let d := diff Y Z
  let b := d.dualMap.comp (tracePair V)
  let ev : LinearMap.ker b →ₗ[ℂ] V :=
    ⟨⟨fun F => F.val v, by intros; rfl⟩, by intros; rfl⟩
  have hinj : Function.Injective ev := by
    apply (injective_iff_map_eq_zero ev).mpr
    intro F hF
    have h (G H : E V) : LinearMap.trace ℂ V (F.val * diff Y Z (G,H)) = 0 :=
      DFunLike.congr_fun (LinearMap.mem_ker.mp F.property) (G,H)
    apply Subtype.ext
    apply cyc F.val _ _ hF
    · apply trace_comm
      intro H
      simpa only [diff_apply, mul_zero, zero_mul, sub_zero] using h 0 H
    · apply trace_comm
      intro G
      simpa only [diff_apply, mul_zero, zero_mul, sub_zero, zero_sub, mul_neg,
        map_neg, neg_eq_zero] using h G 0
  have h₁ := LinearMap.finrank_le_finrank_of_injective hinj
  have h₂ : finrank ℂ (LinearMap.range b) ≤ finrank ℂ (LinearMap.range d) := by
    rw [← LinearMap.finrank_range_dualMap_eq_finrank_range d]
    exact Submodule.finrank_mono (LinearMap.range_comp_le_range _ _)
  have h₃ := b.finrank_range_add_finrank_ker
  have h₄ := d.finrank_range_add_finrank_ker
  rw [finrank_prod] at h₄
  change finrank ℂ (LinearMap.ker d) ≤ _
  omega
end Hilbert
