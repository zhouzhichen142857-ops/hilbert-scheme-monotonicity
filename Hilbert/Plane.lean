import Hilbert.Trace
/-! If x ∈ I, the tangent dimension is at most three times the length.
We allow an arbitrary linear extension of the tangent vector to the ring.
The freedom in choosing this extension cancels the End(A) term in the rank bound. -/
noncomputable section
namespace Hilbert
open Module MvPolynomial
variable (I : Ideal R)

abbrev q := Ideal.Quotient.mkₐ ℂ I
abbrev mult (i : Fin 3) : E (A I) := LinearMap.mul ℂ _ (q I (X i))
theorem q_surj : Function.Surjective (q I) := Ideal.Quotient.mk_surjective
theorem q_eq (p : R) : q I p = 0 ↔ p ∈ I := Ideal.Quotient.eq_zero_iff_mem
theorem smul_eq (p : R) (a : A I) : p • a = q I p * a := rfl

theorem cyclic (hx : X (0 : Fin 3) ∈ I) (F : E (A I))
    (hy : F * mult I 1 = mult I 1 * F) (hz : F * mult I 2 = mult I 2 * F)
    (h1 : F 1 = 0) : F = 0 := by
  apply LinearMap.ext
  intro a
  obtain ⟨p,rfl⟩ := q_surj I a
  change F (q I p) = 0
  induction p using MvPolynomial.induction_on with
  | C c =>
    rw [show (C c : R) = c • (1:R) by rw [smul_eq_C_mul, mul_one], map_smul,
      map_one, map_smul, h1, smul_zero]
  | add p r hp hr => rw [map_add, map_add, hp, hr, add_zero]
  | mul_X p i hp =>
    rw [mul_comm, map_mul]
    fin_cases i
    · change F (q I (X 0) * q I p) = 0
      rw [(q_eq I _).mpr hx, zero_mul, map_zero]
    · change (F * mult I 1) (q I p) = 0
      rw [hy, Module.End.mul_apply, hp, map_zero]
    · change (F * mult I 2) (q I p) = 0
      rw [hz, Module.End.mul_apply, hp, map_zero]

structure Sec where
  s : A I →ₗ[ℂ] R
  sec : ∀ a, q I (s a) = a

variable {I}
namespace Sec
variable (s : Sec I)
abbrev Param (I : Ideal R) := Tangent I × E (A I)

def retraction : R →ₗ[ℂ] I :=
  (LinearMap.id - s.s.comp (q I).toLinearMap).codRestrict (I.restrictScalars ℂ)
    (by
      intro p
      apply (q_eq I _).mp
      change q I (p - s.s (q I p)) = 0
      rw [map_sub, s.sec, sub_self])

def extend (u : Param I) : R →ₗ[ℂ] A I :=
  ((u.1.restrictScalars ℂ).comp s.retraction) + u.2.comp (q I).toLinearMap

theorem ext_add (u v : Param I) (p : R) :
    s.extend (u+v) p = s.extend u p + s.extend v p := by
  simp only [extend, LinearMap.add_apply, LinearMap.comp_apply,
    LinearMap.restrictScalars_apply, Prod.fst_add, Prod.snd_add]
  abel
theorem ext_smul (c : ℂ) (u : Param I) (p : R) :
    s.extend (c • u) p = c • s.extend u p := by
  simp only [extend, LinearMap.add_apply, LinearMap.comp_apply,
    LinearMap.restrictScalars_apply, Prod.smul_fst, Prod.smul_snd, LinearMap.smul_apply, smul_add]

theorem onIdeal (u : Param I) (p : I) : s.extend u p.val = u.1 p := by
  have h : q I p.val = 0 := (q_eq I _).mpr p.property
  have he : s.retraction p.val = p := by
    apply Subtype.ext
    change p.val - s.s (q I p.val) = p.val
    rw [h, map_zero, sub_zero]
  change u.1 (s.retraction p.val) + u.2 (q I p.val) = _
  rw [h, map_zero, add_zero, he]

def defect (u : Param I) (i : Fin 3) : E (A I) :=
  ((s.extend u).comp ((LinearMap.mul ℂ R (X i)).comp s.s)) -
    (mult I i).comp ((s.extend u).comp s.s)

theorem def_eq (u : Param I) (i : Fin 3) (a : A I) :
    s.defect u i a = s.extend u (X i * s.s a) - q I (X i) * s.extend u (s.s a) := rfl

private theorem rearrange {B : Type} [AddCommGroup B] {a b c d : B}
    (h : a - b = c - d) : a = b - d + c := by
  apply sub_eq_zero.mp
  refine Eq.trans ?_ (sub_eq_zero.mpr h)
  abel

private theorem rearrange2 {B : Type} [AddCommGroup B] {a b c d e : B}
    (h : a + (b + e) = c + (d + e)) : b - c - (d - a) = 0 := by
  refine Eq.trans ?_ (sub_eq_zero.mpr h)
  abel

theorem rule (u : Param I) (i : Fin 3) (p : R) :
    s.extend u (X i * p) = s.defect u i (q I p) + q I (X i) * s.extend u p := by
  let b : I := s.retraction p
  have h : s.extend u (X i * b.val) = q I (X i) * s.extend u b.val := by
    have hh := s.onIdeal u ((X i : R) • b)
    rw [Submodule.coe_smul, smul_eq_mul, map_smul u.1, smul_eq, ← s.onIdeal u b] at hh
    exact hh
  change s.extend u (X i * (p - s.s (q I p))) =
    q I (X i) * s.extend u (p - s.s (q I p)) at h
  rw [mul_sub, map_sub, map_sub, mul_sub] at h
  rw [s.def_eq]
  exact rearrange h

theorem compatible_pair (u : Param I) (i j : Fin 3) :
    (s.defect u i, s.defect u j) ∈ LinearMap.ker (diff (mult I i) (mult I j)) := by
  apply LinearMap.mem_ker.mpr
  apply LinearMap.ext
  intro a
  obtain ⟨p,rfl⟩ := q_surj I a
  have h := congrArg (s.extend u)
    (mul_left_comm (X i) (X j) p)
  rw [s.rule, s.rule, s.rule, s.rule, map_mul (q I), map_mul (q I), mul_add, mul_add,
    mul_left_comm (q I (X i)) (q I (X j))] at h
  change q I (X i) * s.defect u j (q I p) - s.defect u j (q I (X i) * q I p) -
    (q I (X j) * s.defect u i (q I p) - s.defect u i (q I (X j) * q I p)) = 0
  exact rearrange2 h

theorem compatible (u : Param I) :
    (s.defect u 1, s.defect u 2) ∈ LinearMap.ker (diff (mult I 1) (mult I 2)) := by
  exact s.compatible_pair u 1 2
end Sec
end Hilbert
