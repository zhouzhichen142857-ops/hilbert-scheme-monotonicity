import Hilbert.Plane
/-! A rule on ideal monomials respecting the three shifts gives an R-linear map. -/
noncomputable section
namespace Hilbert
open MvPolynomial
variable {I : Ideal R}

def interpolate (w : Exp → A I) : R →ₗ[ℂ] A I := Finsupp.lift (A I) ℂ Exp w

theorem interpolate_monomial (w : Exp → A I) (a : Exp) (c : ℂ) :
    interpolate w (monomial a c) = c • w a := by
  unfold interpolate
  refine (Finsupp.lift_apply (A I) ℂ Exp w (Finsupp.single a c)).trans ?_
  exact Finsupp.sum_single_index (by simp)

theorem shift_poly (w : Exp → A I)
    (hm : ∀ p ∈ I, ∀ a ∈ p.support, mon a ∈ I)
    (hw : ∀ a, mon a ∈ I → ∀ i, w (a + e i) = q I (X i) * w a)
    (p : R) (hp : p ∈ I) (i : Fin 3) :
    interpolate w (X i * p) = q I (X i) * interpolate w p := by
  rw [mul_comm, as_sum p, Finset.sum_mul, map_sum, map_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a ha
  have h : monomial a (coeff a p) * X i = monomial (a + e i) (coeff a p) := by
    rw [e, monomial_add_single, pow_one]
  rw [h, interpolate_monomial, interpolate_monomial, hw a (hm p hp a ha) i, mul_smul_comm]

theorem lift_rule (w : Exp → A I)
    (hm : ∀ p ∈ I, ∀ a ∈ p.support, mon a ∈ I)
    (hw : ∀ a, mon a ∈ I → ∀ i, w (a + e i) = q I (X i) * w a)
    (p : R) (hp : p ∈ I) (r : R) :
    interpolate w (r * p) = q I r * interpolate w p := by
  induction r using MvPolynomial.induction_on with
  | C c =>
    rw [← smul_eq_C_mul, map_smul, show (C c : R) = c • (1:R) by rw [smul_eq_C_mul,mul_one],
      map_smul, map_one, smul_mul_assoc, one_mul]
  | add a b ha hb =>
    rw [add_mul, map_add, ha, hb, map_add, add_mul]
  | mul_X r i hr =>
    rw [mul_comm r, mul_assoc, shift_poly w hm hw _ (I.mul_mem_left r hp),
      hr, map_mul (q I), mul_assoc]

def toTangent (w : Exp → A I)
    (hm : ∀ p ∈ I, ∀ a ∈ p.support, mon a ∈ I)
    (hw : ∀ a, mon a ∈ I → ∀ i, w (a + e i) = q I (X i) * w a) :
    Tangent I where
  toFun p := interpolate w p.val
  map_add' p r := map_add (interpolate w) p.val r.val
  map_smul' r p := lift_rule w hm hw p.val p.property r

theorem tangent_mon (w : Exp → A I) (hm hw) (a : Exp) (ha : mon a ∈ I) :
    toTangent w hm hw ⟨mon a,ha⟩ = w a := by
  change interpolate w (monomial a 1) = _
  rw [interpolate_monomial, one_smul]
end Hilbert
