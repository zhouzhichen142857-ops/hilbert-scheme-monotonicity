import Hilbert.Upper
import Hilbert.Lower
/-! A cubic length threshold, uniform in the exponent. -/
namespace Hilbert

theorem cutoff_eq (r : ℕ) : 6*vol r (5*r) = 61*r^3+27*r^2+2*r := by
  have h := vol_formula (show r ≤ 5*r by omega)
  rw [show 5*r-r = 4*r by omega] at h
  linarith

theorem widths_mul {r d : ℕ} (hr : 1 ≤ r) (hd : r ≤ d) :
    4*widthSum r (d+1)*widthSum r d + r*r*(2*r*(d+1)+r + (2*r*d+r)) =
    (2*r*(d+1)+r)*(2*r*d+r) + r*r*r*r := by
  have h := width_formula hr hd
  have g := width_formula hr (show r ≤ d+1 by omega)
  have a := congrArg (fun z => z * (2*widthSum r d)) g
  have b := congrArg (fun z => z * (2*r*(d+1)+r)) h
  have c := congrArg (fun z => z * (r*r)) h
  dsimp only at a b c
  linarith only [a,b,c]

/- The slack is a polynomial with nonnegative coefficients in k=m-1 and b=d-5r. -/
set_option maxHeartbeats 1000000 in
theorem dominates {m d : ℕ} (hm : 1 ≤ m) (hd : 5*(m+1) ≤ d) :
    (2*m+1) * vol (m+1) (d+1) <
      widthSum (m+1) (d+1) * widthSum (m+1) d + 2*penalty m := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hm
  obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le hd
  let r := 1+k+1
  let D := 5*r+b
  have hw := widths_mul (show 1 ≤ r by unfold r; omega)
    (show r ≤ D by unfold D; omega)
  have hv := vol_formula (show r ≤ D+1 by unfold D; omega)
  rw [show D+1-r = 4*r+b+1 by unfold D; omega] at hv
  have hv' := congrArg (fun x => x * (2*(1+k)+1)) hv
  have hp := penalty_formula (1+k)
  have he : 12*(widthSum r (D+1) * widthSum r D + 2*penalty (1+k)) =
      12*((2*(1+k)+1)*vol r (D+1)) +
      (6*b^2*k + 12*b^2 + 30*b*k^2 + 144*b*k + 168*b +
       12*k^3 + 144*k^2 + 456*k + 432) := by
    dsimp only [D,r] at hw hv' ⊢
    linarith only [hw, hv', hp]
  change (2*(1+k)+1) * vol r (D+1) < widthSum r (D+1) * widthSum r D + 2*penalty (1+k)
  omega

theorem step_large {m l : ℕ} (hm : 1 ≤ m)
    (hl : 61*(m+1)^3+27*(m+1)^2+2*(m+1) ≤ 6*l) : Step m l := by
  rw [← cutoff_eq] at hl
  obtain ⟨d,hd,hlo,hhi⟩ := next_block (show 1 ≤ m+1 by omega)
    (show vol (m+1) (5*(m+1)) ≤ l by omega)
  let p := l - vol (m+1) d
  have hu := filled_borel (show 1 ≤ m+1 by omega) (show m+1 ≤ d by omega) p
  have he : vol (m+1) d + p = l := Nat.add_sub_of_le hlo
  rw [he] at hu
  intro I hi
  refine ⟨_, hu.ideal, ?_⟩
  have h₁ := uniform_upper hi
  have h₂ := filled_lower (show 1 ≤ m+1 by omega) (show m+1 ≤ d by omega) p
  have h₃ := dominates hm hd
  have h₄ := Nat.mul_le_mul_left (2*m+1) (Nat.le_of_lt hhi)
  omega

theorem maximum_large {m l : ℕ} (hm : 1 ≤ m)
    (hl : 61*(m+1)^3+27*(m+1)^2+2*(m+1) ≤ 6*l) : M m l < M (m+1) l := by
  have h : (m+1)*(m+2)*(m+3) ≤ 6*l := by
    apply le_trans _ hl
    have h0 : 0 ≤ m^3 := Nat.zero_le _
    have h1 : 0 ≤ m^2 := Nat.zero_le _
    linarith
  exact (max_iff_step hm h).mpr (step_large hm hl)
end Hilbert
