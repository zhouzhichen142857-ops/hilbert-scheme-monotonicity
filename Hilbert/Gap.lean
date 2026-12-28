import Hilbert.Obstruction
import Hilbert.Outstanding

/-! The exact numerical deficit sufficient for the remaining range.
The final implication is a reduction. Its premise is not yet formalized. -/
noncomputable section
namespace Hilbert
open Module

def deficit (m l : ℕ) (I : Ideal R) :=
  2*(m*l-(finrank ℂ (PlaneEnd I) + penalty m)) +
    finrank ℂ (LinearMap.range (obstruction I))

theorem exact_deficit {m l : ℕ} {I : Ideal R} (hi : InClass m l I) :
    T I + 2*penalty m + deficit m l I = (2*m+1)*l := by
  letI := hi.finite
  have h := tangent_obstruction I
  rw [hi.length] at h
  have hp := plane_penalty hi
  unfold deficit
  rw [add_mul,mul_assoc,one_mul]
  omega

def GapBound : Prop :=
  ∀ m d k p : ℕ, 4 ≤ m → m+1 ≤ d → 4*(d-(m+1))*d < (m+1)^2 →
    k < m+1 → p+k ≤ d → ¬ TiedOrBetter m d k p →
    (∀ a, m ≤ a → sizeB (m+1) d k+p ≠ vol m a) →
    ∀ I, InClass m (sizeB (m+1) d k+p) I →
      (2*m+1)*(sizeB (m+1) d k+p) + 2*penalty (m+1) + k*(m+1-k)*(m+3) <
        (2*(m+1)+1)*sizeB (m+1) d k + 3*p + 2*penalty m +
          deficit m (sizeB (m+1) d k+p) I

theorem sufficient (bound : GapBound) : MaximumConjecture := by
  apply final_reduction.mpr
  intro m d k p hm hd hq hk hp ht hn
  apply ((step_iff_rank _ _).trans (staircase_iff _ _)).mp
  intro I hi
  have h₁ := exact_deficit hi
  have h₂ := comparison_lower (show 2 ≤ m+1 by omega) hd hk p
  have h₃ := bound m d k p hm hd hq hk hp ht hn I hi
  rw [show m+1+2 = m+3 by omega] at h₂
  refine ⟨_,(stairs_borel (by omega) hd hk.le p).ideal,?_⟩
  omega
end Hilbert
