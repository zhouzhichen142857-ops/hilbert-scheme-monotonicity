import Hilbert.Intervals

/-! Adding the minimal generator x^r accounts for the last free socle values. -/
noncomputable section
namespace Hilbert
open Hook
variable {r d : ℕ}

def edgePlus (p : ℕ) : Option (Rim r (d+1)) → Exp
  | none => exp3 r 0 0
  | some u => edge p u

theorem sharp_lower (hr : 1 ≤ r) (hd : r ≤ d) (p : ℕ) :
    (widthSum r (d+1)+1)*widthSum r d ≤ T (outside (filled r d p)) := by
  let g := edgePlus (r := r) (d := d) p
  have hi : Function.Injective g := by
    intro a b h
    cases a <;> cases b
    · rfl
    · rename_i u
      have h₀ : r = u.1.val := DFunLike.congr_fun h 0
      omega
    · rename_i u
      have h₀ : u.1.val = r := DFunLike.congr_fun h 0
      omega
    · exact congrArg some ((edge_inj p) h)
  have hg : ∀ j, g j ∉ filled r d p := by
    rintro (_|j)
    · change exp3 r 0 0 ∉ _
      rw [mem_filled]
      simp
      omega
    · exact generator_out p j
  have hm : ∀ j a i, g j = a + e i → a ∈ filled r d p := by
    rintro (_|j) a i he
    · change exp3 r 0 0 = a + e i at he
      have h₀ := DFunLike.congr_fun he 0
      have h₁ := DFunLike.congr_fun he 1
      have h₂ := DFunLike.congr_fun he 2
      rw [mem_filled]
      fin_cases i <;> simp [e] at h₀ h₁ h₂; omega
    · exact generator_min p j a i he
  have h := socle_bound (filled_borel hr hd p) g (edge p) hi (edge_inj p) hg hm
    (socle_in p) (socle_max p)
  rw [Fintype.card_option] at h
  exact h

theorem sharp_step {m p : ℕ} (hd : m+1 ≤ d)
    (hp : 2*(2*m+1)*p < (m+1)*(d-(m+1)+1)*(d+1) + 2*widthSum (m+1) d) :
    Step m (vol (m+1) d+p) := by
  intro I hi
  have h₁ := uniform_upper hi
  rw [mul_add] at h₁
  have h₂ := sharp_lower (show 1 ≤ m+1 by omega) hd p
  rw [add_mul,one_mul] at h₂
  have h₃ := margin hd
  rw [mul_assoc 2 (2*m+1)] at h₃ hp
  refine ⟨_, (filled_borel (by omega) hd p).ideal, ?_⟩
  omega

theorem at_simplex (hr : 1 ≤ r) :
    M r (vol r r) = (widthSum r (r+1)+1) * widthSum r r := by
  have hi := (filled_borel hr (le_refl r) 0).ideal
  have hl := (sharp_lower hr (le_refl r) 0).trans (le_maximum hi)
  refine le_antisymm ?_ hl
  obtain ⟨I,hI,he⟩ := attained (m := r) (l := vol r r) ⟨_,hi⟩
  rw [← he]
  have hu := uniform_upper hI
  have hw := widths_mul hr (le_refl r)
  have h₁ := width_formula hr (le_refl r)
  have hv := vol_first r
  have hv' := congrArg (fun t => t*(2*r+1)) hv
  dsimp only at hv'
  have hp := penalty_formula r
  linarith only [hu,hw,h₁,hv',hp]
end Hilbert
