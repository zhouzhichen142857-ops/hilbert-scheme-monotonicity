import Hilbert.Rigid

noncomputable section
namespace Hilbert
open Hook MvPolynomial
variable {I : Ideal R} {m l : ℕ}

/-- Even a deficit of one in the uniform estimate forces the whole shape. -/
theorem near_equality (hi : InClass m l I) (hm : 2 ≤ m)
    (ht : (2*m+1)*l < T I + 2*penalty m + 2) :
    ∃ d, m ≤ d ∧ l = vol m d ∧ I = outside (slab m d) := by
  classical
  obtain ⟨U,hu,rfl⟩ := extract hi
  have hf := full_plane hi ht
  have hz : ∃ d : ℕ, mon (exp3 0 0 d) ∈ outside U := by
    obtain ⟨k,hk⟩ := (U.image (fun a => a 2)).exists_notMem
    refine ⟨k,(outside_mon hu.down _).mpr (fun h => hk ?_)⟩
    exact Finset.mem_image.mpr ⟨_,h,rfl⟩
  let d := Nat.find hz
  have hd : mon (exp3 0 0 d) ∈ outside U := Nat.find_spec hz
  have hmd : m ≤ d := by
    by_contra h
    exact hi.least (0+0+d) (by omega) (pure_of_mem hi _ _ _ hd)
  have hs : U = slab m d := by
    ext a
    rw [mem_slab]
    constructor
    · intro ha
      have hn := (outside_mon hu.down _).not.mpr (not_not.mpr ha)
      constructor
      · by_contra h
        have hh : mon (exp3 0 0 (a 2+a 0+a 1)) ∈ outside U := by
          by_contra hc
          exact standard_down _ _ (by intro i; fin_cases i <;> simp; omega) hc hd
        have he := from_z hi _ _ _ hh
        rw [exp_eq] at he
        exact hn he
      · by_contra h
        have hle : Finsupp.single 0 m ≤ a := by
          intro i
          fin_cases i <;> simp; omega
        exact hu.stop (hu.down _ _ hle ha)
    · rintro ⟨hdeg,hx⟩
      by_contra ha
      have hh := (outside_mon hu.down a).mpr ha
      have hh' : mon (exp3 (a 0) (a 1) (a 2)) ∈ outside U := by rwa [exp_eq]
      have hz' := y_to_z hi hf hm (x_to_z hi hf hx hh')
      exact Nat.find_min hz (show a 2+a 0+a 1 < d by omega) hz'
  exact ⟨d,hmd,hu.size.symm.trans (congrArg Finset.card hs),congrArg outside hs⟩

theorem strict_upper (hi : InClass m l I) (hm : 2 ≤ m) (hn : ∀ d, m ≤ d → l ≠ vol m d) :
    T I + 2*penalty m + 2 ≤ (2*m+1)*l := by
  by_contra! h
  obtain ⟨d,hd,he,_⟩ := near_equality hi hm h
  exact hn _ hd he

theorem upper28 (hi : InClass 3 28 I) : T I ≤ 184 := by
  have hn (d : ℕ) (_hd : 3 ≤ d) : 28 ≠ vol 3 d := by
    have h₁ := vol_formula (show 3 ≤ 4 by decide)
    have h₂ := vol_formula (show 3 ≤ 5 by decide)
    rcases le_or_gt d 4 with h|h
    · have := vol_mono (r := 3) h
      omega
    · have := vol_mono (r := 3) (show 5 ≤ d by omega)
      omega
  have h := strict_upper hi (by decide) hn
  have hp := penalty_formula 3
  omega
end Hilbert
