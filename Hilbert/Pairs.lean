import Hilbert.Root
namespace Hilbert
noncomputable section
open Hook MvPolynomial
variable {r d k p : ℕ}

abbrev First (k p : ℕ) := Rim k k ⊕ Fin 3 × Fin p
def a1 (d : ℕ) : First k p → Exp := Sum.elim (midA d) (fun j => tip d k p j.1)
def b1 (d : ℕ) : First k p → Exp := Sum.elim (midB d p) (fun j => exp3 0 0 (indexZ d k j.2))
def a2 (_ : Root r d k) := exp3 r 0 0

theorem first_out (hr : 2 ≤ r) (hd : r ≤ d) (hk : k < r) (j : First k p) :
    a1 d j ∉ stairs r d k p := by
  cases j with
  | inl j => exact mid_out hr hd hk j
  | inr j =>
    change tip d k p j.1 ∉ _
    rw [below (by omega : 1 ≤ r) hk.le]
    have h := tip_spec (k := k) (p := p) (show 2 ≤ d by omega) j.1
    dsimp only at h
    omega

theorem first_inner (hr : 2 ≤ r) (hd : r ≤ d) (hk : k < r) (j : First k p) :
    let a := b1 d j
    a 0 < r ∧ a 0+a 1+a 2 + 1 < roof d k p (a 0) (a 1) := by
  cases j with
  | inl j => exact mid_inner hd hk j p
  | inr j =>
    have h0 : 1 ≤ level d k 0 := by unfold level; split <;> omega
    simp [b1,indexZ,roof]
    omega

theorem first_in (hr : 2 ≤ r) (hd : r ≤ d) (hk : k < r) (j : First k p) :
    b1 d j ∈ stairs r d k p := by
  rw [below (by omega : 1 ≤ r) hk.le]
  have h := first_inner hr hd hk j
  dsimp only at h
  omega

theorem second_out (hr : 2 ≤ r) (hk : k < r) (j : Root r d k) :
    a2 j ∉ stairs r d k p := by
  rw [below (by omega : 1 ≤ r) hk.le]
  simp [a2]

theorem second_in (hr : 2 ≤ r) (hk : k < r) (j : Root r d k) :
    rootB p j ∈ stairs r d k p := by
  rw [below (by omega : 1 ≤ r) hk.le]
  have h := root_inner j p
  dsimp only at h
  omega

theorem vanishes_mid (hr : 2 ≤ r) (hd : r ≤ d) (hk : k < r) (j : Fin 3 × Fin p)
    (u : Rim k k) :
    coordinates (stairs_borel (by omega : 1 ≤ r) hd hk.le p).down
      (colDir (stairs r d k p) (tip d k p j.1) (indexZ d k j.2) (midA d u))
      ⟨midB d p u,first_in hr hd hk (.inl u)⟩ = 0 := by
  unfold colDir
  split_ifs with ha
  · have h := tip_spec (k := k) (p := p) (show 2 ≤ d by omega) j.1
    dsimp only at h
    have hk1 : k = 1 := by
      simp only [midA,exp0,exp1] at ha
      have := u.1.isLt
      omega
    change coeff (midB d p u) (monomial
      (exp3 0 0 (indexZ d k j.2 + (midA d u 2-tip d k p j.1 2))) 1) = 0
    rw [coeff_monomial,if_neg]
    intro he
    have hh := DFunLike.congr_fun he 2
    have hh' := u.2.isLt
    simp [indexZ,midA,midB,midV,level,hk1] at hh
    omega
  · simp

theorem first_surj (hr : 2 ≤ r) (hd : r ≤ d) (hk : k < r) (p : ℕ) :
    Function.Surjective (row (stairs_borel (by omega : 1 ≤ r) hd hk.le p)
      (a1 d) (b1 d) (first_out hr hd hk) (first_in hr hd hk)) := by
  let hu := stairs_borel (by omega : 1 ≤ r) hd hk.le p
  have ha := fun j : Rim k k => first_out (p := p) hr hd hk (.inl j)
  have hb := fun j : Rim k k => first_in (p := p) hr hd hk (.inl j)
  have hc := fun j : Fin 3 × Fin p => first_out hr hd hk (.inr j)
  have hf := fun j : Fin 3 × Fin p => first_in hr hd hk (.inr j)
  apply combine hu (midA d) (midB d p) (fun j : Fin 3 × Fin p => tip d k p j.1)
    (fun j => exp3 0 0 (indexZ d k j.2)) ha hb hc hf
  · exact x_surj hu k (d-k) (midV p) _ _ (fun _ => rfl) (fun _ => rfl)
      (mid_inj d p) ha hb (mid_cross hr hd hk)
  apply independent hu _ _ _ _ ha hb hc hf (fun j => colDir _ (tip d k p j.1) (indexZ d k j.2))
  · intro j
    exact col_shift hr hd hk.le _ (tip_spec (by omega) _) _ (by unfold indexZ; omega)
  · intro j u
    simp only [a1,b1,Sum.elim_inr]
    by_cases ht : j.1 = u.1
    · simp only [colDir,ht, and_self,if_true,Nat.sub_self,add_zero]
      change coeff (exp3 0 0 (indexZ d k u.2)) (monomial (exp3 0 0 (indexZ d k j.2)) 1) = _
      have he : exp3 0 0 (indexZ d k j.2) = exp3 0 0 (indexZ d k u.2) ↔ j = u := by
        constructor
        · intro h
          have h' : indexZ d k j.2 = indexZ d k u.2 := DFunLike.congr_fun h 2
          exact Prod.ext ht (Fin.ext (Nat.add_left_cancel h'))
        · rintro rfl; rfl
      simp [coeff_monomial,he]
    · have hn : j ≠ u := fun h => ht (congrArg Prod.fst h)
      have hf : ¬(tip d k p u.1 0 = tip d k p j.1 0 ∧ tip d k p u.1 1 = tip d k p j.1 1) :=
        fun h => ht (tip_uniq _ _ h.1 h.2).symm
      simp [colDir,hf,hn]
  · exact vanishes_mid hr hd hk
end
end Hilbert
