import Hilbert.Corners
import Hilbert.Extra

/-! Three families of independent directions from a prolonged z-column. -/
noncomputable section
namespace Hilbert
open Hook MvPolynomial
variable {r d k p : ℕ}

def tip (d k p : ℕ) (i : Fin 3) : Exp :=
  match i with
  | 0 => exp3 0 0 (level d k 0 + p)
  | 1 => exp3 1 0 (level d k 1 - 1)
  | 2 => exp3 0 1 (level d k 0 - 1)

theorem tip_spec (hd : 2 ≤ d) (i : Fin 3) :
    let g := tip d k p i
    g 0 + g 1 ≤ 1 ∧ g 0 + g 1 + g 2 = roof d k p (g 0) (g 1) := by
  fin_cases i <;> simp [tip,roof,level] <;> split_ifs <;> omega

theorem tip_uniq (i j : Fin 3) (h₁ : tip d k p i 0 = tip d k p j 0)
    (h₂ : tip d k p i 1 = tip d k p j 1) : i = j := by
  fin_cases i <;> fin_cases j <;> simp [tip] at *

def colDir (U : Finset Exp) (g : Exp) (b : ℕ) (a : Exp) : A (outside U) :=
  if a 0 = g 0 ∧ a 1 = g 1 then q (outside U) (mon (exp3 0 0 (b+(a 2-g 2)))) else 0

theorem mmul (U : Finset Exp) (i : Fin 3) (a : Exp) :
    q (outside U) (X i) * q (outside U) (mon a) = q (outside U) (mon (a+e i)) := by
  rw [← map_mul,mul_comm,mon,mon,e,monomial_add_single,pow_one]

theorem col_shift (hr : 2 ≤ r) (hd : r ≤ d) (hk : k ≤ r)
    (g : Exp) (h : g 0 + g 1 ≤ 1 ∧ g 0 + g 1 + g 2 = roof d k p (g 0) (g 1))
    (b : ℕ) (hb : level d k 0 ≤ b+1) (a : Exp) (ha : a ∉ stairs r d k p) (i : Fin 3) :
    colDir (stairs r d k p) g b (a + e i) =
       q (outside (stairs r d k p)) (X i) * colDir (stairs r d k p) g b a := by
  have hr' : 1 ≤ r := by omega
  have hu := stairs_borel hr' hd hk p
  rw [below hr' hk] at ha
  have hg : a 0 = g 0 → a 1 = g 1 → g 2 ≤ a 2 := by
    intro h₁ h₂
    rw [h₁,h₂] at ha
    omega
  by_cases hi : i = 2
  · subst i
    simp [colDir,e]
    split_ifs with h1
    · erw [mmul,exp_add_z,show b+(a 2+1-g 2) = b+(a 2-g 2)+1 by
        have := hg h1.1 h1.2; omega]
      rfl
    · simp
  have h0 : (a + e i) 0 + (a + e i) 1 = a 0 + a 1 + 1 ∧ (a + e i) 2 = a 2 := by
    fin_cases i <;> simp [e] at * <;> omega
  have kill : ∀ t : ℕ, b ≤ t →
      q (outside (stairs r d k p)) (X i) *
        q (outside (stairs r d k p)) (mon (exp3 0 0 t)) = 0 := by
    intro t ht
    rw [mmul,q_eq,outside_mon hu.down,below hr' hk]
    fin_cases i <;> simp [e,roof,level] at hi hb ⊢ <;> split_ifs at * <;> omega
  unfold colDir
  split_ifs with hc hc' hc'
  · exact (by omega : False).elim
  · rw [mul_zero,q_eq,outside_mon hu.down,below hr' hk]
    have haz : a 0 = 0 ∧ a 1 = 0 := by omega
    rw [haz.1,haz.2] at ha
    have hg' : g 0 + g 1 = 1 := by omega
    have hl : level d k (g 0) ≤ level d k 0 := by unfold level; split_ifs <;> omega
    simp [roof,hg'] at h ha ⊢
    omega
  · exact (kill _ (by omega)).symm
  · simp

def indexZ (d k : ℕ) (n : Fin p) := level d k 0 - 1 + n.val

theorem tail_surj (hr : 2 ≤ r) (hd : r ≤ d) (hk : k ≤ r)
    (ha : ∀ j : Fin 3 × Fin p, tip d k p j.1 ∉ stairs r d k p)
    (hb : ∀ j : Fin 3 × Fin p, exp3 0 0 (indexZ d k j.2) ∈ stairs r d k p) :
    Function.Surjective (row (stairs_borel (by omega : 1 ≤ r) hd hk p)
      (fun j : Fin 3 × Fin p => tip d k p j.1)
      (fun j => exp3 0 0 (indexZ d k j.2)) ha hb) := by
  apply row_surj _ _ _ _ _ (fun j => colDir _ (tip d k p j.1) (indexZ d k j.2))
  · intro j
    exact col_shift hr hd hk _ (tip_spec (by omega) _) _ (by unfold indexZ; omega)
  intro j u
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

end Hilbert
