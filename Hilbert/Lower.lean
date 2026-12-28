import Hilbert.Slab
import Hilbert.Socle

noncomputable section
namespace Hilbert
open Module Hook
abbrev Rim (r d : ℕ) := (Σ i : Fin r, Fin (d-i.val))
def widthSum (r d : ℕ) := Fintype.card (Rim r d)
variable {r d : ℕ}

def edge (p : ℕ) (u : Rim r d) :=
  exp3 u.1.val u.2.val
    (if u.1.val + u.2.val = 0 then d+p-1 else d-u.1.val-u.2.val-1)

theorem edge_inj (p : ℕ) : Function.Injective (edge (r := r) (d := d) p) := by
  intro a b h
  have h0 : a.1.val = b.1.val := DFunLike.congr_fun h 0
  have h1 : a.2.val = b.2.val := DFunLike.congr_fun h 1
  exact Sigma.ext (Fin.ext h0) ((Fin.heq_ext_iff (by rw [h0])).mpr h1)

theorem edge_spec (p : ℕ) (u : Rim r d) :
    let a := edge p u
    a 0 < r ∧ ((a 0 + a 1 = 0 ∧ a 2+1 = d+p) ∨
      (0 < a 0 + a 1 ∧ a 0 + a 1 + a 2 + 1 = d)) := by
  have h := u.2.isLt
  simp only [edge,exp0,exp1,exp2]
  split_ifs <;> omega

theorem generator_out (p : ℕ) (u : Rim r (d+1)) : edge p u ∉ filled r d p := by
  have h := edge_spec p u
  dsimp only at h
  rw [mem_filled]
  omega

theorem generator_min (p : ℕ) (u : Rim r (d+1)) (a : Exp) (i : Fin 3)
    (he : edge p u = a + e i) : a ∈ filled r d p := by
  have h := edge_spec p u
  rw [he] at h
  rw [mem_filled]
  fin_cases i <;> simp [e] at h <;> omega

theorem socle_in (p : ℕ) (u : Rim r d) : edge p u ∈ filled r d p := by
  have h := edge_spec p u
  dsimp only at h
  rw [mem_filled]
  omega

theorem socle_max (p : ℕ) (u : Rim r d) (i : Fin 3) : edge p u + e i ∉ filled r d p := by
  have h := edge_spec p u
  dsimp only at h
  rw [mem_filled]
  fin_cases i <;> simp [e] <;> omega

theorem filled_lower (hr : 1 ≤ r) (hd : r ≤ d) (p : ℕ) :
    widthSum r (d+1) * widthSum r d ≤ T (outside (filled r d p)) :=
  socle_bound (filled_borel hr hd p) (edge p) (edge p) (edge_inj p) (edge_inj p)
    (generator_out p) (generator_min p) (socle_in p) (socle_max p)

theorem width_formula (hr : 1 ≤ r) (hd : r ≤ d) :
    2*widthSum r d + r*r = 2*r*d + r := by
  have h : widthSum r d + (∑ i : Fin r, i.val) = r*d := by
    unfold widthSum Rim
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fin,← Finset.sum_add_distrib]
    have ha (i : Fin r) : d - i.val + i.val = d := Nat.sub_add_cancel (by omega)
    simp [ha]
  rw [Fin.sum_univ_eq_sum_range (fun i => i)] at h
  have hs := Finset.sum_range_id_mul_two r
  have ht : r*(r-1) + r = r*r := by
    rw [← Nat.mul_succ, show (r-1).succ = r by omega]
  linarith
end Hilbert
