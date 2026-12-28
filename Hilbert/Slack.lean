import Hilbert.Layers
namespace Hilbert
variable {m r d k c p : ℕ}

set_option maxHeartbeats 1600000 in
theorem slack (hm : 1 ≤ m) (hd : m+1 ≤ d) (_hk : k ≤ m+1) (hp : p+k ≤ d) :
    let r := m+1
    let c := d-r
    4*(countB r d k p + 2*penalty m) + r^3 + 2*r*r*(2*k+2) + 6*k =
      4*(2*m+1)*(sizeB r d k+p) + 8*(m-1)*(d-(p+k)) +
      r*((2*k+2)^2+r^2) + 2*r*c*(c+r) + 16*r+16*c+2*k^2+4*c*k := by
  obtain ⟨c,rfl⟩ := Nat.exists_eq_add_of_le hd
  let r := m+1
  let d := m+1+c
  have h₁ := margin (m := m) (d := d) (by unfold d; omega)
  have h₂ := width_formula (show 1 ≤ r by omega) (show r ≤ d by unfold d r; omega)
  have h₃ := width_formula (show 1 ≤ r by omega) (show r ≤ d+1 by unfold d r; omega)
  have h₄ := sizeB_formula (show k ≤ d by unfold d; omega) r
  have a := congrArg (fun x => x*(k+1)) h₂
  have b := congrArg (fun x => x*k) h₃
  have e := congrArg (fun x => x*(2*m+1)) h₄
  have f := congrArg (fun x => x*(m-1)) (Nat.sub_add_cancel hp)
  have g := congrArg (fun x => x*(d-(p+k))) (Nat.sub_add_cancel hm)
  have g' := congrArg (fun x => x*(p+k)) (Nat.sub_add_cancel hm)
  have g'' := congrArg (fun x => x*d) (Nat.sub_add_cancel hm)
  dsimp only [r,d,countB] at h₁ a b e f g g' g'' ⊢
  rw [Nat.add_sub_cancel_left] at h₁ ⊢
  linarith only [h₁,a,b,e,f,g,g',g'']

theorem cross_le (a b : ℕ) : 2*a*b ≤ b^2+a^2 := by
  rcases le_total a b with h|h
  · obtain ⟨c,rfl⟩ := Nat.exists_eq_add_of_le h
    linarith only [Nat.zero_le (c^2)]
  · obtain ⟨c,rfl⟩ := Nat.exists_eq_add_of_le h
    linarith only [Nat.zero_le (c^2)]

theorem wins (hm : 1 ≤ m) (hd : m+1 ≤ d) (hk : k ≤ m+1) (hp : p+k ≤ d)
    (h : (m+1)^3 + 6*k < 2*(m+1)*(d-(m+1))*d + 16*(m+1)+16*(d-(m+1))+2*k^2+4*(d-(m+1))*k) :
    (2*m+1)*(sizeB (m+1) d k+p) < countB (m+1) d k p + 2*penalty m := by
  have he := slack hm hd hk hp
  dsimp only at he
  rw [Nat.sub_add_cancel hd] at he
  have hi : 2*(m+1)*(2*k+2) ≤ (2*k+2)^2+(m+1)^2 := cross_le _ _
  have hi' := Nat.mul_le_mul_left (m+1) hi
  have hz := Nat.zero_le (8*(m-1)*(d-(p+k)))
  linarith only [he,hi',hz,h]

theorem quadratic_wins (hm : 1 ≤ m) (hd : m+1 ≤ d) (hk : k ≤ m+1) (hp : p+k ≤ d)
    (h : (m+1)^2 ≤ 2*(d-(m+1))*d) :
    (2*m+1)*(sizeB (m+1) d k+p) < countB (m+1) d k p + 2*penalty m := by
  apply wins hm hd hk hp
  have h' := Nat.mul_le_mul_left (m+1) h
  linarith only [h',hk,Nat.zero_le (d-(m+1)),Nat.zero_le (k^2),
    Nat.zero_le ((d-(m+1))*k),hm]

theorem two_wins (hd : 3 ≤ d) (hk : k < 3) (hp : p+k ≤ d) :
    5*(sizeB 3 d k+p) < countB 3 d k p + 2*penalty 2 := by
  apply wins (m := 2) (by omega) hd hk.le hp
  have h₁ := Nat.zero_le (2*(2+1)*(d-(2+1))*d)
  have h₂ := Nat.zero_le (4*(d-(2+1))*k)
  omega
end Hilbert
