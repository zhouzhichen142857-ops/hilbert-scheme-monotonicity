import Hilbert.XDir
namespace Hilbert
noncomputable section
open Hook MvPolynomial
variable {r d k p : ℕ}

def midV (p : ℕ) (u : Rim k k) :=
  exp3 u.1.val u.2.val (k-(u.1.val+u.2.val+1) +
    if u.1.val+u.2.val = 0 ∧ 1 < k then p else 0)
def midB (d p : ℕ) (u : Rim k k) :=
  exp3 (midV p u 0) (midV p u 1) (d-k+midV p u 2)
def midA (d : ℕ) (_ : Rim k k) := exp3 k 0 (d-k)

theorem mid_inj (d p : ℕ) : Function.Injective (midB (k := k) d p) := by
  intro a b h
  have h0 : a.1.val = b.1.val := DFunLike.congr_fun h 0
  have h1 : a.2.val = b.2.val := DFunLike.congr_fun h 1
  exact Sigma.ext (Fin.ext h0) ((Fin.heq_ext_iff (by rw [h0])).mpr h1)

theorem mid_out (hr : 2 ≤ r) (hd : r ≤ d) (hk : k < r) (u : Rim k k) :
    midA d u ∉ stairs r d k p := by
  rw [below (by omega : 1 ≤ r) hk.le]
  have h := u.1.isLt
  simp [midA,roof,level]
  split_ifs <;> omega

theorem mid_inner (hd : r ≤ d) (hk : k < r) (u : Rim k k) (p : ℕ) :
    let a := midB d p u
    a 0 < r ∧ a 0+a 1+a 2 + 1 < roof d k p (a 0) (a 1) := by
  have hu := u.2.isLt
  simp only [midB,midV,exp0,exp1,exp2,roof,level]
  split_ifs <;> omega

theorem mid_cross (hr : 2 ≤ r) (_hd : r ≤ d) (hk : k < r)
    (j : Rim k k) (u : Exp) (hu : u ∉ stairs r d k p) (ht : u 0+1 = k) :
    exp3 (midV p j 0) (u 1+midV p j 1) (u 2+midV p j 2) ∉ stairs r d k p := by
  rw [below (by omega : 1 ≤ r) hk.le] at hu ⊢
  have hh := j.2.isLt
  have hu' : d+1+(if u 0+u 1 = 0 then p else 0) ≤ u 0+u 1+u 2 := by
    rw [roof,level,if_pos (show u 0 < k by omega)] at hu
    omega
  clear hu
  simp only [midV,exp0,exp1,exp2,roof,level,if_pos j.1.isLt]
  split_ifs at * <;> omega

abbrev Root (r d k : ℕ) := Σ j : Fin (d-r), Border r (r+j.val) k
def rootB (p : ℕ) (j : Root r d k) := corner p j.2

theorem root_spec (p : ℕ) (j : Root r d k) :
    let v := rootB p j
    v 0 < r ∧ v 0+v 1+v 2+1 = roof (r+j.1.val) k p (v 0) (v 1) :=
  corner_spec j.2 p

theorem root_inj (p : ℕ) : Function.Injective (rootB (r := r) (d := d) (k := k) p) := by
  rintro ⟨i,a⟩ ⟨j,b⟩ h
  have hi := root_spec (r := r) (d := d) (k := k) p ⟨i,a⟩
  have hj := root_spec (r := r) (d := d) (k := k) p ⟨j,b⟩
  dsimp only [roof,level] at hi hj
  rw [h] at hi
  have he : i = j := by apply Fin.ext; split_ifs at * <;> omega
  subst j
  exact congrArg (Sigma.mk i) (corner_inj p h)

theorem root_inner (j : Root r d k) (p : ℕ) :
    let v := rootB p j
    v 0 < r ∧ v 0+v 1+v 2 + 1 < roof d k p (v 0) (v 1) := by
  have h := root_spec p j
  have he := j.1.isLt
  dsimp only [roof,level] at h ⊢
  split_ifs at * <;> omega

theorem root_cross (hr : 2 ≤ r) (hk : k < r) (j : Root r d k)
    (a : Exp) (ha : a ∉ stairs r d k p) (ht : a 0+1 = r) :
    exp3 (rootB p j 0) (a 1+rootB p j 1) (a 2+rootB p j 2) ∉ stairs r d k p := by
  rw [below (by omega : 1 ≤ r) hk.le] at ha ⊢
  have hd : d ≤ a 0 + a 1 + a 2 := by
    unfold roof level at ha; split_ifs at ha <;> omega
  clear ha
  have h := root_spec p j
  simp only [exp0,exp1,exp2,roof,level] at h ⊢
  split_ifs at * <;> omega
end
end Hilbert
