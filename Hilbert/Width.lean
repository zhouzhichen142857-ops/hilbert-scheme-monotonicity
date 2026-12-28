import Hilbert.Borel
import Hilbert.Centralizer

/-! A plane endomorphism sends x^i to a class with no terms of degree < i.
Multiplication by the first vanishing power of y in slice i detects these terms. -/
noncomputable section
namespace Hilbert
open Module MvPolynomial Hook
variable {I : Ideal R} {m l : ℕ}

theorem move_all (hi : InClass m l I) (w x y z : ℕ)
    (h : mon (exp3 x (w+y) z) ∈ I) :
    mon (exp3 (x+y+z) w 0) ∈ I := by
  induction z generalizing x with
  | succ z ih =>
    rw [← exp_add_z] at h
    have h' := hi.stable _ 0 2 (by decide) h
    rw [exp_add_x] at h'
    rw [show x+y+(z+1) = x+1+y+z by omega]
    exact ih _ h'
  | zero =>
    induction y generalizing x with
    | zero => exact h
    | succ y ih =>
      rw [← Nat.add_assoc, ← exp_add_y] at h
      have h' := hi.stable _ 0 1 (by decide) h
      rw [exp_add_x] at h'
      rw [show x+(y+1)+0 = x+1+y+0 by omega]
      exact ih _ h'

theorem as_xy (x y : ℕ) :
    mon (exp3 x y 0) = (X 0:R)^x * (X 1:R)^y := by
  have he : exp3 x y 0 = Finsupp.single 0 x + Finsupp.single 1 y := by
    apply Finsupp.ext
    intro i
    fin_cases i <;> simp
  rw [mon,he,monomial_add_single, ← X_pow_eq_monomial]

theorem first_y (hi : InClass m l I) (i : Fin m) :
    ∃ w : ℕ, mon (exp3 i.val (w+1) 0) ∈ I ∧ mon (exp3 i.val w 0) ∉ I := by
  classical
  have he : ∃ k : ℕ, mon (exp3 i.val k 0) ∈ I := by
    obtain ⟨U,hu,rfl⟩ := extract hi
    obtain ⟨k,hk⟩ := (U.image (fun a => a 1)).exists_notMem
    refine ⟨k,(outside_mon hu.down _).mpr (fun h => hk ?_)⟩
    exact Finset.mem_image.mpr ⟨_,h,rfl⟩
  have hy := Nat.find_spec he
  have hn : Nat.find he ≠ 0 := by
    intro h
    rw [h,as_xy,pow_zero,mul_one] at hy
    exact hi.least i.val i.isLt hy
  refine ⟨Nat.find he - 1, ?_, Nat.find_min he (by omega)⟩
  rwa [Nat.sub_add_cancel (by omega : 1 ≤ Nat.find he)]

theorem survives (hi : InClass m l I) (i w : ℕ) (hw : mon (exp3 i w 0) ∉ I)
    (a : Exp) (ha : a ∈ simplex i) : mon (a + Finsupp.single 1 (w+1)) ∉ I := by
  rw [mem_simplex] at ha
  intro h
  have he : a + Finsupp.single 1 (w+1) = exp3 (a 0) (w+(a 1+1)) (a 2) := by
    apply Finsupp.ext
    intro j
    fin_cases j <;> simp; omega
  rw [he] at h
  have hb := move_all hi w _ _ _ h
  apply standard_down _ _ _ hw hb
  intro j
  fin_cases j <;> simp; omega

theorem commute_pow (F : PlaneEnd I) (w : ℕ) (a : A I) :
    F.val (q I ((X 1)^w) * a) = q I ((X 1)^w) * F.val a := by
  induction w with
  | zero => simp
  | succ w ih =>
    rw [pow_succ',map_mul (q I),mul_assoc,mul_assoc]
    have hc := ((central_iff _ _ _).mp F.property).1
    have hh (b : A I) : F.val (q I (X 1) * b) = q I (X 1) * F.val b :=
      DFunLike.congr_fun hc b
    rw [hh,ih]

theorem vanishing (hi : InClass m l I) (F : PlaneEnd I) (i : Fin m)
    (p : R) (hp : q I p = F.val (q I ((X 0)^i.val))) :
    projection (simplex i.val) p = 0 := by
  obtain ⟨w,hy,hw⟩ := first_y hi i
  rw [as_xy] at hy
  have ht : p * (X 1)^(w+1) ∈ I := by
    apply (q_eq I _).mp
    rw [map_mul (q I), hp, mul_comm, ← commute_pow, ← map_mul (q I),mul_comm,
      (q_eq I _).mpr hy,map_zero]
  apply (proj_zero p).mpr
  intro a ha hs
  apply survives hi _ _ hw a hs
  apply hi.monomial _ ht
  rw [mem_support_iff, X_pow_eq_monomial, coeff_mul_monomial, mul_one]
  exact mem_support_iff.mp ha
end Hilbert
