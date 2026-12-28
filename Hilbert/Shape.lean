import Hilbert.Plane
/-! A Borel comparison ideal with standard monomials 1, x, y, z, ..., z^(n-1). -/
noncomputable section
namespace Hilbert.Hook
open MvPolynomial Module
def exp3 (a b c : ℕ) : Exp := Finsupp.equivFunOnFinite.symm ![a,b,c]
@[simp] theorem exp0 (a b c : ℕ) : exp3 a b c 0 = a := rfl
@[simp] theorem exp1 (a b c : ℕ) : exp3 a b c 1 = b := rfl
@[simp] theorem exp2 (a b c : ℕ) : exp3 a b c 2 = c := rfl

def Big (n : ℕ) (a : Exp) : Prop :=
  2 ≤ a 0 + a 1 ∨ (1 ≤ a 0 + a 1 ∧ 1 ≤ a 2) ∨ n ≤ a 2

def J (n : ℕ) : Ideal R := Ideal.span (mon '' {a | Big n a})

variable {n : ℕ}

theorem mem (p : R) : p ∈ J n ↔ ∀ a ∈ p.support, Big n a := by
  unfold J mon
  rw [mem_ideal_span_monomial_image]
  refine forall_congr' fun a => forall_congr' fun _ => ?_
  constructor
  · rintro ⟨b,hb,hle⟩
    change Big n b at hb
    have h₀ := hle 0
    have h₁ := hle 1
    have h₂ := hle 2
    unfold Big at *
    omega
  · exact fun h => ⟨a,h,le_rfl⟩

theorem mon_mem (a : Exp) : mon a ∈ J n ↔ Big n a := by
  rw [mem]
  simp [mon, support_monomial]

theorem stable (hn : 2 ≤ n) (a : Exp) (i j : Fin 3) (hij : i < j)
    (h : mon (a + e j) ∈ J n) : mon (a + e i) ∈ J n := by
  rw [mon_mem] at h ⊢
  fin_cases i <;> fin_cases j <;> simp at hij
  all_goals simp [Big, e] at h ⊢; omega

def std (i : ℕ) : Exp :=
  exp3 (if i = 1 then 1 else 0) (if i = 2 then 1 else 0) (i-2)

theorem std_inj : Function.Injective std := by
  intro i j h
  have h₀ := DFunLike.congr_fun h 0
  have h₁ := DFunLike.congr_fun h 1
  have h₂ := DFunLike.congr_fun h 2
  simp [std] at h₀ h₁ h₂
  split_ifs at * <;> omega

theorem std_small (hn : 2 ≤ n) (i : Fin (n+2)) : ¬Big n (std i) := by
  simp [Big, std]
  split_ifs <;> omega

theorem small_std (a : Exp) (ha : ¬Big n a) : ∃ i : Fin (n+2), std i = a := by
  unfold Big at ha
  let j := if a 0 = 1 then 1 else if a 1 = 1 then 2 else if a 2 = 0 then 0 else a 2 + 2
  have hj : j < n+2 := by unfold j; split_ifs <;> omega
  refine ⟨⟨j,hj⟩, ?_⟩
  apply Finsupp.ext
  intro k
  by_cases h : a 0 = 1
  · fin_cases k <;> simp [std,j,h] <;> omega
  by_cases g : a 1 = 1
  · fin_cases k <;> simp [std,j,h,g] <;> omega
  by_cases r : a 2 = 0
  · fin_cases k <;> simp [std,j,h,g,r] <;> omega
  fin_cases k <;> simp [std,j,h,g,r] <;> omega

abbrev B (n : ℕ) := A (J n)
abbrev mbar (n : ℕ) (a : Exp) : B n := q (J n) (mon a)

def coeffs (n : ℕ) : R →ₗ[ℂ] (Fin (n+2) → ℂ) :=
  LinearMap.pi fun i => lcoeff ℂ (std i.val)

theorem coeff_zero (hn : 2 ≤ n) (p : R) : coeffs n p = 0 ↔ p ∈ J n := by
  rw [mem]
  constructor
  · intro h a ha
    by_contra hc
    obtain ⟨i,rfl⟩ := small_std a hc
    exact (mem_support_iff.mp ha) (congrFun h i)
  · intro h
    funext i
    change coeff (std i.val) p = 0
    by_contra hc
    exact std_small hn i (h _ (mem_support_iff.mpr hc))

def coords (hn : 2 ≤ n) : B n →ₗ[ℂ] (Fin (n+2) → ℂ) :=
  ((J n).restrictScalars ℂ).liftQ (coeffs n) (fun p h => (coeff_zero hn p).mpr h)

theorem coord_mon (hn : 2 ≤ n) (a : Exp) (i : Fin (n+2)) :
    coords hn (mbar n a) i = if a = std i.val then 1 else 0 := by
  change coeff (std i.val) (mon a) = _
  rw [mon, coeff_monomial]

theorem coord_std (hn : 2 ≤ n) (j : ℕ) (i : Fin (n+2)) :
    coords hn (mbar n (std j)) i = if j = i.val then 1 else 0 := by
  simp only [coord_mon, std_inj.eq_iff]

theorem coords_bij (hn : 2 ≤ n) : Function.Bijective (coords hn) := by
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro a h
    obtain ⟨p,rfl⟩ := q_surj (J n) a
    apply (q_eq _ _).mpr
    exact (coeff_zero hn p).mp h
  · intro f
    refine ⟨∑ i : Fin (n+2), f i • mbar n (std i.val), ?_⟩
    funext i
    simp [map_sum, Finset.sum_apply, coord_std, ← Fin.ext_iff]

theorem inClass (hn : 2 ≤ n) : InClass 2 (n+2) (J n) where
  monomial p hp a ha := (mon_mem _).mpr ((mem p).mp hp a ha)
  stable := stable hn
  power := by
    rw [X_pow_eq_monomial]
    apply (mon_mem _).mpr
    simp [Big]
  least k hk := by
    rw [X_pow_eq_monomial]
    intro h
    have hh := (mon_mem _).mp h
    simp [Big] at hh
    omega
  finite := Module.Finite.of_injective _ (coords_bij hn).1
  length := by
    rw [(LinearEquiv.ofBijective _ (coords_bij hn)).finrank_eq, finrank_pi, Fintype.card_fin]
end Hilbert.Hook
