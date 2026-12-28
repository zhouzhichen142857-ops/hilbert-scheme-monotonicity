import Mathlib.Tactic.NormNum
import Hilbert.Arrows
import Hilbert.Bound
/-! A surjective coordinate projection from the tangent space. -/
noncomputable section
namespace Hilbert.Hook
open Module MvPolynomial
variable {n k : ℕ}

theorem kills (i : Fin 3) (d j : ℕ)
    (h : Big n (std j + Finsupp.single i d)) :
    varQ n i ^ d * mbar n (std j) = 0 := by
  unfold varQ mbar
  rw [← map_pow, ← map_mul (q (J n)), q_eq, mul_comm, ← monomial_add_single]
  exact (mon_mem _).mpr h

theorem soc_kill (i : Fin 3) (a : Fin 2) :
    varQ n i * mbar n (std (a.val+1)) = 0 := by
  rw [← pow_one (varQ n i)]
  apply kills
  fin_cases i <;> fin_cases a <;> simp [Big,std]

theorem rad_kill (i : Fin 3) (hi : i < 2) (a : Fin (n+1)) :
    varQ n i * mbar n (std (a.val+1)) = 0 := by
  rw [← pow_one (varQ n i)]
  apply kills
  generalize a.val = j
  fin_cases i <;> simp at hi
  all_goals simp [Big,std]; split_ifs <;> omega

theorem high_kill (hn : 2 ≤ n) (d : ℕ) (hd : n-1 ≤ d) (a : Fin (n+1)) :
    Z n ^ d * mbar n (std (a.val+1)) = 0 := by
  apply kills
  generalize a.val = j
  simp [Big,std]
  split_ifs <;> omega

abbrev Data (k : ℕ) := Fin 3 → Fin k → ℂ

def fill (n : ℕ) (f : Data k) (j : ℕ) : B n :=
  ∑ a : Fin k, f ⟨j%3,Nat.mod_lt j (by decide)⟩ a • mbar n (std (a.val+1))

def pos (hk : k ≤ n+1) (i : Fin k) : Fin (n+2) := ⟨i.val+1, by omega⟩

theorem fill_coord (hn : 2 ≤ n) (hk : k ≤ n+1) (f : Data k) (j : Fin 3) (i : Fin k) :
    coords hn (fill n f j.val) (pos hk i) = f j i := by
  unfold fill
  have he : (⟨j.val%3,Nat.mod_lt j.val (by decide)⟩ : Fin 3) = j :=
    Fin.ext (Nat.mod_eq_of_lt j.isLt)
  rw [he]
  simp [map_sum, Finset.sum_apply,coord_std,pos, ← Fin.ext_iff]

def supply (hn : 2 ≤ n) (f : Data 2) (g : Data (n+1)) : Choices n where
  f := fill n f
  g := fill n g
  soc i j := by
    unfold fill
    rw [Finset.mul_sum]
    apply Finset.sum_eq_zero
    intro a _
    rw [mul_smul_comm, soc_kill, smul_zero]
  rad i hi j := by
    unfold fill
    rw [Finset.mul_sum]
    apply Finset.sum_eq_zero
    intro a _
    rw [mul_smul_comm, rad_kill i hi, smul_zero]
  high d hd j := by
    unfold fill
    rw [Finset.mul_sum]
    apply Finset.sum_eq_zero
    intro a _
    rw [mul_smul_comm, high_kill hn d hd, smul_zero]

def readValues (hn : 2 ≤ n) (hk : k ≤ n+1) (v : Fin 3 → J n) :
    Tangent (J n) →ₗ[ℂ] Data k where
  toFun t j i := coords hn (t (v j)) (pos hk i)
  map_add' s t := by
    funext j i
    simp
  map_smul' c t := by
    funext j i
    simp

def observe (hn : 2 ≤ n) : Tangent (J n) →ₗ[ℂ] Data 2 × Data (n+1) :=
  (readValues hn (by omega : 2 ≤ n+1) (fun i => ⟨mon (quad i),quad_mem i⟩)).prod
    (readValues hn le_rfl (fun i => ⟨mon (long n i), long_mem i⟩))

theorem observe_surj (hn : 2 ≤ n) : Function.Surjective (observe hn) := by
  rintro ⟨f,g⟩
  let v := supply hn f g
  refine ⟨v.tangent hn, Prod.ext ?_ ?_⟩
  · funext j i
    change coords hn (v.tangent hn ⟨mon (quad j),quad_mem j⟩) (pos (by omega) i) = f j i
    rw [v.quad_val]
    exact fill_coord hn _ f j i
  · funext j i
    change coords hn (v.tangent hn ⟨mon (long n j),long_mem j⟩) (pos le_rfl i) = g j i
    rw [v.long_val]
    exact fill_coord hn _ g j i

theorem data_rank (k : ℕ) : finrank ℂ (Data k) = 3*k := by
  unfold Data
  rw [finrank_pi_fintype]
  simp

theorem lower (hn : 2 ≤ n) : 3 * (n+2) + 3 ≤ T (J n) := by
  letI := (inClass hn).finite
  letI := finiteT (J n)
  have h := (observe hn).finrank_range_le
  rw [LinearMap.range_eq_top.mpr (observe_surj hn), finrank_top, finrank_prod, data_rank, data_rank] at h
  unfold T
  omega
end Hilbert.Hook

namespace Hilbert
theorem exponent_one (l : ℕ) (hl : 4 ≤ l) : Step 1 l := by
  obtain ⟨n,hn,rfl⟩ : ∃ n : ℕ, 2 ≤ n ∧ l = n+2 := ⟨l-2,by omega,by omega⟩
  intro I hI
  letI := hI.finite
  have h := plane_bound I (by simpa using hI.power)
  rw [hI.length] at h
  refine ⟨Hook.J n, Hook.inClass hn, ?_⟩
  have h' := Hook.lower hn
  omega
end Hilbert
