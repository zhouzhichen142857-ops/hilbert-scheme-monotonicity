import Hilbert.BalLower

noncomputable section
namespace Hilbert
open Hook MvPolynomial
variable {r d k p t : ℕ} {U : Finset Exp} {D E : Type}

def xDir (U : Finset Exp) (t : ℕ) (v a : Exp) : A (outside U) :=
  if t ≤ a 0 then
    q (outside U) (mon (exp3 (a 0-t+v 0) (a 1+v 1) (a 2+v 2)))
  else 0

theorem x_rule {l : ℕ} (hu : Borel r l U) (t : ℕ) (v : Exp)
    (cross : ∀ a : Exp, a ∉ U → a 0+1 = t →
      exp3 (v 0) (a 1+v 1) (a 2+v 2) ∉ U)
    (a : Exp) (ha : a ∉ U) (i : Fin 3) :
    xDir U t v (a+e i) = q (outside U) (X i) * xDir U t v a := by
  unfold xDir
  by_cases h : t ≤ a 0
  · rw [if_pos h,if_pos (show t ≤ (a+e i) 0 from h.trans (by simp)),mmul]
    congr 2
    apply Finsupp.ext
    intro j
    fin_cases i <;> fin_cases j <;> simp [e] <;> omega
  rw [if_neg h,mul_zero]
  split_ifs with hg
  · have he : i = 0 ∧ a 0+1 = t := by fin_cases i <;> simp [e] at hg ⊢ <;> omega
    rw [he.1,q_eq,outside_mon hu.down]
    simpa [e,he.2] using cross a ha he.2
  · rfl

theorem x_surj {l : ℕ} [Fintype D] (hu : Borel r l U) (t z : ℕ) (v : D → Exp)
    (a : D → Exp) (b : D → Exp)
    (hg : ∀ j, a j = exp3 t 0 z)
    (ht : ∀ j, b j = exp3 (v j 0) (v j 1) (z+v j 2))
    (hinj : Function.Injective b)
    (ha : ∀ j, a j ∉ U) (hb : ∀ j, b j ∈ U)
    (cross : ∀ j, ∀ u : Exp, u ∉ U → u 0+1 = t →
      exp3 (v j 0) (u 1+v j 1) (u 2+v j 2) ∉ U) :
    Function.Surjective (row hu a b ha hb) := by
  classical
  apply row_surj _ _ _ _ _ (fun j => xDir U t (v j))
  · exact fun j => x_rule hu t (v j) (cross j)
  intro j i
  have hh : xDir U t (v j) (a i) = q (outside U) (mon (b j)) := by
    rw [hg,ht]
    simp [xDir]
  rw [hh]
  change coeff (b i) (monomial (b j) 1) = _
  simp [coeff_monomial,hinj.eq_iff]

theorem combine {l : ℕ} [Fintype D] [Fintype E] (hu : Borel r l U)
    (a b : D → Exp) (c f : E → Exp)
    (ha : ∀ j, a j ∉ U) (hb : ∀ j, b j ∈ U)
    (hc : ∀ j, c j ∉ U) (hf : ∀ j, f j ∈ U)
    (first : Function.Surjective (row hu a b ha hb))
    (second : ∀ h, ∃ u, row hu c f hc hf u = h ∧ row hu a b ha hb u = 0) :
    Function.Surjective (row hu (Sum.elim a c) (Sum.elim b f)
      (Sum.rec ha hc) (Sum.rec hb hf)) := by
  intro h
  obtain ⟨u,hu'⟩ := first (fun j => h (.inl j))
  obtain ⟨v,hv,he⟩ := second ((fun j => h (.inr j)) - row hu c f hc hf u)
  refine ⟨v+u,?_⟩
  funext j
  cases j with
  | inl j =>
    change row hu a b ha hb (v+u) j = _
    rw [map_add,he,zero_add,hu']
  | inr j =>
    change row hu c f hc hf (v+u) j = _
    rw [map_add,hv,sub_add_cancel]

open scoped Classical in
theorem independent {l : ℕ} [Fintype D] [Fintype E] (hu : Borel r l U)
    (a b : D → Exp) (c f : E → Exp)
    (ha : ∀ j, a j ∉ U) (hb : ∀ j, b j ∈ U)
    (hc : ∀ j, c j ∉ U) (hf : ∀ j, f j ∈ U)
    (w : E → Exp → A (outside U))
    (hw : ∀ j u, u ∉ U → ∀ i, w j (u + e i) = q (outside U) (X i) * w j u)
    (delta : ∀ j k, coordinates hu.down (w j (c k)) ⟨f k,hf k⟩ =
      if j = k then (1 : ℂ) else 0)
    (zero : ∀ j k, coordinates hu.down (w j (a k)) ⟨b k,hb k⟩ = 0) :
    ∀ h, ∃ u, row hu c f hc hf u = h ∧ row hu a b ha hb u = 0 := by
  classical
  let t j := toTangent (w j) hu.ideal.monomial
    (fun u h => hw j u ((outside_mon hu.down u).mp h))
  have val (j : E) (u : Exp) (h : u ∉ U) :
      t j ⟨mon u,(outside_mon hu.down _).mpr h⟩ = w j u :=
    tangent_mon (w j) hu.ideal.monomial (fun u h => hw j u ((outside_mon hu.down u).mp h)) _ _
  have he (j k : E) : row hu c f hc hf (t j) k = if j = k then 1 else 0 := by
    change coordinates hu.down (t j ⟨mon (c k),(outside_mon hu.down _).mpr (hc k)⟩)
      ⟨f k,hf k⟩ = _
    rw [val j _ (hc k),delta]
  have hz (j : E) (k : D) : row hu a b ha hb (t j) k = 0 := by
    change coordinates hu.down (t j ⟨mon (a k),(outside_mon hu.down _).mpr (ha k)⟩)
      ⟨b k,hb k⟩ = _
    rw [val j _ (ha k),zero]
  intro h
  refine ⟨∑ j, h j • t j,?_,?_⟩
  · funext k; simp [map_sum,Finset.sum_apply,he]
  · funext k; simp [map_sum,Finset.sum_apply,hz]
end Hilbert
