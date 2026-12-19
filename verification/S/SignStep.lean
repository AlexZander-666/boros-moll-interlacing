import Range
import Brackets
import Mathlib.Analysis.Polynomial.Basic

open Polynomial Filter Topology
namespace BorosMoll
noncomputable section

private lemma through_left {P : ℝ[X]} {l z c : ℝ} (hz : l < z)
    (free : ∀ w, l < w → w ≤ z → P.eval w ≠ 0)
    (h : c * P.eval l < 0 ∨ (P.eval l = 0 ∧ c * P.derivative.eval l < 0)) :
    c * P.eval z < 0 := by
  have go (R : ℝ[X]) (hs : c * R.eval l < 0)
      (hf : ∀ w, l < w → w ≤ z → R.eval w ≠ 0) : c * R.eval z < 0 := by
    have hc : c ≠ 0 := by intro h; simp [h] at hs
    by_contra! nh
    have pos : 0 < c * R.eval z := lt_of_le_of_ne nh (mul_ne_zero hc (hf _ hz le_rfl)).symm
    obtain ⟨w, hw, he⟩ := intermediate_value_Ioo hz.le
      (continuous_const.mul R.continuous).continuousOn
      (show 0 ∈ Set.Ioo (c * R.eval l) (c * R.eval z) from ⟨hs,pos⟩)
    exact mul_ne_zero hc (hf _ hw.1 hw.2.le) he
  rcases h with h | ⟨hr,h⟩
  · exact go P h free
  obtain ⟨R,rfl⟩ := dvd_iff_isRoot.mpr (show P.IsRoot l from hr)
  simp [derivative_mul] at h
  have hs := go R h (by
    intro w hw hw' e
    exact free w hw hw' (by simp [e]))
  simp only [eval_mul, eval_sub, eval_X, eval_C]
  rw [mul_left_comm]
  exact mul_neg_of_pos_of_neg (sub_pos.mpr hz) hs

private lemma through_right {P : ℝ[X]} {r z c : ℝ} (hz : z < r)
    (free : ∀ w, z ≤ w → w < r → P.eval w ≠ 0)
    (h : 0 < c * P.eval r ∨ (P.eval r = 0 ∧ c * P.derivative.eval r < 0)) :
    0 < c * P.eval z := by
  have go (R : ℝ[X]) (hs : 0 < c * R.eval r)
      (hf : ∀ w, z ≤ w → w < r → R.eval w ≠ 0) : 0 < c * R.eval z := by
    have hc : c ≠ 0 := by intro h; simp [h] at hs
    by_contra! nh
    have neg : c * R.eval z < 0 := lt_of_le_of_ne nh (mul_ne_zero hc (hf _ le_rfl hz))
    obtain ⟨w, hw, he⟩ := intermediate_value_Ioo hz.le
      (continuous_const.mul R.continuous).continuousOn
      (show 0 ∈ Set.Ioo (c * R.eval z) (c * R.eval r) from ⟨neg,hs⟩)
    exact mul_ne_zero hc (hf _ hw.1.le hw.2) he
  rcases h with h | ⟨hr,h⟩
  · exact go P h free
  obtain ⟨R,rfl⟩ := dvd_iff_isRoot.mpr (show P.IsRoot r from hr)
  simp [derivative_mul] at h
  have hs := go (-R) (by simpa using h) (by
    intro w hw hw' e
    simp only [eval_neg, neg_eq_zero] at e
    exact free w hw hw' (by simp [e]))
  simp only [eval_neg, mul_neg, neg_pos] at hs
  simp only [eval_mul, eval_sub, eval_X, eval_C]
  rw [mul_left_comm]
  exact mul_pos_of_neg_of_neg (sub_neg.mpr hz) hs

private lemma outside_left (n : ℕ) :
    ∀ᶠ x in atBot, row (n+1) x * row n x < 0 := by
  have lc (j : ℕ) : 0 < (rowPoly j).leadingCoeff := by
    rw [leadingCoeff, rowPoly_deg, rowPoly_last]
    exact sq_pos_of_pos (coeff_last_pos j)
  have he := (-(rowPoly (n+1) * rowPoly n)).isEquivalent_atBot_lead
  have h : ∀ᶠ x : ℝ in atBot,
      0 < (-(rowPoly (n+1) * rowPoly n)).leadingCoeff *
          x ^ (-(rowPoly (n+1) * rowPoly n)).natDegree := by
    have hnz (j : ℕ) : rowPoly j ≠ 0 := leadingCoeff_ne_zero.mp (lc j).ne'
    rw [leadingCoeff_neg, leadingCoeff_mul, natDegree_neg, natDegree_mul (hnz _) (hnz _),
      rowPoly_deg, rowPoly_deg]
    filter_upwards [eventually_lt_atBot (0:ℝ)] with x hx
    rw [pow_add, pow_succ]
    have hsq := sq_pos_of_ne_zero (pow_ne_zero n hx.ne)
    calc
      0 < _ := mul_pos (mul_pos (lc (n+1)) (lc n)) (mul_pos (neg_pos.mpr hx) hsq)
      _ = _ := by ring
  simpa [eval_rowPoly] using he.eventually_pos h

/-- A root-by-root test on the old polynomial is sufficient, without
    a prior assumption on the roots of the new row. -/
theorem pair_from_derivative {n : ℕ} {a : Fin n → ℝ} (ha : Rows n a)
    (s : ∀ i, row (n+1) (a i) * (rowPoly n).derivative.eval (a i) < 0) :
    Pair n := by
  classical
  have he : ∀ᶠ x in atBot, ∀ i, x < a i :=
    Filter.eventually_all.mpr (fun i => eventually_lt_atBot _)
  obtain ⟨L,⟨hL,h0⟩,hLsign⟩ :=
    ((he.and (eventually_lt_atBot (0:ℝ))).and (outside_left n)).exists
  let l (i : Fin (n+1)) := if hi : i.val = 0 then L else a ⟨i.val-1,by omega⟩
  let r (i : Fin (n+1)) := if hi : i.val < n then a ⟨i.val,hi⟩ else 0
  have right (i : Fin (n+1)) : r i ≤ 0 := by
    unfold r
    split
    · exact (ha.2.1 _).le
    · exact le_rfl
  have width (i) : l i < r i := by
    unfold l r
    split <;> split
    · exact hL _
    · exact h0
    · apply ha.1; change i.val-1 < i.val; omega
    · exact ha.2.1 _
  have dis (i j) (hij : i < j) : r i ≤ l j := by
    unfold r l
    split <;> split
    · omega
    · apply ha.1.monotone; change i.val ≤ j.val-1; omega
    · omega
    · omega
  have free (i) (w) (hw : l i < w) (hw' : w < r i) :
      (rowPoly n).eval w ≠ 0 := by
    rw [eval_rowPoly, Ne, ha.2.2]
    rintro ⟨j,rfl⟩
    by_cases hj : j.val < i.val
    · apply hw.not_ge
      unfold l
      split
      · omega
      · apply ha.1.monotone; change j.val ≤ i.val-1; omega
    · apply hw'.not_ge
      unfold r
      split
      · apply ha.1.monotone; change i.val ≤ j.val; omega
      · omega
  have root (j) : (rowPoly n).eval (a j) = 0 := by
    rw [eval_rowPoly, ha.2.2]
    exact ⟨j,rfl⟩
  have signs (i) : row (n+1) (l i) * row (n+1) (r i) < 0 := by
    obtain ⟨z,hz,hz'⟩ := exists_between (width i)
    have hleft : row (n+1) (l i) * (rowPoly n).eval z < 0 := by
      apply through_left hz (fun w hw hw' => free i w hw (hw'.trans_lt hz'))
      unfold l
      split
      · exact Or.inl (by rwa [eval_rowPoly])
      · exact Or.inr ⟨root _,s _⟩
    have hright : 0 < row (n+1) (r i) * (rowPoly n).eval z := by
      apply through_right hz' (fun w hw hw' => free i w (hz.trans_le hw) hw')
      unfold r
      split
      · exact Or.inr ⟨root _,s _⟩
      · left
        rw [← eval_rowPoly, rowPoly_zero, rowPoly_zero]
        exact mul_pos (sq_pos_of_pos (coeff_zero_pos _)) (sq_pos_of_pos (coeff_zero_pos _))
    apply lt_of_mul_lt_mul_right _ (sq_nonneg ((rowPoly n).eval z))
    rw [zero_mul, pow_two, mul_mul_mul_comm]
    exact mul_neg_of_neg_of_pos hleft hright
  let J : Brackets (n+1) := ⟨l,r,width,right,dis,signs⟩
  apply step_from_signs ha J
  intro i
  simp [J, r, l]

#print axioms pair_from_derivative
end
end BorosMoll
