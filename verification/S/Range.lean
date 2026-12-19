import Boros
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Tactic
namespace BorosMoll
open Finset Polynomial
noncomputable section

lemma coeff_nonneg (n i : ℕ) : 0 ≤ coeff n i := by
  unfold coeff
  positivity

lemma coeff_zero_pos (n : ℕ) : 0 < coeff n 0 := by
  unfold coeff
  apply div_pos _ (by positivity)
  apply sum_pos' (fun i _ => by positivity)
  exact ⟨0, by simp, by simp; exact Nat.choose_pos (by omega)⟩

lemma coeff_first (n : ℕ) : coeff n 1 ≤ (n:ℝ) * coeff n 0 := by
  unfold coeff
  rw [← mul_div_assoc, Finset.mul_sum]
  apply le_trans (b := ∑ k ∈ Icc 1 n, (n:ℝ) * (2^k * ↑((2*n-2*k).choose (n-k)) *
    ↑((n+k).choose k) * ↑(k.choose 0)) / 4^n)
  · rw [← Finset.sum_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply sum_le_sum
    intro i hi
    have h : (i:ℝ) ≤ n := by exact_mod_cast (mem_Icc.mp hi).2
    rw [Nat.choose_one_right, Nat.choose_zero_right, Nat.cast_one, mul_one, mul_comm (n:ℝ)]
    exact mul_le_mul_of_nonneg_left h (by positivity)
  · rw [← Finset.sum_div]
    exact div_le_div_of_nonneg_right (sum_le_sum_of_subset_of_nonneg
      (fun k hk => mem_Icc.mpr ⟨by omega, (mem_Icc.mp hk).2⟩)
      (fun _ _ _ => by positivity)) (by positivity)

lemma coeff_last (n : ℕ) :
    coeff n n = (2:ℝ)^n * ↑((n+n).choose n) / 4^n := by
  simp [coeff]

lemma coeff_last_pos (n : ℕ) : 0 < coeff n n := by
  rw [coeff_last]
  have : 0 < (n+n).choose n := Nat.choose_pos (by omega)
  positivity

lemma coeff_penult (n : ℕ) (hn : 0 < n) :
    coeff n (n-1) = ((n:ℝ) + 1/2) * coeff n n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have sym : (m+1+m).choose (m+1) = (m+1+m).choose m := by
    simpa [show m+1+m-m=m+1 by omega] using Nat.choose_symm (show m ≤ m+1+m by omega)
  have twice : (m+1+(m+1)).choose (m+1) = (m+1+m).choose m + (m+1+m).choose m := by
    exact (Nat.choose_succ_succ (m+1+m) m).trans (by rw [sym])
  rw [coeff_last]
  unfold coeff
  rw [Nat.succ_sub_one, sum_Icc_succ_top (by omega)]
  simp [show 2 * (m+1)-2*m=2 by omega, twice]
  ring

def rowPoly (n : ℕ) : ℝ[X] :=
  ∑ i ∈ range (n+1), C (turan n i) * X^i

lemma eval_rowPoly (n : ℕ) (x : ℝ) : (rowPoly n).eval x = row n x := by
  simp [rowPoly, row, eval_finsetSum]

lemma coeff_rowPoly (n i : ℕ) :
    (rowPoly n).coeff i = if i ≤ n then turan n i else 0 := by
  simp [rowPoly, Finset.sum_ite_eq]

lemma rowPoly_zero (n : ℕ) : (rowPoly n).eval 0 = coeff n 0 ^ 2 := by
  rw [← coeff_zero_eq_eval_zero, coeff_rowPoly]
  simp [turan]

lemma rowPoly_last (n : ℕ) : (rowPoly n).coeff n = coeff n n ^ 2 := by
  have hx : coeff n (n+1) = 0 := by simp [coeff, Icc_eq_empty_of_lt]
  rw [coeff_rowPoly]
  simp [turan,hx]

lemma rowPoly_deg (n : ℕ) : (rowPoly n).natDegree = n := by
  apply le_antisymm
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro i hi
    simp [coeff_rowPoly, hi.not_ge]
  · apply le_natDegree_of_ne_zero
    rw [rowPoly_last]
    exact (sq_pos_of_pos (coeff_last_pos n)).ne'

lemma rowPoly_splits {n : ℕ} {a : Fin n → ℝ} (ha : Rows n a) :
    (rowPoly n).Splits := by
  classical
  have hn : rowPoly n ≠ 0 := by
    intro h
    exact (sq_pos_of_pos (coeff_zero_pos n)).ne' (by rw [← rowPoly_zero, h, eval_zero])
  rw [splits_iff_card_roots]
  refine le_antisymm (card_roots' _) ?_
  rw [rowPoly_deg]
  have sub : univ.image a ⊆ (rowPoly n).roots.toFinset := by
    intro r hr
    obtain ⟨i,_,rfl⟩ := mem_image.mp hr
    rw [Multiset.mem_toFinset, mem_roots hn, IsRoot, eval_rowPoly, ha.2.2]
    exact ⟨i,rfl⟩
  simpa [card_image_of_injective _ ha.1.injective] using
    (card_le_card sub).trans (Multiset.toFinset_card_le _)

lemma turan_le_sq (n i : ℕ) : turan n i ≤ coeff n i ^ 2 := by
  unfold turan
  apply sub_le_self
  apply mul_nonneg _ (coeff_nonneg _ _)
  split
  · exact le_rfl
  · exact coeff_nonneg _ _

lemma root_sq_bounds {n : ℕ} {a : Fin n → ℝ} (hn : 0 < n) (ha : Rows n a)
    {t : ℝ} (hr : row n (-(t^2)) = 0) :
    1 / t^2 ≤ (n:ℝ)^2 ∧ t^2 ≤ ((n:ℝ)+1/2)^2 := by
  classical
  have hp := rowPoly_splits ha
  have hc : 0 < (rowPoly n).eval 0 := by rw [rowPoly_zero]; exact sq_pos_of_pos (coeff_zero_pos n)
  have hnz : rowPoly n ≠ 0 := by
    intro h
    simp [h] at hc
  have hm : -(t^2) ∈ (rowPoly n).roots := by
    rw [mem_roots hnz, IsRoot, eval_rowPoly]
    exact hr
  have hneg : ∀ r ∈ (rowPoly n).roots, r < 0 := by
    intro r h
    rw [mem_roots hnz, IsRoot, eval_rowPoly, ha.2.2] at h
    obtain ⟨i,rfl⟩ := h
    exact ha.2.1 i
  constructor
  · calc
      _ ≤ (Multiset.map (fun z => 1 / ((0:ℝ) - z)) (rowPoly n).roots).sum := by
        apply Multiset.single_le_sum
        · intro x hx
          obtain ⟨r,h,rfl⟩ := Multiset.mem_map.mp hx
          exact div_nonneg zero_le_one (sub_nonneg.mpr (hneg r h).le)
        · exact Multiset.mem_map.mpr ⟨_,hm,by simp⟩
      _ = (rowPoly n).derivative.eval 0 / (rowPoly n).eval 0 :=
        (hp.eval_derivative_div_eval_of_ne_zero hc.ne').symm
      _ ≤ _ := by
        apply (div_le_iff₀ hc).mpr
        rw [← coeff_zero_eq_eval_zero, coeff_derivative, coeff_rowPoly, if_pos (show 0+1 ≤ n by omega),
            rowPoly_zero]
        simp only [Nat.cast_zero, zero_add, mul_one]
        rw [← mul_pow]
        exact (turan_le_sq n 1).trans (pow_le_pow_left₀ (coeff_nonneg n 1) (coeff_first n) 2)
  · have hh : t^2 ≤ -(rowPoly n).roots.sum := by
      have negsum : ((rowPoly n).roots.map (fun r => -r)).sum = -(rowPoly n).roots.sum := by
        simpa using (Multiset.sum_map_neg (m := (rowPoly n).roots) (f := id))
      rw [← negsum]
      apply Multiset.single_le_sum
      · intro x hx
        obtain ⟨r,h,rfl⟩ := Multiset.mem_map.mp hx
        exact neg_nonneg.mpr (hneg r h).le
      · exact Multiset.mem_map.mpr ⟨_,hm,by simp⟩
    apply le_trans hh
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos (coeff_last_pos n))
    calc
      _ = (rowPoly n).nextCoeff := by
        rw [hp.nextCoeff_eq_neg_sum_roots_mul_leadingCoeff, leadingCoeff, rowPoly_deg,
          rowPoly_last, neg_mul, mul_neg]
      _ ≤ coeff n (n-1) ^ 2 := by
        rw [nextCoeff, rowPoly_deg, if_neg hn.ne', coeff_rowPoly, if_pos (Nat.sub_le _ _)]
        exact turan_le_sq _ _
      _ = _ := by rw [coeff_penult n hn]; ring

/-- The two endpoints and the uniform angular lower bound of §1. -/
theorem true_root_range {n : ℕ} {a : Fin n → ℝ} (hn : 513 ≤ n) (ha : Rows n a)
    {t : ℝ} (ht : 0 < t) (hr : row n (-(t^2)) = 0) :
    1 / (n:ℝ) ≤ t ∧ t ≤ (n:ℝ)+1/2 ∧
    (1.99:ℝ) < (n:ℝ) * (2*t/(1+t^2)) := by
  have hn' : (513:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0:ℝ) < n := by linarith
  obtain ⟨hlo,hhi⟩ := root_sq_bounds (by omega) ha hr
  have hleft : 1 ≤ (n:ℝ)*t := by
    have h := (div_le_iff₀ (sq_pos_of_pos ht)).mp hlo
    rw [← mul_pow] at h
    nlinarith [mul_pos hn0 ht]
  have hright : t ≤ (n:ℝ)+1/2 := by nlinarith
  refine ⟨(div_le_iff₀ hn0).mpr (by rwa [mul_comm]), hright, ?_⟩
  rw [← mul_div_assoc]
  apply (lt_div_iff₀ (by positivity : 0 < 1+t^2)).mpr
  apply lt_of_mul_lt_mul_left _ hn0.le
  have key : 1.99 * ((n:ℝ)*((n:ℝ)+1/2)+1) < 2*(n:ℝ)^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hn') hn0.le]
  have interval := mul_nonneg (sub_nonneg.mpr hleft) (sub_nonneg.mpr hright)
  nlinarith [mul_lt_mul_of_pos_right key ht]
#print axioms true_root_range
end
end BorosMoll
