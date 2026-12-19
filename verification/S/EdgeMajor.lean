import EdgeError

namespace BorosMoll
open Real Set MeasureTheory intervalIntegral
noncomputable section

def cubicTail (b c d e f u : ℝ) := exp (-b*u)*(c + d*u + e*u^2 + f*u^3)
def nearTail (P : ℝ) := cubicTail 0.94 (7420/103823 + (5833750/4879681)*P)
  (742/11045 + (116675/103823)*P) (601/23500+(249/8836)*P) ((83/9400)*P)
def midTail := cubicTail 0.66 (2962895/790614) (352999/239580) (44449/726000) (1411/132000)

lemma cubic_deriv (b c d e f u : ℝ) :
    HasDerivAt (fun t => -cubicTail b c d e f t) (exp (-b*u)*
      (b*(c+d*u+e*u^2+f*u^3)-(d+2*e*u+3*f*u^2))) u := by
  have h := (hasDerivAt_id' u).const_mul (-b)
  have hd := (hasDerivAt_const u c).add ((hasDerivAt_id' u).const_mul d)
  have he := hd.add (((hasDerivAt_id' u).pow 2).const_mul e)
  have hf := he.add (((hasDerivAt_id' u).pow 3).const_mul f)
  convert (h.exp.mul hf).neg using 1 <;> try rfl
  simp
  ring

lemma near_deriv (P u : ℝ) : HasDerivAt (fun t => -nearTail P t) (nearMajor P u) u := by
  unfold nearTail nearMajor
  convert cubic_deriv _ _ _ _ _ u using 1
  ring
lemma mid_deriv (u : ℝ) : HasDerivAt (fun t => -midTail t) (midMajor u) u := by
  unfold midTail midMajor
  convert cubic_deriv _ _ _ _ _ u using 1
  ring

lemma exp_66 : exp (-6.6) < 0.0014 := by
  have h₁ := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2.718)
    (show 2.718 ≤ exp 1 by linarith [Real.exp_one_gt_d9]) 6
  have h₂ := pow_le_pow_left₀ (by norm_num : 0 ≤ (0.6:ℝ)/16+1)
    (Real.add_one_le_exp (0.6/16)) 16
  rw [← exp_nat_mul] at h₁ h₂
  have h := mul_le_mul h₁ h₂ (by positivity) (by positivity)
  rw [←exp_add,show (6:ℕ)*(1:ℝ)+(16:ℕ)*(0.6/16:ℝ) = 6.6 by norm_num] at h
  rw [exp_neg,←one_div,div_lt_iff₀ (exp_pos _)]
  linarith

lemma exp_10 : exp (-10) < 0.00005 := by
  have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2.718)
    (show 2.718 ≤ exp 1 by linarith [Real.exp_one_gt_d9]) 10
  rw [← exp_nat_mul,show (10:ℕ)*(1:ℝ) = 10 by norm_num] at h
  rw [exp_neg,←one_div,div_lt_iff₀ (exp_pos _)]
  linarith

lemma near_int {P a : ℝ} (hp : 0 ≤ P) (ha : 0 ≤ a) :
    (∫ u in (0:ℝ)..a, nearMajor P u) ≤ 7420/103823+(5833750/4879681)*P := by
  have hc : Continuous (nearMajor P) := by unfold nearMajor; fun_prop
  have ht : 0 ≤ nearTail P a := by unfold nearTail cubicTail;positivity
  rw [integral_eq_sub_of_hasDerivAt (fun x _ => near_deriv P x) (hc.intervalIntegrable _ _)]
  have he : nearTail P 0 = 7420/103823+(5833750/4879681)*P := by simp [nearTail,cubicTail]
  linarith

lemma mid_int {a b : ℝ} (ha : 10 ≤ a) (hb : a ≤ b) :
    (∫ u in a..b, midMajor u) < 0.050 := by
  have hc : Continuous midMajor := by unfold midMajor; fun_prop
  have ht : 0 ≤ midTail b := by
    have : 0 ≤ b := by linarith
    unfold midTail cubicTail;positivity
  have hd : midTail 10 < 0.050 := by
    unfold midTail cubicTail
    rw [show -0.66*(10:ℝ) = -6.6 by norm_num]
    linarith [exp_66]
  have h₀ : 0 ≤ ∫ u in (10:ℝ)..a, midMajor u := by
    apply intervalIntegral.integral_nonneg ha
    intro t ht
    have h : 0 ≤ t := by linarith [ht.1]
    unfold midMajor
    positivity
  have h₁ := integral_add_adjacent_intervals (μ:=volume)
    (hc.intervalIntegrable 10 a) (hc.intervalIntegrable a b)
  rw [integral_eq_sub_of_hasDerivAt (fun x _ => mid_deriv x)
    (hc.intervalIntegrable 10 b)] at h₁
  linarith

#print axioms near_int
#print axioms mid_int
end
end BorosMoll
