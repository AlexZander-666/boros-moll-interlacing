import MedFreq

namespace BorosMoll
open Real Set MeasureTheory
noncomputable section

lemma exp_lower_nat (m : ℕ) : 2.718^(m:ℕ) ≤ exp m := by
  have h := pow_le_pow_left₀ (by norm_num) (show 2.718 ≤ exp 1 by linarith [Real.exp_one_gt_d9]) m
  rwa [←exp_nat_mul,mul_one] at h

lemma twice_damping {t : ℝ} (ht : 4 ≤ t) : exp (-(2*t)) ≤ 0.001 := by
  rw [exp_neg,←one_div,div_le_iff₀ (exp_pos _)]
  have h := (exp_lower_nat 8).trans (exp_le_exp.mpr (show ((8:ℕ):ℝ) ≤ 2*t by push_cast;linarith))
  linarith

lemma three_neg : 2*exp (-3) ≤ 0.1 := by
  have h := exp_lower_nat 3
  push_cast at h
  rw [exp_neg,←div_eq_mul_inv,div_le_iff₀ (exp_pos _)]
  linarith

lemma damp_max_four {t : ℝ} (ht : 4 ≤ t) : t*exp (-t)*0.9 ≤ 0.067 := by
  have hh := exp_lower_nat 4
  push_cast at hh
  have h : t ≤ 4*exp (t-4) := by linarith [Real.add_one_le_exp (t-4)]
  apply le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h (exp_pos (-t)).le)
    (by norm_num : (0:ℝ) ≤ 0.9))
  rw [mul_assoc 4,←exp_add,show t-4 + -t = -4 by ring,exp_neg,←div_eq_mul_inv,div_mul_eq_mul_div,
    div_le_iff₀ (exp_pos _)]
  linarith

lemma high_loss {c b k : ℝ} (hc : 0 < c) (hb : 0 ≤ b) (hk : 0 < k)
    (ht : 4 ≤ damping c k) : lossTerm c b k ≤ 0.067 := by
  have hh : k*√(π/c)/2 ≤ damping c k*0.9 := by
    apply le_of_sq_le_sq _ (by linarith)
    rw [div_pow,mul_pow,Real.sq_sqrt (by positivity)]
    rw [show k^2*(π/c)/2^2 = damping c k*π by unfold damping;ring]
    nlinarith [Real.pi_lt_d2]
  obtain ⟨hp,hu⟩ := tilted_bounds hc hb
  unfold lossTerm
  apply le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (sin_le_one _) (by positivity)) hp)
  rw [mul_one]
  apply le_trans (mul_le_mul_of_nonneg_left hu (by positivity))
  rw [show k*exp (-damping c k)*(√(π/c)/2) = k*√(π/c)/2*exp (-damping c k) by ring]
  apply le_trans (mul_le_mul_of_nonneg_right hh (exp_pos _).le)
  linarith [damp_max_four ht]

lemma high_general {c b k h j : ℝ} (hc : 0 < c) (hc' : c ≤ 1)
    (hb : 0 ≤ b) (hb' : b ≤ 1) (hk : 4 ≤ k) (hm : 1 ≤ h*k)
    (hj : j ≤ 1-0.001-h^2-0.1-0.067) : j ≤ k*(fourier c b k).im := by
  have kp : 0 < k := by linarith
  have ht : 4 ≤ damping c k := by unfold damping; field_simp; nlinarith
  have hr := rad_high hc hk (by rw [abs_of_nonneg hb];exact hb' : |b| ≤ 1) (by linarith)
  have hd := twice_damping ht
  have hv := high_loss hc hb kp ht
  have ha : (b/k)^2 ≤ h^2 := sq_le_sq.mpr (by
    rw [abs_of_nonneg (by positivity)];exact ((div_le_iff₀ kp).mpr (hb'.trans hm)).trans (le_abs_self _))
  unfold lossTerm at hv
  unfold radInt at hr
  rw [fourier_sine hc kp]
  linarith [three_neg]

theorem high_four {c b k : ℝ} (hc : 0 < c) (hc' : c ≤ 1)
    (hb : 0 ≤ b) (hb' : b ≤ 1) (hk : 4 ≤ k) : 0.76 ≤ k*(fourier c b k).im :=
  high_general (h:=0.25) hc hc' hb hb' hk (by linarith) (by norm_num)

theorem high_five {c b k : ℝ} (hc : 0 < c) (hc' : c ≤ 1)
    (hb : 0 ≤ b) (hb' : b ≤ 1) (hk : 5 ≤ k) : 0.79 ≤ k*(fourier c b k).im :=
  high_general (h:=0.20) hc hc' hb hb' (by linarith) (by linarith) (by norm_num)

lemma sparse_general {c b k h j : ℝ} (hc : 0 < c) (hc' : 2052*c ≤ (1+k^2)^2)
    (hb : 0 ≤ b) (hb' : b ≤ 1) (hk : 0 < k) (hk₀ : 3 ≤ k^2) (hk₁ : k ≤ 4)
    (hm : 1 ≤ h*k^2) (hj : j ≤ 1-0.001-h-16*0.009-0.067) :
    j ≤ k*(fourier c b k).im := by
  have hl : c/k^2 ≤ 0.009 := by
    rw [div_le_iff₀ (by positivity)]
    have h₁ : k^2 ≤ 16 := by nlinarith
    nlinarith [mul_nonneg (sub_nonneg.mpr hk₀) (sub_nonneg.mpr h₁)]
  have ht : 4 ≤ damping c k := by
    rw [div_le_iff₀ (by positivity)] at hl
    unfold damping; field_simp; nlinarith
  have hr := rad_small hc hk b
  have hd := twice_damping ht
  have hv := high_loss hc hb hk ht
  have ha : (b/k)^2 ≤ h := by rw [div_pow,div_le_iff₀ (by positivity)]; nlinarith
  unfold lossTerm at hv
  unfold radInt at hr
  rw [fourier_sine hc hk]
  linarith

theorem sparse_one {c b k : ℝ} (hc : 0 < c) (hc' : 2052*c ≤ (1+k^2)^2)
    (hb : 0 ≤ b) (hb' : b ≤ 1) (hk : 0 < k) (hk₀ : 3 ≤ k^2) (hk₁ : k ≤ 4) :
    0.45 ≤ k*(fourier c b k).im :=
  sparse_general (h:=1/3) hc hc' hb hb' hk hk₀ hk₁ (by linarith) (by norm_num)

theorem sparse_two {c b k : ℝ} (hc : 0 < c) (hc' : 2052*c ≤ (1+k^2)^2)
    (hb : 0 ≤ b) (hb' : b ≤ 1) (hk : 3 ≤ k) (hk₁ : k ≤ 4) :
    0.66 ≤ k*(fourier c b k).im :=
  sparse_general (h:=1/9) hc hc' hb hb' (by linarith) (by nlinarith) hk₁ (by nlinarith) (by norm_num)

#print axioms sparse_one
#print axioms high_five
end
end BorosMoll
