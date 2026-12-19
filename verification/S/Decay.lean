import Local
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

namespace BorosMoll
open Real Set MeasureTheory
noncomputable section

lemma log_cosh_tangent (s t : ℝ) :
    log (cosh s) + tanh s * (t-s) ≤ log (cosh t) := by
  rw [← exp_le_exp,exp_log (cosh_pos t),exp_add,exp_log (cosh_pos s)]
  let a := tanh s * (t-s)
  have h₁ := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (t-s-a))
    (exp_pos (s+a)).le
  have h₂ := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (s-t-a))
    (exp_pos (-s+a)).le
  rw [←exp_add,show s+a+(t-s-a)=t by ring,exp_add] at h₁
  rw [←exp_add,show -s+a+(s-t-a) = -t by ring,exp_add] at h₂
  have h : (exp s+exp (-s))*a=(exp s-exp (-s))*(t-s) := by
    have hp : 0 < exp s + exp (-s) := by positivity
    unfold a
    rw [tanh_eq_sinh_div_cosh,cosh_eq,sinh_eq]
    field_simp
  rw [cosh_eq,cosh_eq]
  change _ * exp a ≤ _
  linear_combination (1/2)*h₁ + (1/2)*h₂ + exp a/2*h

lemma log_tail {p q v : ℝ} (hv : 0.32 ≤ v) (hp : p+q=v) :
    0.05 + 0.31*(v-0.32) ≤ 2*log (cosh p)+2*log (cosh q) := by
  have hl := (log_cosh_bounds (by norm_num : (0:ℝ) ≤ 0.16)).1
  have ht := (tanh_bounds (by norm_num : (0:ℝ) ≤ 0.16)).2.2
  rw [← hp] at hv ⊢
  nlinarith [log_cosh_tangent 0.16 p,log_cosh_tangent 0.16 q]

lemma W_bounds {y z v : ℝ} (hy : 0 ≤ y) (hy' : y < 1)
    (hz : 0 ≤ z) (hz' : z ≤ 1) (hv : 0 ≤ v) : 0 < W y z v ∧ W y z v ≤ 1 := by
  obtain ⟨hs,hu,_⟩ := susc_bounds hz hz' hv
  have ht : tilt y v ≤ 1 := by
    unfold tilt
    nlinarith [exp_le_one_iff.mpr (show -2*v ≤ 0 by nlinarith)]
  exact ⟨mul_pos hs (tilt_pos hy hy' _),mul_le_one₀ hu (tilt_pos hy hy' _).le ht⟩

lemma W_tail {y z v : ℝ} (hy : 0 ≤ y) (_hy' : y < 1)
    (hz : 0 ≤ z) (hz' : z ≤ 1) (hv : 0.32 ≤ v) :
    W y z v ≤ exp (-(0.05+0.31*(v-0.32))) := by
  have hv' : 0 ≤ v := by linarith
  have h₁ := log_tail (p:=pval z v) (q:=qval z v) hv (by unfold pval qval;ring)
  have hs := (susc_bounds hz hz' hv').1
  have ht : tilt y v ≤ 1 := by
    unfold tilt
    nlinarith [exp_le_one_iff.mpr (show -2*v ≤ 0 by nlinarith)]
  apply (mul_le_of_le_one_right hs.le ht).trans
  rw [← log_le_log_iff hs (exp_pos _),log_exp,susc,one_div,log_inv,
    log_mul (pow_ne_zero _ (cosh_pos _).ne') (pow_ne_zero _ (cosh_pos _).ne'),log_pow,log_pow]
  push_cast
  linarith

lemma mass_tail {y z v : ℝ} (n : ℕ) (hy : 0 ≤ y) (hy' : y < 1)
    (hz : 0 ≤ z) (hz' : z ≤ 1) (hv : 0.32 ≤ v) :
    adjMass n y z v ≤ exp (-n*(0.05+0.31*(v-0.32))) := by
  have hv' : 0 ≤ v := by linarith
  obtain ⟨hp,_,hp'⟩ := jacobian_bounds (by unfold pval;positivity : 0 ≤ pval z v)
  obtain ⟨hq,_,hq'⟩ := jacobian_bounds (show 0 ≤ qval z v from
    div_nonneg (mul_nonneg (sub_nonneg.mpr hz') hv') (by norm_num))
  have ep : jacobian (pval z v) ≤ 1 := by simpa [exp_log hp] using exp_le_exp.mpr hp'
  have eq : jacobian (qval z v) ≤ 1 := by simpa [exp_log hq] using exp_le_exp.mpr hq'
  have hW := (W_bounds hy hy' hz hz' hv').1
  unfold adjMass
  rw [neg_mul,←mul_neg,exp_nat_mul]
  exact (mul_le_of_le_one_left (pow_pos hW n).le (mul_le_one₀ ep hq.le eq)).trans
    (pow_le_pow_left₀ hW.le (W_tail hy hy' hz hz' hv) n)

lemma stretch_abs {x v : ℝ} (hx : |x| ≤ 1) (hv : 0 ≤ v) :
    exp (-v) ≤ stretch x v ∧ stretch x v ≤ exp v := by
  have hs := sinh_nonneg_iff.mpr hv
  have hm := mul_le_mul_of_nonneg_right (abs_le.mp hx).1 hs
  have hM := mul_le_mul_of_nonneg_right (abs_le.mp hx).2 hs
  have e₁ : exp (-v) ≤ den x v := by unfold den; linarith [cosh_sub_sinh v]
  have e₂ : den x v ≤ exp v := by unfold den; linarith [cosh_add_sinh v]
  have hp : 0 < den x v := den_pos hx
  constructor
  · rw [exp_neg,←one_div]
    exact one_div_le_one_div_of_le hp e₂
  · have h := one_div_le_one_div_of_le (exp_pos _) e₁
    rw [exp_neg,one_div,one_div,inv_inv] at h
    simpa [stretch,den,one_div] using h

lemma excess_exp {z v : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 1) (hv : 0 ≤ v) :
    0 ≤ excess z v ∧ excess z v ≤ exp (2*v) := by
  refine ⟨sub_nonneg.mpr (one_le_cosh _),?_⟩
  unfold excess
  have h : 2*z*v ≤ 2*v := by nlinarith
  have h' : -(2*z*v) ≤ 2*v := by nlinarith
  rw [cosh_eq]
  linarith [exp_le_exp.mpr h,exp_le_exp.mpr h']
#print axioms mass_tail
end
end BorosMoll
