import Global
import Mathlib.Analysis.Complex.ExponentialBounds

namespace BorosMoll
open Real Set MeasureTheory
noncomputable section

lemma decay_factor : exp (-23.73) ≤ 0.0000000000505 := by
  have h₁ := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2.718)
    (show 2.718 ≤ exp 1 by linarith [Real.exp_one_gt_d9]) 23
  have h₂ := pow_le_pow_left₀ (by norm_num : 0 ≤ (0.73:ℝ)/32+1)
    (Real.add_one_le_exp (0.73/32)) 32
  rw [← exp_nat_mul] at h₁ h₂
  have h := mul_le_mul h₁ h₂ (by positivity) (by positivity)
  rw [←exp_add,show (23:ℕ)*(1:ℝ)+(32:ℕ)*(0.73/32:ℝ) = 23.73 by norm_num] at h
  rw [exp_neg,←one_div,div_le_iff₀ (exp_pos _)]
  linarith

lemma decay_scaled {n : ℝ} (hn : 513 ≤ n) :
    n^3 * exp (1.92-0.05*n) ≤ 513^3 * 0.0000000000505 := by
  have h : n ≤ 513*exp ((0.05*n-25.65)/3) := by
    linarith [Real.add_one_le_exp ((0.05*n-25.65)/3)]
  have hp := pow_le_pow_left₀ (show 0 ≤ n by linarith) h 3
  apply (mul_le_mul_of_nonneg_right hp (exp_pos _).le).trans
  rw [mul_pow,←exp_nat_mul,mul_assoc,←exp_add]
  have h₁ : (3:ℕ)*((0.05*n-25.65)/3)+(1.92-0.05*n) = -23.73 := by push_cast;ring
  rw [h₁]
  exact mul_le_mul_of_nonneg_left decay_factor (by norm_num)

lemma tail_integrable {n : ℝ} (hn : 513 ≤ n) : IntegrableOn (tailMajor n) (Ioi 0.32) :=
  (integrableOn_exp_mul_Ioi (show 6-0.31*n < 0 by linarith) _).const_mul _

lemma tail_small {n : ℝ} (hn : 513 ≤ n) :
    2*n*(∫ v in Ioi 0.32, tailMajor n v) < 0.00018 := by
  have hk : 6-0.31*n < 0 := by linarith
  unfold tailMajor
  rw [integral_const_mul,integral_exp_mul_Ioi hk]
  have he : exp (-n*(0.05-0.31*0.32))*exp ((6-0.31*n)*0.32) =
      exp (1.92-0.05*n) := by rw [←exp_add];ring_nf
  rw [show 2*n*(2*n^2*exp (-n*(0.05-0.31*0.32))*(-exp ((6-0.31*n)*0.32)/(6-0.31*n))) =
      4*(n^3 * exp (1.92-0.05*n))/(0.31*n-6) by rw [←he,←neg_sub 6 (0.31*n),div_neg];ring]
  rw [div_lt_iff₀ (by linarith : 0 < 0.31*n-6)]
  linarith [decay_scaled hn]

lemma model_tail_small {n y z : ℝ} (hn : 513 ≤ n) (hy : 0 ≤ y) :
    2*n*(∫ v in Ioi 0.32, phaseWeight (n*shape z) (2*n*y) v) < 0.00000001 := by
  have hn' : 0 < n := by linarith
  have ha : 0 < n*shape z := by unfold shape;positivity
  have hk : 2.5-0.32*n < 0 := by linarith
  let e (v : ℝ) := exp (0.0512*n) * exp ((2.5-0.32*n)*v)
  have he : IntegrableOn e (Ioi 0.32) :=
    (integrableOn_exp_mul_Ioi hk _).const_mul _
  have hw : ∀ v ∈ Ioi (0.32:ℝ), phaseWeight (n*shape z) (2*n*y) v ≤ e v := by
    intro v hv
    have hv' : 0 < v := lt_trans (by norm_num) hv
    unfold phaseWeight e shape
    rw [←exp_add,exp_le_exp]
    nlinarith only [mul_nonneg hn'.le (sq_nonneg (v-0.32)),
      mul_nonneg hn'.le (sq_nonneg (z*v)),mul_nonneg (mul_nonneg hn'.le hy) hv'.le]
  have h := setIntegral_mono_on (weight_integrable (B:=2*n*y) ha).integrableOn he
      measurableSet_Ioi hw
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left h (by positivity))
  unfold e
  rw [integral_const_mul,integral_exp_mul_Ioi hk]
  have hg : exp (0.0512*n)*exp ((2.5-0.32*n)*0.32) ≤ 0.0000000000505 := by
    rw [←exp_add]
    exact (exp_le_exp.mpr (by linarith : 0.0512*n + (2.5-0.32*n)*0.32 ≤ -23.73)).trans decay_factor
  rw [show 2*n*(exp (0.0512*n)*(-exp ((2.5-0.32*n)*0.32)/(2.5-0.32*n))) =
    2*n*(exp (0.0512*n)*exp ((2.5-0.32*n)*0.32))/(0.32*n-2.5) by rw [←neg_sub 2.5 (0.32*n),div_neg];ring]
  rw [div_lt_iff₀ (by linarith : 0 < 0.32*n-2.5)]
  nlinarith

def fullVector (adj : Bool) (n : ℕ) (x r y z : ℝ) :=
  ∫ v in Ioi (0:ℝ), trueIntegrand adj n x r y z v

lemma true_integrable_tail {n : ℕ} {x r y z : ℝ} (adj : Bool) (hn : 513 ≤ n)
    (hxy : x = 1-2*y) (hu : x^2+r^2=1) (hr : 0 < r) (hnr : 1.99 < n*r)
    (hy : 0 ≤ y) (hy' : y < 1) (hz : 0 ≤ z) (hz' : z ≤ 1) :
    IntegrableOn (trueIntegrand adj n x r y z) (Ioi 0.32) := by
  have hc : Continuous (trueIntegrand adj n x r y z) :=
    (adjMass_cont n y z).smul (component_cont adj n hu y z)
  apply Integrable.mono' (tail_integrable (n:=(n:ℝ)) (by exact_mod_cast hn))
    hc.aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
  exact true_tail adj hn hxy hu hr hnr hy hy' hz hz' (le_of_lt hv)

lemma true_integrable {n : ℕ} {x r y z : ℝ} (adj : Bool) (hn : 513 ≤ n)
    (hxy : x = 1-2*y) (hu : x^2+r^2=1) (hr : 0 < r) (hnr : 1.99 < n*r)
    (hy : 0 ≤ y) (hy' : y < 1) (hz : 0 ≤ z) (hz' : z ≤ 1) :
    IntegrableOn (trueIntegrand adj n x r y z) (Ioi 0) := by
  have hc : Continuous (trueIntegrand adj n x r y z) :=
    (adjMass_cont n y z).smul (component_cont adj n hu y z)
  apply ((hc.integrableOn_Icc (a:=0) (b:=0.32)).union
    (true_integrable_tail adj hn hxy hu hr hnr hy hy' hz hz')).mono_set
  intro t ht
  exact (le_or_gt t 0.32).imp (fun h => ⟨(le_of_lt ht),h⟩) id

lemma tail_remainder {n : ℕ} {x r y z : ℝ} (adj : Bool) (hn : 513 ≤ n)
    (hxy : x = 1-2*y) (hu : x^2+r^2=1) (hr : 0 < r) (hnr : 1.99 < n*r)
    (hy : 0 ≤ y) (hy' : y < 1) (hz : 0 ≤ z) (hz' : z ≤ 1) :
    ‖fullVector adj n x r y z - (∫ v in (0:ℝ)..0.32, trueIntegrand adj n x r y z v)‖ ≤
      ∫ v in Ioi 0.32, tailMajor n v := by
  have ht := true_integrable_tail adj hn hxy hu hr hnr hy hy' hz hz'
  have hp := true_integrable adj hn hxy hu hr hnr hy hy' hz hz'
  unfold fullVector
  rw [← intervalIntegral.integral_interval_add_Ioi hp ht,add_sub_cancel_left]
  apply (norm_integral_le_integral_norm _).trans
  exact setIntegral_mono_on ht.norm (tail_integrable (by exact_mod_cast hn)) measurableSet_Ioi
    (fun v hv => true_tail adj hn hxy hu hr hnr hy hy' hz hz' (le_of_lt hv))

def mainError (n : ℕ) (x r y z : ℝ) :=
  (∫ v in (0:ℝ)..0.32, boundOne n r y z v) +
    2 * (∫ v in (0:ℝ)..0.32, allowance x (n*shape z) (2*n*y) v) +
    (∫ v in (0:ℝ)..0.32, correction x (n*shape z) (2*n*y) (shape z) v)

theorem section_five {n : ℕ} {x r y z scale : ℝ} (adj : Bool) (hn : 513 ≤ n)
    (hx : 0 ≤ x) (hxy : x = 1-2*y) (hu : x^2+r^2=1) (hr : 0 < r)
    (hnr : 1.99 < n*r) (hy : 0 ≤ y) (hz : 0 ≤ z) (hz' : z ≤ 1)
    (hs : 0 ≤ scale) (hs' : scale ≤ 2*n) :
    scale * ‖fullVector adj n x r y z - model n x r y z‖ <
      scale * mainError n x r y z + 0.001 := by
  have hy' : y < 1 := by linarith
  have hk : 513 ≤ (n:ℝ) := by exact_mod_cast hn
  have ht := tail_remainder adj hn hxy hu hr hnr hy hy' hz hz'
  have hl := local_estimate adj hn hx hxy hu hr hy hz hz' (by norm_num : (0:ℝ) ≤ 0.32) le_rfl
  have hm := (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add ht hl)
  have h₁ := mul_le_mul_of_nonneg_right hs' ((norm_nonneg _).trans ht)
  have h₂ := mul_le_mul_of_nonneg_right hs'
    (show 0 ≤ ∫ v in Ioi 0.32, phaseWeight (n*shape z) (2*n*y) v from
      integral_nonneg (fun _ => (exp_pos _).le))
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left hm hs)
  unfold localError mainError
  linarith only [h₁,h₂,tail_small hk,model_tail_small (z:=z) hk hy]

#print axioms section_five
end
end BorosMoll
