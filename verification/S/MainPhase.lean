import Density
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

namespace BorosMoll
open Real MeasureTheory Set
noncomputable section

lemma jacobian_cont : Continuous jacobian := by
  have hD : Continuous (dslope sinh (0:ℝ)) := by
    apply continuous_iff_continuousAt.mpr
    intro s
    rcases eq_or_ne s 0 with rfl|h
    · exact continuousAt_dslope_same.mpr (hasDerivAt_sinh _).differentiableAt
    · exact (continuousAt_dslope_of_ne h).mpr continuous_sinh.continuousAt
  have nz : ∀ v, dslope sinh (0:ℝ) v ≠ 0 := by
    intro v
    rcases eq_or_ne v 0 with rfl|h
    · simp [dslope_same,Real.deriv_sinh]
    · rw [dslope_of_ne _ h,slope_def_field,sinh_zero,sub_zero,sub_zero]
      exact div_ne_zero (mt sinh_eq_zero.mp h) h
  have e : jacobian = fun s => √(cosh s / dslope sinh (0:ℝ) s) / cosh s ^ 2 := by
    ext s
    rcases eq_or_ne s 0 with rfl|h
    · simp [jacobian,dslope_same,Real.deriv_sinh]
    · rw [jacobian,if_neg h,tanh_eq_sinh_div_cosh, dslope_of_ne _ h,
        slope_def_field, sinh_zero,sub_zero,sub_zero,div_div_eq_mul_div,div_div_eq_mul_div,
        mul_comm s]
  rw [e]
  exact (continuous_cosh.div hD nz).sqrt.div (continuous_cosh.pow 2)
    (fun x => pow_ne_zero _ (cosh_pos x).ne')

lemma weight_integrable {A B : ℝ} (ha : 0 < A) :
    Integrable (phaseWeight A B) := by
  have hi := (integrable_exp_neg_mul_sq (show 0 < A/2 by positivity)).const_mul
    (exp ((2.5-B)^2/(2*A)))
  have hc : Continuous (phaseWeight A B) := by unfold phaseWeight; fun_prop
  apply Integrable.mono' hi hc.aestronglyMeasurable
  apply Filter.Eventually.of_forall
  intro v
  change ‖exp _‖ ≤ exp _ * exp _
  rw [Real.norm_of_nonneg (exp_pos _).le, ← exp_add,exp_le_exp]
  field_simp
  nlinarith [sq_nonneg (A*v-(2.5-B))]

def massF (n x y z v : ℝ) := density n x y v ((1+z)*v/2) ((1-z)*v/2)
def shape (z : ℝ) := (1+z^2)/2

lemma massF_cont {n x y z : ℝ} (hx : 0 ≤ x) (hh : x ≤ 1)
    (hy : 0 ≤ y) (hy' : y < 1) : Continuous (massF n x y z) := by
  have ht : Continuous (tilt y) := by unfold tilt; fun_prop
  have ht' := ht.log (fun v => (tilt_pos hy hy' v).ne')
  have hs := (stretch_cont hx hh).log (fun v => (stretch_pos hx hh v).ne')
  have hc := continuous_cosh.log (fun v => (cosh_pos v).ne')
  have hj := jacobian_cont
  have hp : Continuous (fun v : ℝ => (1+z)*v/2) := by fun_prop
  have hq : Continuous (fun v : ℝ => (1-z)*v/2) := by fun_prop
  exact ((hj.comp hp).mul (hj.comp hq)).mul
    (Real.continuous_exp.comp (((continuous_const (y := n)).mul
      ((ht'.sub ((continuous_const (y := (2:ℝ))).mul (hc.comp hp))).sub
        ((continuous_const (y := (2:ℝ))).mul (hc.comp hq)))).sub
      ((continuous_const (y := (1.5:ℝ))).mul hs)))

/-- Section 5.1, estimate (2), with the exact tilted beta density in
    logarithmic form. The phase is an arbitrary continuous unit vector. -/
theorem main_phase {n x y z d : ℝ}
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {U : ℝ → E} (hU : Continuous U) (hunit : ∀ u, ‖U u‖ = 1)
    (hn : 0 < n) (hx : 0 ≤ x) (hh : x ≤ 1)
    (hy : 0 ≤ y) (hy' : y < 1) (hz : 0 ≤ z) (hz' : z ≤ 1)
    (hd : 0 ≤ d) (hmax : d ≤ 0.32) :
    ‖(∫ v in (0:ℝ)..d, massF n x y z v • U (travel x v)) -
      (∫ v in Ioi (0:ℝ), phaseWeight (n*shape z) (2*n*y) v • U v)‖ ≤
      2 * (∫ v in (0:ℝ)..d, allowance x (n*shape z) (2*n*y) v) +
      (∫ v in (0:ℝ)..d, correction x (n*shape z) (2*n*y) (shape z) v) +
      (∫ v in Ioi d, phaseWeight (n*shape z) (2*n*y) v) := by
  have ha : 0 < n*shape z := by unfold shape; positivity
  have ha' : shape z ≤ 1 := by unfold shape; nlinarith
  have h (v : ℝ) (hv : v ∈ Icc (0:ℝ) d) :=
    density_log hn.le hx hh
      (show 0 ≤ (1+z)*v/2 from div_nonneg (mul_nonneg (by linarith) hv.1) (by norm_num))
      (show 0 ≤ (1-z)*v/2 from div_nonneg (mul_nonneg (by linarith) hv.1) (by norm_num))
      hy hy' hv.1 ha' (by unfold shape;ring)
  exact phase_integral hU hunit hx hh ha.le (by positivity) hd hmax
    (massF_cont hx hh hy hy') (fun v hv => (h v hv).1)
    (fun v hv => (h v hv).2.1) (fun v hv => (h v hv).2.2)
    (weight_integrable ha).integrableOn

#print axioms main_phase
end
end BorosMoll
