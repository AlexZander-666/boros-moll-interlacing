import Pointwise

namespace BorosMoll
open Real Set MeasureTheory
noncomputable section

lemma reference_cont (n : ℕ) (x r : ℝ) : Continuous (reference n x r) := by
  unfold reference osc
  fun_prop

lemma W_cont (y z : ℝ) : Continuous (W y z) := by
  have hp : Continuous (pval z) := by unfold pval; fun_prop
  have hq : Continuous (qval z) := by unfold qval; fun_prop
  have h : Continuous (susc z) :=
    continuous_const.div (((continuous_cosh.comp hp).pow 2).mul ((continuous_cosh.comp hq).pow 2))
      (fun t => mul_ne_zero (pow_ne_zero _ (cosh_pos _).ne') (pow_ne_zero _ (cosh_pos _).ne'))
  exact h.mul (show Continuous (tilt y) by unfold tilt;fun_prop)

lemma adjMass_cont (n : ℕ) (y z : ℝ) : Continuous (adjMass n y z) := by
  have hp : Continuous (pval z) := by unfold pval; fun_prop
  have hq : Continuous (qval z) := by unfold qval; fun_prop
  have hw := W_cont y z
  exact ((jacobian_cont.comp hp).mul (jacobian_cont.comp hq)).mul (hw.pow n)

lemma continuous_v2 {f : ℝ → ℂ} (hr : Continuous (fun v => (f v).re))
    (hi : Continuous (fun v => (f v).im)) : Continuous f := by
  have he : f = fun v => ((f v).re:ℂ)+((f v).im:ℂ)*Complex.I := by
    ext1 v
    exact (Complex.re_add_im _).symm
  rw [he]
  fun_prop

lemma component_cont (adj : Bool) (n : ℕ) {x r : ℝ} (hu : x^2+r^2=1)
    (y z : ℝ) : Continuous (component adj n x r y z) := by
  have hx : |x| ≤ 1 := by rw [abs_le]; constructor <;> nlinarith [sq_nonneg r]
  have ha : Continuous (axis x) := continuous_iff_continuousAt.mpr
    (fun t => (axis_deriv hu t).continuousAt)
  have hb : Continuous (radius x r) := continuous_iff_continuousAt.mpr
    (fun t => (radius_deriv hx t).continuousAt)
  have ht : Continuous (stretch x) := continuous_iff_continuousAt.mpr
    (fun t => (radius_deriv (r:=1) hx t).continuousAt)
  have hc (m : ℕ) : Continuous (C m) := continuous_iff_continuousAt.mpr
    (fun t => ((jac_ode m).dC t).continuousAt)
  have hd : Continuous (D n) := continuous_iff_continuousAt.mpr
    (fun t => ((jac_ode n).dD t).continuousAt)
  have hl (m : ℕ) : Continuous (L m) := continuous_iff_continuousAt.mpr
    (fun t => (L_deriv m t).continuousAt)
  have hw := W_cont y z
  have he : Continuous (excess z) := by unfold excess; fun_prop
  have hs (m : ℕ) : Continuous (fun v => S m (axis x v) (excess z v)) := by
    unfold S;fun_prop
  have hi : Continuous (fun v => S₁ n (axis x v) (excess z v)) := by
    unfold S₁ L₁;fun_prop
  apply Continuous.div_const
  apply continuous_v2
  all_goals cases adj <;> simp only [fieldVec,rawNext,rawSlope,rawJ,v2,ite_false,
    ite_true,Bool.false_eq_true] <;> fun_prop

lemma boundOne_cont (n : ℕ) (r y z : ℝ) : Continuous (boundOne n r y z) := by
  unfold boundOne errVec errP boundJ elim phaseDelta
  fun_prop

lemma integrated_dist {A B : ℝ → ℂ} {e : ℝ → ℝ} {d : ℝ} (hd : 0 ≤ d)
    (ha : Continuous A) (hb : Continuous B) (he : Continuous e)
    (h : ∀ t ∈ Icc 0 d, ‖A t - B t‖ ≤ e t) :
    ‖(∫ t in (0:ℝ)..d, A t) - (∫ t in (0:ℝ)..d, B t)‖ ≤ ∫ t in (0:ℝ)..d, e t := by
  rw [← intervalIntegral.integral_sub (ha.intervalIntegrable _ _) (hb.intervalIntegrable _ _)]
  refine le_trans ?_ (intervalIntegral.integral_mono_on hd
    ((ha.sub hb).norm.intervalIntegrable _ _) (he.intervalIntegrable _ _) h)
  rw [intervalIntegral.integral_of_le hd,intervalIntegral.integral_of_le hd]
  exact norm_integral_le_integral_norm _

def trueIntegrand (adj : Bool) (n : ℕ) (x r y z v : ℝ) :=
  adjMass n y z v • component adj n x r y z v

def model (n : ℕ) (x r y z : ℝ) :=
  ∫ v in Ioi (0:ℝ), phaseWeight (n*shape z) (2*n*y) v • reference n x r v

def localError (n : ℕ) (x r y z d : ℝ) :=
  (∫ v in (0:ℝ)..d, boundOne n r y z v) +
    (2 * (∫ v in (0:ℝ)..d, allowance x (n*shape z) (2*n*y) v) +
      (∫ v in (0:ℝ)..d, correction x (n*shape z) (2*n*y) (shape z) v) +
      (∫ v in Ioi d, phaseWeight (n*shape z) (2*n*y) v))

theorem local_estimate {n : ℕ} {x r y z d : ℝ} (adj : Bool) (hn : 513 ≤ n)
    (hx : 0 ≤ x) (hxy : x = 1-2*y) (hu : x^2+r^2=1) (hr : 0 < r)
    (hy : 0 ≤ y) (hz : 0 ≤ z) (hz' : z ≤ 1) (hd : 0 ≤ d) (hmax : d ≤ 0.32) :
    ‖(∫ v in (0:ℝ)..d, trueIntegrand adj n x r y z v) - model n x r y z‖ ≤
      localError n x r y z d := by
  have hh : x ≤ 1 := by linarith
  have hy' : y < 1 := by linarith
  have hn' : 0 < n := by omega
  have hv : Continuous (travel x) := continuous_iff_continuousAt.mpr
    (fun t => (travel_deriv hx hh t).continuousAt)
  have ht : Continuous (trueIntegrand adj n x r y z) :=
    (adjMass_cont n y z).smul (component_cont adj n hu y z)
  have hm : Continuous (fun v => massF n x y z v • reference n x r (travel x v)) :=
    (massF_cont hx hh hy hy').smul ((reference_cont n x r).comp hv)
  have h₁ := integrated_dist hd ht hm (boundOne_cont n r y z)
    (fun t ht => first_bound adj hn hx hxy hu hr hy hz hz' ht.1 (ht.2.trans hmax))
  have h₂ := main_phase (reference_cont n x r)
    (fun t => osc_unit (Y_init hr hn') _ _) (Nat.cast_pos.mpr hn') hx hh hy hy' hz hz' hd hmax
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add h₁ h₂)

#print axioms local_estimate
end
end BorosMoll
