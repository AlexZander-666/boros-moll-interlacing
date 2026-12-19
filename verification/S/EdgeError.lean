import Edge

namespace BorosMoll
open Real Set MeasureTheory
noncomputable section

lemma osc_diff {p a b : ℝ} {z : ℂ} (hp : 0 ≤ p) (hz : ‖z‖ = 1) :
    ‖osc p a z-osc p b z‖ ≤ p*|a-b| := by
  let f := fun t => osc p t z
  let g := fun t => Complex.exp (↑(p*t) * Complex.I) * (p * Complex.I) * z
  have h (t : ℝ) : HasDerivAt f (g t) t := by
    have d := ((((hasDerivAt_id' t).const_mul p).ofReal_comp.mul_const Complex.I).cexp).mul_const z
    simpa only [mul_one,f,g,osc] using d
  have k (t : ℝ) : ‖g t‖ ≤ p := by
    simp [g,hz,Complex.norm_exp,abs_of_nonneg hp]
  rcases le_total b a with hab|hab
  · rw [abs_of_nonneg (sub_nonneg.mpr hab)]
    exact norm_image_sub_le_of_norm_deriv_le_segment'
      (fun t _ => (h t).hasDerivWithinAt) (fun t _ => k t) _ (right_mem_Icc.mpr hab)
  · rw [norm_sub_rev,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr hab)]
    exact norm_image_sub_le_of_norm_deriv_le_segment'
      (fun t _ => (h t).hasDerivWithinAt) (fun t _ => k t) _ (right_mem_Icc.mpr hab)

namespace Edge
variable {n : ℕ} {x r y z : ℝ} (H : Edge n x r y z)
include H

lemma phase_shift {v : ℝ} (hv : 0 ≤ v) (hd : v ≤ 0.04) :
    |travel x v-v| ≤ 0.525*v^2 := by
  have h (t : ℝ) (ht : t ∈ Icc 0 v) : |stretch x t-1| ≤ 1.05*t :=
    H.edge_stretch ht.1 (by linarith [ht.2]) (by norm_num) (by linarith [ht.2])
  have hc : Continuous (stretch x) := continuous_iff_continuousAt.mpr (fun t =>
    (radius_deriv (r:=1) H.xa t).continuousAt)
  have hl : Continuous (fun t : ℝ => 1 - 1.05*t) := by fun_prop
  have hu : Continuous (fun t : ℝ => 1 + 1.05*t) := by fun_prop
  have hi : Continuous (fun t : ℝ => 1.05*t) := by fun_prop
  have lo := intervalIntegral.integral_mono_on (μ:=volume) hv (hl.intervalIntegrable _ _)
    (hc.intervalIntegrable _ _) (fun t ht => by linarith [(abs_le.mp (h t ht)).1])
  have up := intervalIntegral.integral_mono_on (μ:=volume) hv (hc.intervalIntegrable _ _)
    (hu.intervalIntegrable _ _) (fun t ht => by linarith [(abs_le.mp (h t ht)).2])
  rw [intervalIntegral.integral_sub intervalIntegrable_const (hi.intervalIntegrable _ _),
    intervalIntegral.integral_const,intervalIntegral.integral_const_mul,integral_id] at lo
  rw [intervalIntegral.integral_add intervalIntegrable_const (hi.intervalIntegrable _ _),
    intervalIntegral.integral_const,intervalIntegral.integral_const_mul,integral_id] at up
  simp at lo up
  unfold travel
  rw [abs_le];constructor <;> linarith

lemma phase_diff {v : ℝ} (hv : 0 ≤ v) (hd : v ≤ 0.04) :
    ‖reference n x r (travel x v) - reference n x r v‖ ≤ 0.0037*(rate n y v)^2 := by
  have hp := mul_pos H.fn H.hr
  obtain ⟨hu,he,hv'⟩ := H.rate_small hv
  apply (osc_diff hp.le (Y_init H.hr H.ni)).trans
  apply (mul_le_mul_of_nonneg_left (H.phase_shift hv hd) hp.le).trans
  have hk : freq n*r*v ≤ 1.74*rate n y v := by
    have h := mul_le_mul_of_nonneg_right H.wave_le.le hu
    unfold wave at h
    rwa [mul_assoc,he] at h
  nlinarith only [mul_le_mul hk hv' hv (by positivity),sq_nonneg (rate n y v)]

lemma mass_edges {v : ℝ} (hv : 0 ≤ v) :
    0 < adjMass n y z v ∧
    |log (adjMass n y z v)+rate n y v| ≤ 0.012*(rate n y v)^2 ∧
    log (adjMass n y z v) ≤ -rate n y v + rate n y v*v := by
  have he : pval z v^2 + qval z v^2 = shape z*v^2 := by unfold pval qval shape; ring
  have hp : 0 ≤ pval z v := by have := H.hz; unfold pval; positivity
  have hq : 0 ≤ qval z v := div_nonneg (mul_nonneg (sub_nonneg.mpr H.hZ) hv) (by norm_num)
  have hs : shape z ≤ 1 := by unfold shape; nlinarith [H.hz,H.hZ]
  have hm := density_log H.np.le (by norm_num : (0:ℝ) ≤ 0) (by norm_num) hp hq H.yp.le H.hY hv hs he
  have hl : -(n*shape z)*v^2-(2*n*y)*v+1.5*0*v-shape z*v^2 ≤
      log (massF n 0 y z v) := hm.2.1
  have hpos := (mass_upper n H.yp.le H.hY H.hz H.hZ hv).1
  rw [mass_relation H.yp.le H.hY,log_mul hpos.ne' (exp_pos _).ne',log_exp] at hl
  have hu : log (adjMass n y z v) ≤ -rate n y v + rate n y v*v := by
    obtain ⟨gp,_,up⟩ := jacobian_bounds hp
    obtain ⟨gq,_,uq⟩ := jacobian_bounds hq
    have hw := (W_bounds H.yp.le H.hY H.hz H.hZ hv).1
    have h₁ := susc_bounds H.hz H.hZ hv
    unfold adjMass rate
    rw [log_mul (mul_pos gp gq).ne' (pow_pos hw n).ne',log_mul gp.ne' gq.ne',log_pow,
      W,log_mul h₁.1.ne' (tilt_pos H.yp.le H.hY _).ne']
    have hq' := Real.log_nonpos h₁.1.le h₁.2.1
    linarith [mul_le_mul_of_nonneg_left (add_le_add hq' (tilt_log H.yp.le H.hY hv).2) H.np.le]
  refine ⟨hpos,?_,hu⟩
  obtain ⟨ha,hb,hc⟩ := H.rate_small hv
  have hh := mul_le_mul_of_nonneg_right H.width_mul ha
  rw [mul_assoc,hb] at hh
  have hn := H.np
  rw [abs_le]
  constructor
  · have h₁ := mul_le_mul_of_nonneg_right hs (sq_nonneg v)
    have h₂ := mul_le_mul_of_nonneg_left h₁ hn.le
    have h₃ := mul_le_mul hh hc hv (by positivity)
    have h₄ : -(v^2/2) ≤ log (stretch 0 v) := by
      simp [stretch,Real.log_inv]; linarith [(log_cosh_bounds hv).2]
    unfold rate at *
    nlinarith only [hl,h₁,h₂,h₃,h₄,pow_le_pow_left₀ hv hc 2,sq_nonneg (2*n*y*v)]
  · nlinarith [mul_le_mul_of_nonneg_left hc ha,sq_nonneg (rate n y v)]

lemma mass_near {v : ℝ} (hv : 0 ≤ v) (hd : v ≤ 0.04) :
    adjMass n y z v ≤ exp (-0.96*rate n y v) ∧
    |adjMass n y z v - exp (-rate n y v)| ≤
      0.012*(rate n y v)^2*exp (-0.96*rate n y v) := by
  obtain ⟨ha,he,h₁⟩ := H.mass_edges hv
  have hu := (H.rate_small hv).1
  have h₂ : adjMass n y z v ≤ exp (-0.96*rate n y v) := by
    rw [←log_le_log_iff ha (exp_pos _),log_exp]
    nlinarith
  have h₃ : exp (-rate n y v) ≤ exp (-0.96*rate n y v) := exp_le_exp.mpr (by linarith)
  refine ⟨h₂,?_⟩
  have e := posPart_from_log ha (exp_pos (-rate n y v))
    (by rw [log_div ha.ne' (exp_pos _).ne',log_exp]; linarith [(abs_le.mp he).2]) h₂
    (by positivity : 0 ≤ 0.012*(rate n y v)^2)
  have e' := posPart_from_log (exp_pos (-rate n y v)) ha
    (by rw [log_div (exp_pos _).ne' ha.ne',log_exp]; linarith [(abs_le.mp he).1]) h₃
    (by positivity : 0 ≤ 0.012*(rate n y v)^2)
  rw [abs_le]
  exact ⟨by linarith [(le_max_left _ _).trans e'],(le_max_left _ _).trans e⟩

end Edge

def nearMajor (P u : ℝ) :=
  exp (-0.94*u) * ((0.012+P)*u+(0.012+0.0037+0.0083+0.00004)*u^2+0.0083*P*u^3)

def midMajor (u : ℝ) :=
  exp (-0.66*u) * ((1+0.85*u)*(1+0.0083*u^2)+0.00004*u^2)

def edgeModel (n : ℕ) (x r y v : ℝ) :=
  exp (-rate n y v) • reference n x r v

namespace Edge
variable {n : ℕ} {x r y z : ℝ} (H : Edge n x r y z)
include H

lemma near_error {v : ℝ} (adj : Bool) (hv : 0 ≤ v) (hd : v ≤ 0.04) :
    ‖trueIntegrand adj n x r y z v - edgeModel n x r y v‖ ≤
      nearMajor (loss n r) (rate n y v) := by
  let m := adjMass n y z v
  let u := rate n y v
  let P := loss n r
  let Y := Yn n x r v
  let Z := component adj n x r y z v
  let R := reference n x r
  have hu : 0 ≤ u := (H.rate_small hv).1
  have hp : 0 < P := H.loss_pos
  have hm : 0 < m := (H.mass_edges hv).1
  obtain ⟨hb,hc⟩ := H.mass_near hv hd
  obtain ⟨hy,h₁,_⟩ := normalized_flow H.hr H.ni H.hu hv
  have h₂ := H.near_component adj hv hd
  have h₃ := H.phase_diff hv hd
  have hr : ‖R v‖ = 1 := osc_unit (Y_init H.hr H.ni) _ _
  have h₄ : ‖Z-R v‖ ≤
      (P*u+0.0083*u^2*(1+P*u)+0.00004*u^2+0.012*u+0.0037*u^2)*exp (3*v) := by
    apply (norm_sub_le_norm_sub_add_norm_sub Z Y _).trans
    apply (add_le_add h₂ ((norm_sub_le_norm_sub_add_norm_sub Y (R (travel x v)) _).trans
      (add_le_add h₁ h₃))).trans
    have hg : 3*v ≤ 0.012*u := by
      change 3*v ≤ 0.012*rate n y v
      linarith [(H.rate_small hv).2.2]
    have hf := le_mul_of_one_le_right (show 0 ≤ 0.0037*u^2 by positivity)
      (one_le_exp_iff.mpr (by positivity : 0 ≤ 3*v))
    have hj := mul_le_mul_of_nonneg_left hy
      (show 0 ≤ P*u+0.0083*u^2*(1+P*u)+0.00004*u^2 by positivity)
    nlinarith only [hj,hf,mul_le_mul_of_nonneg_right hg (exp_pos (3*v)).le]
  change ‖m • Z - exp (-u) • R v‖ ≤ nearMajor P u
  apply (norm_sub_le_norm_sub_add_norm_sub _ (m • R v) _).trans
  rw [←smul_sub,←sub_smul,norm_smul,norm_smul,hr,mul_one,
    Real.norm_of_nonneg hm.le,Real.norm_eq_abs]
  apply (add_le_add (mul_le_mul hb h₄ (norm_nonneg _) (exp_pos _).le) hc).trans
  unfold nearMajor
  have hs : exp (-0.96*u)*exp (3*v) ≤ exp (-0.94*u) := by
    rw [←exp_add,exp_le_exp]
    unfold u
    linarith [(H.rate_small hv).2.2,(H.rate_small hv).1]
  have hs' : exp (-0.96*u) ≤ exp (-0.94*u) := exp_le_exp.mpr (by linarith)
  have hg := mul_le_mul_of_nonneg_left hs
    (show 0 ≤ P*u+0.0083*u^2*(1+P*u)+0.00004*u^2+0.012*u+0.0037*u^2 by positivity)
  nlinarith only [hg,mul_le_mul_of_nonneg_left hs' (show 0 ≤ 0.012*u^2 by positivity)]

lemma mid_error {v : ℝ} (adj : Bool) (hv : 0 ≤ v) (hd : v ≤ 0.32) :
    ‖trueIntegrand adj n x r y z v‖ ≤ midMajor (rate n y v) := by
  let u := rate n y v
  have hu : 0 ≤ u := (H.rate_small hv).1
  have hc : v ≤ 0.0039*u := (H.rate_small hv).2.2
  obtain ⟨hp,_,hl⟩ := H.mass_edges hv
  have hm : adjMass n y z v*exp (3*v) ≤ exp (-0.66*u) := by
    rw [←exp_log hp,←exp_add,exp_le_exp]
    change log (adjMass n y z v) ≤ -u+u*v at hl
    nlinarith
  have h₁ := H.mid_component adj hv hd
  have h₂ := (normalized_flow H.hr H.ni H.hu hv).1
  rw [trueIntegrand,norm_smul,Real.norm_of_nonneg hp.le]
  apply (mul_le_mul_of_nonneg_left ((norm_le_norm_sub_add _ (Yn n x r v)).trans
    (add_le_add h₁ le_rfl)) hp.le).trans
  rw [←add_one_mul]
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₂ (by positivity)) hp.le).trans
  unfold midMajor
  convert mul_le_mul_of_nonneg_right hm
    (show 0 ≤ (1+0.85*u)*(1+0.0083*u^2)+0.00004*u^2 by positivity) using 1
  unfold u;ring

#print axioms near_error
#print axioms mid_error
end Edge
end
end BorosMoll
