import RayBound

namespace BorosMoll
open Real Set MeasureTheory Filter
open scoped Topology
noncomputable section

lemma mass_plain (c : ℝ) : halfMass c 0 = √(π/c)/2 := by
  simpa [halfMass] using integral_gaussian_Ioi c

lemma tilted_bounds {c b : ℝ} (hc : 0 < c) (hb : 0 ≤ b) :
    0 ≤ halfMass c b ∧ halfMass c b ≤ √(π/c)/2 := by
  have hi : Integrable (fun u => exp (-c*u^2-b*u)) := by
    have h : (fun u : ℝ => exp (-c*u^2-b*u)) = phaseWeight c (b+2.5) := by
      ext u; unfold phaseWeight;ring_nf
    rw [h];exact weight_integrable hc
  unfold halfMass
  rw [←integral_gaussian_Ioi]
  refine ⟨integral_nonneg (fun u => (exp_pos _).le),?_⟩
  apply setIntegral_mono_on hi.integrableOn (integrable_exp_neg_mul_sq hc).integrableOn measurableSet_Ioi
  exact fun u hu => exp_le_exp.mpr (sub_le_self _ (mul_nonneg hb (le_of_lt hu)))

lemma half_moment {c : ℝ} (hc : 0 < c) :
    (∫ u in Ioi (0:ℝ), u*exp (-c*u^2)) = 1/(2*c) := by
  have hd (u : ℝ) : HasDerivAt (fun t => -exp (-c*t^2)/(2*c)) (u*exp (-c*u^2)) u := by
    convert ((((hasDerivAt_id' u).pow 2).const_mul (-c)).exp.neg.div_const (2*c)) using 1 <;> try rfl
    simp;field_simp
  have ht : Tendsto (fun u : ℝ => exp (-c*u^2)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp ((tendsto_pow_atTop (by norm_num : (2:ℕ) ≠ 0)).const_mul_atTop_of_neg
      (neg_neg_of_pos hc))
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' (a:=0) (fun u _ => hd u)
    (integrable_mul_exp_neg_mul_sq hc).integrableOn (ht.neg.div_const (2*c))
  simpa [neg_div] using h

lemma low_point {c b u : ℝ} (hc : 0.5 ≤ c) (hb : -0.111 ≤ b) (hb' : b ≤ 0) (hu : 0 ≤ u)
    (k : ℝ) :
    ‖gau c b k u - gau c 0 k u‖ ≤ 0.12*(u*exp (-0.4*u^2)) := by
  have ht : exp 0.04 ≤ 1.05 := by
    have h := Real.one_sub_le_exp_neg 0.04
    rw [exp_neg,←one_div,le_div_iff₀ (exp_pos _)] at h
    linarith
  have h₁ : exp (-c*u^2-b*u) ≤ 1.05*exp (-0.4*u^2) := by
    apply le_trans _ (mul_le_mul_of_nonneg_right ht (exp_pos _).le)
    rw [←exp_add,exp_le_exp]
    nlinarith [mul_le_mul_of_nonneg_right hc (sq_nonneg u),sq_nonneg (u-0.555)]
  have h₂ : exp (-c*u^2) ≤ exp (-c*u^2-b*u) := exp_le_exp.mpr (by nlinarith)
  have h₃ : log (exp (-c*u^2-b*u)/exp (-c*u^2)) ≤ 0.111*u := by
    rw [log_div (exp_pos _).ne' (exp_pos _).ne',log_exp,log_exp]
    nlinarith
  have h := posPart_from_log (exp_pos _) (exp_pos _) h₃ h₁ (by positivity)
  have he (d : ℝ) : gau c d k u = (exp (-c*u^2-d*u):ℂ) * Complex.exp (↑(k*u)*Complex.I) := by
    rw [gau,Complex.exp_add,Complex.ofReal_exp]
  rw [he,he,←sub_mul,norm_mul,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
    zero_mul,sub_zero,abs_of_nonneg (sub_nonneg.mpr h₂),Complex.norm_exp]
  simp
  simp only [neg_mul] at h; simp only [neg_mul] at h₂
  nlinarith only [(le_max_left _ _).trans h, show 0 ≤ u*exp (-(0.4*u^2)) by positivity]

lemma low_shift {c b : ℝ} (hc : 0.5 ≤ c) (hb : -0.111 ≤ b) (hb' : b ≤ 0) (k : ℝ) :
    ‖fourier c b k - fourier c 0 k‖ ≤ 0.15 := by
  have h : 0 < c := by linarith
  have ht : (0:ℝ) < 0.4 := by norm_num
  have h₁ := gau_integrable h b k
  have h₂ := gau_integrable h 0 k
  unfold fourier
  rw [←integral_sub h₁ h₂]
  apply (norm_integral_le_integral_norm _).trans
  apply (setIntegral_mono_on (h₁.sub h₂).norm
    (((integrable_mul_exp_neg_mul_sq ht).const_mul 0.12).integrableOn)
    measurableSet_Ioi (fun u hu => low_point hc hb hb' (le_of_lt hu) k)).trans
  rw [integral_const_mul,half_moment ht]
  norm_num

lemma low_base {c k : ℝ} (hc : 0.5 ≤ c) (hc' : c ≤ 1) (hk : 0 < k) (hk' : k ≤ 1) :
    0.68 ≤ (fourier c 0 k).re := by
  have hp : 0 < c := by linarith
  have he : exp (1/2) ≤ 1.65 := by
    have h : exp (1/2)^2 = exp 1 := by rw [sq,←exp_add];norm_num
    nlinarith [exp_one_lt_d9]
  have hx : c*exp (2*damping c k) ≤ 1.65 := by
    apply le_trans _ he
    rw [←log_le_log_iff (mul_pos hp (exp_pos _)) (exp_pos _),log_mul hp.ne' (exp_pos _).ne',
      log_exp,log_exp]
    unfold damping
    apply (add_le_add_left (Real.log_le_sub_one_of_pos hp) _).trans
    field_simp
    nlinarith
  rw [fourier_cosine hp hk,mass_plain,exp_neg]
  have hs := Real.sq_sqrt (by positivity : 0 ≤ π/c)
  have hxp : 0 < exp (damping c k) := exp_pos _
  field_simp
  apply le_of_sq_le_sq _ (by positivity)
  rw [hs]
  rw [le_div_iff₀ hp]
  rw [show 2*damping c k = damping c k + damping c k by ring,exp_add] at hx
  nlinarith [Real.pi_gt_d2]

theorem low_project {c b k : ℝ} (hc : 0.5 ≤ c) (hc' : c ≤ 1)
    (hb : -0.111 ≤ b) (hb' : b ≤ 0) (hk : 0 < k) (hk' : k ≤ 1) :
    0.53 ≤ (fourier c b k).re := by
  have h := (Complex.abs_re_le_norm _).trans (low_shift hc hb hb' k)
  rw [Complex.sub_re,abs_le] at h
  linarith [low_base hc hc' hk hk']
#print axioms low_project
end
end BorosMoll
