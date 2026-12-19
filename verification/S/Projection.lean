import HighFreq

namespace BorosMoll
open Real Set MeasureTheory
noncomputable section

def fourierWave (a b k z : ℝ) := fourier (a*shape z) b k

lemma wave_cont {a : ℝ} (ha : 0 < a) (b k : ℝ) : Continuous (fourierWave a b k) := by
  have he : Integrable (fun u : ℝ => exp (-(a/2)*u^2-b*u)) := by
    have h : (fun u : ℝ => exp (-(a/2)*u^2-b*u)) = phaseWeight (a/2) (b+2.5) := by
      ext u; unfold phaseWeight;ring_nf
    rw [h];exact weight_integrable (by positivity)
  apply continuous_of_dominated (F:=fun z => gau (a*shape z) b k)
    (bound:=fun u => exp (-(a/2)*u^2-b*u)) _ _ he.integrableOn
  · exact Filter.Eventually.of_forall (fun u => by unfold gau shape; fun_prop)
  · exact fun z => (gau_integrable (by unfold shape; positivity) b k).aestronglyMeasurable
  · intro z
    apply Filter.Eventually.of_forall
    intro u
    rw [gau_norm,exp_le_exp,shape]
    nlinarith [show 0 ≤ a*z^2*u^2 by positivity]

lemma model_wave {t : ℝ} (ht : 0 < t) (n : ℕ) (x r y z : ℝ) :
    model n x r y z =
    t • (fourierWave (n*t^2) (2*n*y*t-2.5*t) (freq n*r*t) z * Yn n x r 0) := by
  have h := integral_comp_mul_left_Ioi'
    (fun v => phaseWeight (n*shape z) (2*n*y) v • reference n x r v) 0 ht
  rw [mul_zero] at h
  unfold model
  rw [←h,fourierWave,fourier,←MeasureTheory.integral_mul_const]
  congr 1
  apply integral_congr_ae
  filter_upwards with u
  simp only [phaseWeight,reference,osc,gau,Complex.real_smul,Complex.exp_add,←Complex.ofReal_exp,mul_assoc]
  ring_nf

lemma mainError_cont (n : ℕ) (x r y : ℝ) : Continuous (mainError n x r y) := by
  have hg {f : ℝ → ℝ → ℝ} (h : Continuous f.uncurry) :
      Continuous (fun z => ∫ v in (0:ℝ)..0.32, f z v) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' h _ _
  have h₁ := hg (f:=boundOne n r y) (by
    unfold Function.uncurry; simp only [boundOne,errVec,boundJ,elim,errP,phaseDelta,shape]; fun_prop)
  have h₂ := hg (f:=fun z => allowance x (n*shape z) (2*n*y)) (by
    unfold Function.uncurry; simp only [allowance,cost,phaseDelta,shape];fun_prop)
  have h₃ := hg (f:=fun z => correction x (n*shape z) (2*n*y) (shape z)) (by
    unfold Function.uncurry; simp only [correction,phaseWeight,shape];fun_prop)
  exact (h₁.add (continuous_const.mul h₂)).add h₃

lemma mean_projection {F : ℝ → ℂ} (hc : Continuous F) (p : ℂ →L[ℝ] ℝ)
    (hp : ∀ w, p w ≤ ‖w‖) {ℓ j : ℝ} (hℓ : 0 ≤ ℓ)
    (hj : ∀ z ∈ Icc (0:ℝ) 1, j ≤ ℓ * p (F z)) :
    j ≤ ℓ * ‖mean F‖ := by
  have hc' : Continuous (fun θ => F (sin θ)) := hc.comp continuous_sin
  have hi := hc'.intervalIntegrable (μ:=volume) 0 (π/2)
  apply le_trans _ (mul_le_mul_of_nonneg_left (hp _) hℓ)
  unfold mean
  rw [map_smul,smul_eq_mul,←ContinuousLinearMap.intervalIntegral_comp_comm p hi]
  have h : (∫ _θ in (0:ℝ)..π/2, j) ≤ ∫ θ in (0:ℝ)..π/2, ℓ*p (F (sin θ)) := by
    apply intervalIntegral.integral_mono_on (by positivity) intervalIntegrable_const
      ((continuous_const.mul (p.continuous.comp hc')).intervalIntegrable _ _)
    intro θ hθ
    exact hj _ ⟨sin_nonneg_of_nonneg_of_le_pi hθ.1 (by linarith [hθ.2,Real.pi_pos]),sin_le_one _⟩
  rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul,intervalIntegral.integral_const_mul] at h
  have hb := mul_le_mul_of_nonneg_left h (by positivity : (0:ℝ) ≤ 2/π)
  rw [←mul_assoc,show (2:ℝ)/π*(π/2) = 1 by field_simp,one_mul] at hb
  simpa only [Function.comp_apply,mul_left_comm] using hb

lemma mean_scaled {t ℓ : ℝ} (ht : 0 < t) {n : ℕ} (hn : 0 < n) (x : ℝ)
    {r : ℝ} (hr : 0 < r) (y : ℝ) :
    ℓ/t*‖mean (model n x r y)‖ = ℓ*‖mean (fourierWave (n*t^2) (2*n*y*t-2.5*t) (freq n*r*t))‖ := by
  unfold mean
  simp_rw [model_wave ht]
  rw [intervalIntegral.integral_smul,intervalIntegral.integral_mul_const,norm_smul,norm_smul,
    norm_mul,Y_init hr hn,norm_smul,Real.norm_of_nonneg ht.le]
  field_simp

theorem project_from_wave {t ℓ j : ℝ} (ht : 0 < t) {n : ℕ} (hn : 0 < n) (x : ℝ)
    {r : ℝ} (hr : 0 < r) (y : ℝ) (hℓ : 0 ≤ ℓ)
    (hj : (∀ z ∈ Icc (0:ℝ) 1, j ≤ ℓ*(fourierWave (n*t^2) (2*n*y*t-2.5*t) (freq n*r*t) z).re) ∨
          (∀ z ∈ Icc (0:ℝ) 1, j ≤ ℓ*(fourierWave (n*t^2) (2*n*y*t-2.5*t) (freq n*r*t) z).im)) :
    j ≤ ℓ/t*‖mean (model n x r y)‖ := by
  rw [mean_scaled ht hn x hr y]
  have hc := wave_cont (by positivity : 0 < (n:ℝ)*t^2) (2*n*y*t-2.5*t) (freq n*r*t)
  rcases hj with h|h
  · exact mean_projection hc Complex.reCLM (fun w => (le_abs_self _).trans (Complex.abs_re_le_norm w)) hℓ h
  · exact mean_projection hc Complex.imCLM (fun w => (le_abs_self _).trans (Complex.abs_im_le_norm w)) hℓ h

lemma model_cont {n : ℕ} (hn : 0 < n) (x r y : ℝ) : Continuous (model n x r y) := by
  have he := funext (model_wave (t:=1) zero_lt_one n x r y)
  rw [he]
  exact (continuous_const (y:=(1:ℝ))).smul ((wave_cont (by positivity : 0 < (n:ℝ)*(1:ℝ)^2) (2*n*y*1-2.5*1) (freq n*r*1)).mul (continuous_const (y:=Yn n x r 0)))
#print axioms project_from_wave
end
end BorosMoll
