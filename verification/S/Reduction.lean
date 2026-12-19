import Mean

namespace BorosMoll
open Real Set MeasureTheory intervalIntegral
noncomputable section

def meanReal (f : ℝ → ℝ) := (2/π:ℝ) * ∫ θ in (0:ℝ)..π/2, f (sin θ)

lemma mean_error {f g : ℝ → ℂ} {e : ℝ → ℝ} {s : ℝ}
    (hf : StronglyMeasurable f)
    (hg : IntervalIntegrable (fun θ => g (sin θ)) volume 0 (π/2))
    (he : IntervalIntegrable (fun θ => e (sin θ)) volume 0 (π/2))
    (hs : 0 < s)
    (h : ∀ z ∈ Icc (0:ℝ) 1, s * ‖f z - g z‖ ≤ s * e z + 0.001) :
    s*‖mean f - mean g‖ ≤ s*meanReal e + 0.001 := by
  have hd : (0:ℝ) ≤ π/2 := by positivity
  let F (θ : ℝ) := f (sin θ)
  let G (θ : ℝ) := g (sin θ)
  let E (θ : ℝ) := e (sin θ)
  have hh (θ : ℝ) (hθ : θ ∈ Icc (0:ℝ) (π/2)) : s * ‖F θ-G θ‖ ≤ s*E θ+0.001 :=
    h _ ⟨sin_nonneg_of_nonneg_of_le_pi hθ.1 (by linarith [hθ.2]),sin_le_one _⟩
  have hi : IntervalIntegrable F volume 0 (π/2) := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hd]
    have hm : StronglyMeasurable F := hf.comp_measurable continuous_sin.measurable
    have h₁ : IntegrableOn E (Ioc 0 (π/2)) := (intervalIntegrable_iff_integrableOn_Ioc_of_le hd).mp he
    have h₂ : IntegrableOn G (Ioc 0 (π/2)) := (intervalIntegrable_iff_integrableOn_Ioc_of_le hd).mp hg
    have h₃ := (h₁.add (integrableOn_const (C:=0.001/s) (s:=Ioc 0 (π/2)) (by simp))).add h₂.norm
    apply Integrable.mono' h₃ hm.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ hθ
    have h₄ : ‖F θ-G θ‖ ≤ E θ + 0.001/s := by
      apply le_of_mul_le_mul_left _ hs
      rw [mul_add,mul_div_cancel₀ _ hs.ne']
      exact hh θ (Ioc_subset_Icc_self hθ)
    exact (norm_le_norm_sub_add _ (G θ)).trans (add_le_add_left h₄ _)
  have h₁ : ‖∫ θ in (0:ℝ)..π/2,F θ-G θ‖ ≤ ∫ θ in (0:ℝ)..π/2,‖F θ-G θ‖ := by
    rw [intervalIntegral.integral_of_le hd,intervalIntegral.integral_of_le hd]
    exact norm_integral_le_integral_norm _
  have h₂ : s*(∫ θ in (0:ℝ)..π/2, ‖F θ-G θ‖) ≤ s*(∫ θ in (0:ℝ)..π/2,E θ)+π/2*0.001 := by
    have h₃ := intervalIntegral.integral_mono_on hd ((hi.sub hg).norm.const_mul s)
      ((he.const_mul s).add intervalIntegrable_const) hh
    change (∫ θ in (0:ℝ)..π/2, s*‖F θ-G θ‖) ≤ (∫ θ in (0:ℝ)..π/2,s*E θ+0.001) at h₃
    rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add (he.const_mul s) intervalIntegrable_const,
      intervalIntegral.integral_const_mul,intervalIntegral.integral_const,sub_zero,smul_eq_mul] at h₃
    exact h₃
  unfold mean meanReal
  rw [←smul_sub,←intervalIntegral.integral_sub hi hg,norm_smul,Real.norm_of_nonneg (by positivity)]
  have hk := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left h₁ hs.le).trans h₂)
    (by positivity : 0 ≤ 2/π)
  rw [mul_add,mul_comm (π/2),←mul_assoc (2/π) 0.001,mul_right_comm (2/π) 0.001,
    show 2/π*(π/2)=1 by field_simp,one_mul] at hk
  unfold E F G at hk
  linarith

def BetaBridge : Prop :=
  ∀ n : ℕ, 513 ≤ n → ∀ φ : ℝ, 0 < φ → φ < π → 1.99 < n*sin φ →
    let x := cos φ
    let r := sin φ
    let y := (1-x)/2
    ∃ a b c d : ℝ, 0 < a ∧ 0 < b ∧ 0 < c ∧
      averageVec false n x r y = v2 (a*angular n φ) (b*deriv (angular n) φ) ∧
      averageVec true n x r y = v2 (a*angular n φ) (c*angular (n+1) φ - d*angular n φ)

def MainCertificate : Prop :=
  ∀ n : ℕ, 513 ≤ n → ∀ x r y : ℝ, x = 1-2*y → x^2+r^2=1 → 0 < r →
    1.99 < n*r → 0 ≤ y → y ≤ 1/4 →
    ∃ s : ℝ, 0 < s ∧ s ≤ 2*n ∧
      IntervalIntegrable (fun θ => model n x r y (sin θ)) volume 0 (π/2) ∧
      IntervalIntegrable (fun θ => mainError n x r y (sin θ)) volume 0 (π/2) ∧
      s*meanReal (mainError n x r y)+0.001 < s*‖mean (model n x r y)‖

lemma vectors_close (hC : MainCertificate) {n : ℕ} {x r y : ℝ} (hn : 513 ≤ n)
    (hxy : x = 1-2*y) (hu : x^2+r^2=1) (hr : 0 < r) (hnr : 1.99 < n*r)
    (hy : 0 ≤ y) (hy' : y < 1) :
    ∃ (t : ℝ) (Z : ℂ), 0 < t ∧ ∀ adj, ‖t • averageVec adj n x r y-Z‖ < ‖Z‖ := by
  rcases le_total y (1/4) with h|h
  · obtain ⟨s,hs,hs',hg,he,hb⟩ := hC n hn _ _ _ hxy hu hr hnr hy h
    refine ⟨1,mean (model n x r y),zero_lt_one,?_⟩
    intro adj
    rw [one_smul]
    apply lt_of_mul_lt_mul_left _ hs.le
    exact lt_of_le_of_lt (mean_error (full_measurable adj n hu y) hg he hs
      (fun _ hz => (section_five adj hn (by linarith) hxy hu hr hnr hy hz.1 hz.2 hs.le hs').le)) hb
  · have hn' : 0 < n := by omega
    have hy₀ : 0 < y := by linarith
    exact ⟨factor n y,edgeRef n x r y,by unfold factor; positivity,
      fun adj => edge_mean adj hn hxy hu hr hnr h hy'⟩

lemma vertical_norm {Z : ℂ} {t p : ℝ} (h : ‖t • v2 0 p-Z‖ < ‖Z‖) :
    Z.re^2+(t*p-Z.im)^2 < Z.re^2+Z.im^2 := by
  have he := pow_lt_pow_left₀ h (norm_nonneg _) (by norm_num : 2 ≠ 0)
  rw [Complex.sq_norm,Complex.sq_norm,Complex.normSq_apply,Complex.normSq_apply] at he
  simp [v2] at he
  nlinarith

theorem angular_reduction (hB : BetaBridge) (hC : MainCertificate) : AngularEstimate := by
  intro n hn φ hp hπ hnr hz
  have hr := sin_pos_of_pos_of_lt_pi hp hπ
  have hu := cos_sq_add_sin_sq φ
  have hy : 0 ≤ (1-cos φ)/2 := by linarith [cos_le_one φ]
  have hy' : (1-cos φ)/2 < 1 := by nlinarith
  obtain ⟨t,Z,ht,h⟩ := vectors_close hC hn (by ring : cos φ = 1-2*((1-cos φ)/2)) hu hr hnr hy hy'
  obtain ⟨a,b,c,d,_,hb,hc,h₁,h₂⟩ := hB n hn φ hp hπ hnr
  have hf := h false
  have hg := h true
  rw [h₁,hz,mul_zero] at hf
  rw [h₂,hz,mul_zero,mul_zero,sub_zero] at hg
  refine ⟨Z.re,Z.im,t*b,t*c,mul_pos ht hb,mul_pos ht hc,?_,?_⟩
  · rw [mul_assoc t b]
    exact vertical_norm hf
  · rw [mul_assoc t c]
    exact vertical_norm hg

theorem reduction (small : ∀ n, 1 ≤ n → n ≤ 512 → Pair n)
    (hB : BetaBridge) (hC : MainCertificate) : Problem :=
  from_angles small (angular_reduction hB hC)

#print axioms reduction
end
end BorosMoll
