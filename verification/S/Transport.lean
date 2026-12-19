import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic

open Real MeasureTheory Set intervalIntegral
namespace BorosMoll

/-- Exact positive-part identity of Section 5.1, keeping the entire
    comparison tail from the transported cutoff. -/
theorem transported_l1 {F R w h : ℝ → ℝ} {d : ℝ}
    (hF : Continuous F) (hR : Continuous R) (hw : Continuous w)
    (hh : Continuous h) (hw0 : w 0 = 0)
    (hw' : ∀ v ∈ uIcc (0:ℝ) d, HasDerivAt w (h v) v)
    (iR : IntegrableOn R (Ioi (0:ℝ))) (hd : 0 ≤ d) (hwpos : 0 ≤ w d) :
    (∫ v in (0:ℝ)..d, |F v - R (w v) * h v|) + (∫ v in Ioi (w d), R v) =
    2 * (∫ v in (0:ℝ)..d, max (F v - R (w v) * h v) 0) +
      (∫ v in (0:ℝ)..d, R v - F v) + (∫ v in Ioi d, R v) := by
  have hT : Continuous (fun v => R (w v) * h v) := (hR.comp hw).mul hh
  have hP : Continuous (fun v => max (F v - R (w v) * h v) 0) :=
    (hF.sub hT).max continuous_const
  have change := integral_comp_mul_deriv hw' hh.continuousOn hR
  rw [hw0] at change
  have a := integral_interval_add_Ioi iR (iR.mono_set (Ioi_subset_Ioi hd))
  have b := integral_interval_add_Ioi iR (iR.mono_set (Ioi_subset_Ioi hwpos))
  have point (v : ℝ) : |F v - R (w v) * h v| =
      2 * max (F v - R (w v) * h v) 0 - (F v - R (w v) * h v) := by
    rcases le_total 0 (F v - R (w v) * h v) with he | he
    · rw [max_eq_left he, abs_of_nonneg he]; ring
    · rw [max_eq_right he, abs_of_nonpos he]; ring
  have hc : Continuous (fun v => 2 * max (F v - R (w v) * h v) 0) := continuous_const.mul hP
  have hdif : Continuous (fun v => F v - R (w v) * h v) := hF.sub hT
  simp_rw [point]
  rw [intervalIntegral.integral_sub (hc.intervalIntegrable _ _)
       (hdif.intervalIntegrable _ _),
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub (hF.intervalIntegrable _ _) (hT.intervalIntegrable _ _),
      intervalIntegral.integral_sub (hR.intervalIntegrable _ _) (hF.intervalIntegrable _ _)]
  simp only [Function.comp_apply] at change
  linarith

/-- Converts a one-sided logarithm estimate into the integrand
    majorant needed in the exact positive-part identity. -/
theorem posPart_from_log {A B M q : ℝ} (a : 0 < A) (b : 0 < B)
    (h : log (A / B) ≤ q) (hu : A ≤ M) (hq : 0 ≤ q) :
    max (A - B) 0 ≤ q * M := by
  apply max_le _ (mul_nonneg hq (a.le.trans hu))
  calc
    A-B ≤ log (A/B) * A := by
      have ln := Real.log_le_sub_one_of_pos (div_pos b a)
      rw [← inv_div, Real.log_inv] at ln
      have e : (A/B)⁻¹ * A = B := by field_simp
      nlinarith [mul_le_mul_of_nonneg_right ln a.le]
    _ ≤ q * A := mul_le_mul_of_nonneg_right h a.le
    _ ≤ q * M := mul_le_mul_of_nonneg_left hu hq


/-- Error in transporting a continuous unit phase. The reference uses
    the entire positive axis, regardless of the image of the change of variable. -/
theorem transported_phase {F R w h : ℝ → ℝ} {d : ℝ}
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {U : ℝ → E} (hU : Continuous U) (hunit : ∀ u, ‖U u‖ = 1)
    (hF : Continuous F) (hR : Continuous R) (hw : Continuous w)
    (hh : Continuous h) (hw0 : w 0 = 0)
    (hw' : ∀ v ∈ uIcc (0:ℝ) d, HasDerivAt w (h v) v)
    (iR : IntegrableOn R (Ioi (0:ℝ))) (hRpos : ∀ x, 0 ≤ R x)
    (hd : 0 ≤ d) (hwpos : 0 ≤ w d) :
    ‖(∫ v in (0:ℝ)..d, F v • U (w v)) - (∫ v in Ioi (0:ℝ), R v • U v)‖ ≤
    2 * (∫ v in (0:ℝ)..d, max (F v - R (w v) * h v) 0) +
      (∫ v in (0:ℝ)..d, R v - F v) + (∫ v in Ioi d, R v) := by
  rw [← transported_l1 hF hR hw hh hw0 hw' iR hd hwpos]
  have hRU : Continuous (fun v => R v • U v) := hR.smul hU
  have hn (x : ℝ) : ‖R x • U x‖ = R x := by simp [norm_smul,hunit,abs_of_nonneg (hRpos x)]
  have hIR : IntegrableOn (fun v => R v • U v) (Ioi (0:ℝ)) :=
    Integrable.mono' iR hRU.aestronglyMeasurable (Filter.Eventually.of_forall (fun x => (hn x).le))
  have hI := integral_interval_add_Ioi hIR (hIR.mono_set (Ioi_subset_Ioi hwpos))
  have change := integral_deriv_smul_comp hw' hh.continuousOn hRU
  rw [hw0] at change
  simp only [Function.comp_apply,smul_smul,mul_comm (h _)] at change
  have h1 : Continuous (fun v => F v • U (w v)) := hF.smul (hU.comp hw)
  have h2 : Continuous (fun v => (R (w v) * h v) • U (w v)) :=
    ((hR.comp hw).mul hh).smul (hU.comp hw)
  rw [← hI,← change, ← sub_sub, ← intervalIntegral.integral_sub
     (h1.intervalIntegrable _ _) (h2.intervalIntegrable _ _)]
  apply (norm_sub_le _ _).trans
  apply add_le_add
  · simp_rw [← sub_smul]
    rw [integral_of_le hd, integral_of_le hd]
    apply (MeasureTheory.norm_integral_le_integral_norm _).trans
    simp [norm_smul,hunit]
  · apply (MeasureTheory.norm_integral_le_integral_norm _).trans
    simp [hn]


/-- Logarithmic estimate before inserting v = τu. No phase expansion
    is used. Here A and B stand for nA and 2ny. -/
lemma log_transport {v w x A B δ F h : ℝ}
    (hF : 0 < F) (hh : 0 < h) (hp : 0 ≤ A) (hb : 0 ≤ B)
    (hw : 0 ≤ w) (hle : w ≤ v)
    (hhi : v-w ≤ v^2/2) (hlo : 0.405 * x * v^2 ≤ v-w)
    (hlog : -log h ≤ v)
    (hwgt : log F ≤ -A*v^2-B*v+δ-1.5*log h) :
    log (F/(exp (-A*w^2-B*w+2.5*w) * h)) ≤
      δ + (1.25 - 0.405*x*B)*v^2 := by
  rw [log_div hF.ne' (mul_pos (exp_pos _) hh).ne', log_mul (exp_pos _).ne' hh.ne', log_exp]
  have hsq := pow_le_pow_left₀ hw hle 2
  linarith [mul_le_mul_of_nonneg_left hsq hp,mul_le_mul_of_nonneg_left hlo hb]

#print axioms transported_l1
#print axioms posPart_from_log
#print axioms transported_phase
#print axioms log_transport
end BorosMoll
