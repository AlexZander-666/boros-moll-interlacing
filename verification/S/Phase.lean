import Transport
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

namespace BorosMoll
open Real MeasureTheory Set
noncomputable section

def stretch (x v : ℝ) : ℝ := 1 / (cosh v + x*sinh v)

def travel (x v : ℝ) : ℝ := ∫ u in (0:ℝ)..v, stretch x u

lemma denominator (x v : ℝ) (hx : 0 ≤ x) (hh : x ≤ 1) :
    exp (x*v) ≤ cosh v + x*sinh v := by
  have tangent (t : ℝ) :
      (t-x*v+1)*exp (x*v) ≤ exp t := by
    have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (t-x*v)) (exp_pos (x*v)).le
    rwa [← exp_add,sub_add_cancel] at h
  rw [cosh_eq,sinh_eq]
  linarith [mul_le_mul_of_nonneg_left (tangent v) (show 0 ≤ 1+x by linarith),
            mul_le_mul_of_nonneg_left (tangent (-v)) (sub_nonneg.mpr hh)]

lemma stretch_pos {x : ℝ} (hx : 0 ≤ x) (hh : x ≤ 1) (v : ℝ) :
    0 < stretch x v :=
  one_div_pos.mpr ((exp_pos _).trans_le (denominator x v hx hh))

lemma stretch_cont {x : ℝ} (hx : 0 ≤ x) (hh : x ≤ 1) :
    Continuous (stretch x) := by
  unfold stretch
  exact continuous_const.div
    (continuous_cosh.add (continuous_const.mul continuous_sinh))
      (fun v => ((exp_pos _).trans_le (denominator x v hx hh)).ne')

lemma stretch_exp {x v : ℝ} (hx : 0 ≤ x) (hh : x ≤ 1) (hv : 0 ≤ v) :
    exp (-v) ≤ stretch x v ∧ stretch x v ≤ exp (-(x*v)) := by
  have h := denominator x v hx hh
  have h1 : cosh v + x * sinh v ≤ exp v := by
    have hs := mul_le_of_le_one_left (sinh_nonneg_iff.mpr hv) hh
    linarith [Real.cosh_add_sinh v]
  rw [stretch, exp_neg, exp_neg, ← one_div, ← one_div]
  exact ⟨one_div_le_one_div_of_le ((exp_pos _).trans_le h) h1,
    one_div_le_one_div_of_le (exp_pos _) h⟩

lemma exp_short {u : ℝ} (hu : 0 ≤ u) (hmax : u ≤ 0.32) :
    exp (-u) ≤ 1 - 0.81*u := by
  have pow : (1+u/4)^4 ≤ exp u := by
    have h := pow_le_pow_left₀ (show 0 ≤ u/4+1 by positivity)
      (Real.add_one_le_exp (u/4)) 4
    rw [← Real.exp_nat_mul] at h
    rw [show ((4:ℕ):ℝ)*(u/4)=u by push_cast;ring] at h
    rw [add_comm 1]; exact h
  have lower : 1+u+(3/8)*u^2 ≤ exp u := by
    apply le_trans _ pow
    nlinarith [pow_nonneg hu 3, pow_nonneg hu 4]
  rw [exp_neg, ← one_div]
  apply (div_le_iff₀ (exp_pos u)).mpr
  refine le_trans ?_ (mul_le_mul_of_nonneg_left lower (by linarith : 0 ≤ 1 - 0.81*u))
  have h2 := mul_le_mul_of_nonneg_right hmax hu
  have h3 := mul_le_mul_of_nonneg_right h2 hu
  nlinarith

lemma travel_deriv {x : ℝ} (hx : 0 ≤ x) (hh : x ≤ 1) (v : ℝ) :
    HasDerivAt (travel x) (stretch x v) v :=
  intervalIntegral.integral_hasDerivAt_right ((stretch_cont hx hh).intervalIntegrable _ _) (stretch_cont hx hh).aestronglyMeasurable.stronglyMeasurableAtFilter (stretch_cont hx hh).continuousAt

lemma stretch_short {x v : ℝ} (hx : 0 ≤ x) (hh : x ≤ 1) (hv : 0 ≤ v)
    (hmax : v ≤ 0.32) :
    1-v ≤ stretch x v ∧ stretch x v ≤ 1 - (0.81*x)*v := by
  have h := stretch_exp hx hh hv
  refine ⟨(one_sub_le_exp_neg v).trans h.1, h.2.trans ?_⟩
  rw [mul_assoc]
  exact exp_short (mul_nonneg hx hv) ((mul_le_of_le_one_left hv hh).trans hmax)

lemma travel_range {x v : ℝ} (hx : 0 ≤ x) (hh : x ≤ 1) (hv : 0 ≤ v)
    (hmax : v ≤ 0.32) :
    0 ≤ travel x v ∧ travel x v ≤ v ∧ v-travel x v ≤ v^2/2 ∧
      0.405*x*v^2 ≤ v-travel x v := by
  have hc := stretch_cont hx hh
  have hL : Continuous (fun t : ℝ => 1-t) := by fun_prop
  have hU : Continuous (fun t : ℝ => 1-(0.81*x)*t) := by fun_prop
  have lo : (∫ t in (0:ℝ)..v, 1-t) ≤ travel x v :=
    intervalIntegral.integral_mono_on hv (hL.intervalIntegrable _ _) (hc.intervalIntegrable _ _)
      (fun t ht => (stretch_short hx hh ht.1 (ht.2.trans hmax)).1)
  have hi : travel x v ≤ (∫ t in (0:ℝ)..v, 1-(0.81*x)*t) :=
    intervalIntegral.integral_mono_on hv (hc.intervalIntegrable _ _) (hU.intervalIntegrable _ _)
      (fun t ht => (stretch_short hx hh ht.1 (ht.2.trans hmax)).2)
  rw [intervalIntegral.integral_sub (intervalIntegrable_const) ((show Continuous (fun t : ℝ => t) from continuous_id).intervalIntegrable _ _),
      intervalIntegral.integral_const,integral_id] at lo
  have hmul : Continuous (fun t : ℝ => (0.81*x)*t) := by fun_prop
  rw [intervalIntegral.integral_sub intervalIntegrable_const (hmul.intervalIntegrable _ _),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_id] at hi
  simp at lo hi
  refine ⟨?_,?_,?_,?_⟩ <;> nlinarith [mul_nonneg hx (sq_nonneg v)]

def phaseWeight (A B v : ℝ) := exp (-A*v^2-B*v+2.5*v)
def phaseDelta (A B v : ℝ) := A*v^4/6+B*v^2
def cost (x A B v : ℝ) := A*v^4/6 + ((1-0.405*x)*B+1.25)*v^2
def allowance (x A B v : ℝ) :=
  cost x A B v * exp (-A*v^2-B*v+phaseDelta A B v+1.5*v)
def correction (x A B C v : ℝ) :=
  phaseWeight A B v * ((2.5-1.5*x)*v+C*v^2)

theorem phase_cost {v x A B F : ℝ} (hx : 0 ≤ x) (hh : x ≤ 1)
    (ha : 0 ≤ A) (hb : 0 ≤ B) (hv : 0 ≤ v) (hmax : v ≤ 0.32)
    (hf : 0 < F) (hup : log F ≤ -A*v^2-B*v+phaseDelta A B v - 1.5*log (stretch x v)) :
    max (F-phaseWeight A B (travel x v)*stretch x v) 0 ≤ allowance x A B v := by
  have hs := stretch_pos hx hh v
  have hl : -log (stretch x v) ≤ v := by
    have q := Real.log_le_log (exp_pos _) (stretch_exp hx hh hv).1
    rw [log_exp] at q
    linarith
  obtain ⟨hw,hwv,hhi,hlo⟩ := travel_range hx hh hv hmax
  have he := log_transport hf hs ha hb hw hwv hhi hlo hl hup
  unfold allowance phaseWeight
  apply posPart_from_log hf (mul_pos (exp_pos _) hs)
  · unfold cost
    unfold phaseDelta at he
    linarith
  · rw [← Real.log_le_log_iff hf (exp_pos _), log_exp]
    linarith
  · have : 0 < 1 - 0.405 * x := by linarith
    unfold cost
    positivity

theorem phase_correction {v x A B C F : ℝ} (hf : 0 < F)
    (hlo : -A*v^2-B*v+1.5*x*v-C*v^2 ≤ log F) :
    phaseWeight A B v - F ≤ correction x A B C v := by
  have hp : 0 < phaseWeight A B v := exp_pos _
  have ln := Real.log_le_sub_one_of_pos (div_pos hf hp)
  rw [log_div hf.ne' hp.ne'] at ln
  have hl : log (phaseWeight A B v) = -A*v^2-B*v+2.5*v := log_exp _
  rw [hl] at ln
  have hl' : 1-((2.5-1.5*x)*v+C*v^2) ≤ F/phaseWeight A B v := by linarith
  have h := (le_div_iff₀ hp).mp hl'
  unfold correction
  linarith

/-- Positive-part and corrected signed mass terms of estimate (2).
    The hypotheses on the actual density are exactly the logarithmic envelopes. -/
theorem phase_integral {x A B C d : ℝ}
    {F : ℝ → ℝ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {U : ℝ → E} (hU : Continuous U) (hunit : ∀ u, ‖U u‖ = 1)
    (hx : 0 ≤ x) (hh : x ≤ 1) (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hd : 0 ≤ d) (hmax : d ≤ 0.32)
    (hF : Continuous F) (hpos : ∀ v ∈ Icc (0:ℝ) d, 0 < F v)
    (hlo : ∀ v ∈ Icc (0:ℝ) d, -A*v^2-B*v+1.5*x*v-C*v^2 ≤ log (F v))
    (hup : ∀ v ∈ Icc (0:ℝ) d, log (F v) ≤ -A*v^2-B*v+phaseDelta A B v - 1.5*log (stretch x v))
    (iR : IntegrableOn (phaseWeight A B) (Ioi (0:ℝ))) :
    ‖(∫ v in (0:ℝ)..d, F v • U (travel x v)) - (∫ v in Ioi (0:ℝ), phaseWeight A B v • U v)‖ ≤
    2 * (∫ v in (0:ℝ)..d, allowance x A B v) + (∫ v in (0:ℝ)..d, correction x A B C v) +
      (∫ v in Ioi d, phaseWeight A B v) := by
  have hR : Continuous (phaseWeight A B) := by unfold phaseWeight; fun_prop
  have hW : Continuous (travel x) := continuous_iff_continuousAt.mpr
    fun v => (travel_deriv hx hh v).continuousAt
  have hc := stretch_cont hx hh
  have hP : Continuous (fun v => max (F v - phaseWeight A B (travel x v)*stretch x v) 0) :=
    (hF.sub ((hR.comp hW).mul hc)).max continuous_const
  have hQ : Continuous (fun v => phaseWeight A B v - F v) := hR.sub hF
  have hA : Continuous (allowance x A B) := by unfold allowance cost phaseDelta; fun_prop
  have hC : Continuous (correction x A B C) := by unfold correction phaseWeight; fun_prop
  apply le_trans (transported_phase hU hunit hF hR hW hc (by simp [travel])
    (fun v _ => travel_deriv hx hh v) iR (fun _ => (exp_pos _).le) hd
    (travel_range hx hh hd hmax).1)
  apply add_le_add_left -- same tail
  apply add_le_add
  · apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply intervalIntegral.integral_mono_on hd (hP.intervalIntegrable _ _) (hA.intervalIntegrable _ _)
    exact fun v hv => phase_cost hx hh ha hb hv.1 (hv.2.trans hmax) (hpos v hv) (hup v hv)
  · apply intervalIntegral.integral_mono_on hd (hQ.intervalIntegrable _ _) (hC.intervalIntegrable _ _)
    exact fun v hv => phase_correction (hpos v hv) (hlo v hv)

#print axioms travel_range
#print axioms phase_integral
end
end BorosMoll
