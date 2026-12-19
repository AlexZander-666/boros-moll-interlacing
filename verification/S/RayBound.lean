import Mathlib.Analysis.Real.Pi.Bounds
import FourierODE
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

namespace BorosMoll
open Real Set MeasureTheory intervalIntegral
noncomputable section

def basal (a w : ℝ) := exp (-w)*(1-a^2*w^2/2)
def gaussianLoss (w : ℝ) := exp (-w/2)*w^2
def radInt (c b k : ℝ) := ∫ w in (0:ℝ)..2*damping c k, rayReal c b k w

lemma basal_int {L : ℝ} (a : ℝ) (hl : 0 ≤ L) :
    1-exp (-L)-a^2 ≤ ∫ w in (0:ℝ)..L, basal a w := by
  have hc : Continuous (basal a) := by unfold basal;fun_prop
  have h (w : ℝ) : HasDerivAt (fun t => -cubicTail 1 (1-a^2) (-a^2) (-a^2/2) 0 t)
      (basal a w) w := by
    unfold basal
    convert cubic_deriv _ _ _ _ _ _ using 1
    ring_nf
  rw [integral_eq_sub_of_hasDerivAt (fun w _ => h w) (hc.intervalIntegrable _ _)]
  simp [cubicTail]
  nlinarith only [show 0 ≤ exp (-L)*a^2*(1+L+L^2/2) by positivity]

lemma gauss_loss_int {L : ℝ} (hl : 0 ≤ L) :
    (∫ w in (0:ℝ)..L, gaussianLoss w) ≤ 16 := by
  have hc : Continuous gaussianLoss := by unfold gaussianLoss;fun_prop
  have h (w : ℝ) : HasDerivAt (fun t => -cubicTail 0.5 16 8 2 0 t)
      (gaussianLoss w) w := by
    unfold gaussianLoss
    convert cubic_deriv _ _ _ _ _ _ using 1
    ring_nf
  have he : 0 ≤ cubicTail 0.5 16 8 2 0 L := by unfold cubicTail;positivity
  rw [integral_eq_sub_of_hasDerivAt (fun w _ => h w) (hc.intervalIntegrable _ _)]
  have hz : cubicTail 0.5 16 8 2 0 0 = 16 := by simp [cubicTail]
  linarith

lemma rad_upper {c k w : ℝ} (hc : 0 < c) (hk : 0 < k) (hw : 0 ≤ w)
    (hm : w ≤ 2*damping c k) : exp (-w+c/k^2*w^2) ≤ exp (-w/2) := by
  unfold damping at hm
  field_simp at hm
  rw [exp_le_exp]
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right hm hw]

lemma rad_pos {c b k w : ℝ} (hc : 0 < c) (h : |b/k*w| ≤ π/2) :
    basal (b/k) w ≤ rayReal c b k w := by
  have h₁ := cos_nonneg_of_mem_Icc (abs_le.mp h)
  unfold basal rayReal
  have h₂ := Real.one_sub_sq_div_two_le_cos (x:=b/k*w)
  rw [mul_pow] at h₂
  have h₃ : exp (-w) ≤ exp (-w+c/k^2*w^2) := exp_le_exp.mpr (le_add_of_nonneg_right (by positivity))
  exact (mul_le_mul_of_nonneg_left h₂ (exp_pos _).le).trans (mul_le_mul_of_nonneg_right h₃ h₁)

lemma rad_any {c k w : ℝ} (hc : 0 < c) (_hk : 0 < k) (_hw : 0 ≤ w)
    (_hm : w ≤ 2*damping c k) (b : ℝ) :
    basal (b/k) w - (exp (-w+c/k^2*w^2)-exp (-w)) ≤ rayReal c b k w := by
  have h := Real.one_sub_sq_div_two_le_cos (x:=b/k*w)
  rw [mul_pow] at h
  have h₁ : exp (-w) ≤ exp (-w+c/k^2*w^2) := exp_le_exp.mpr (le_add_of_nonneg_right (by positivity))
  have h₂ := neg_one_le_cos (b/k*w)
  unfold basal rayReal
  nlinarith only [mul_le_mul_of_nonneg_left h (exp_pos (-w)).le,
    mul_le_mul_of_nonneg_left h₂ (sub_nonneg.mpr h₁)]

lemma rad_quadratic {c k w : ℝ} (hc : 0 < c) (hk : 0 < k) (hw : 0 ≤ w)
    (hm : w ≤ 2*damping c k) (b : ℝ) :
    basal (b/k) w - c/k^2*gaussianLoss w ≤ rayReal c b k w := by
  apply le_trans _ (rad_any hc hk hw hm b)
  apply sub_le_sub_left
  have h := mul_le_mul_of_nonneg_right (Real.one_sub_le_exp_neg (c/k^2*w^2))
    (exp_pos (-w+c/k^2*w^2)).le
  rw [←exp_add,show -(c/k^2*w^2)+(-w+c/k^2*w^2) = -w by ring] at h
  unfold gaussianLoss
  nlinarith only [h,mul_le_mul_of_nonneg_left (rad_upper hc hk hw hm)
    (show 0 ≤ c/k^2*w^2 by positivity)]

lemma rad_medium {c b k : ℝ} (hc : 0 < c) (hb : |b/k| * (2*damping c k) ≤ π/2) :
    1 - exp (-(2*damping c k)) - (b/k)^2 ≤ radInt c b k := by
  have hl : 0 ≤ 2*damping c k := by unfold damping;positivity
  have h₁ : Continuous (basal (b/k)) := by unfold basal;fun_prop
  have h₂ : Continuous (rayReal c b k) := by unfold rayReal;fun_prop
  apply (basal_int (b/k) hl).trans
  apply intervalIntegral.integral_mono_on hl (h₁.intervalIntegrable _ _) (h₂.intervalIntegrable _ _)
  intro w hw
  apply rad_pos hc
  rw [abs_mul,abs_of_nonneg hw.1]
  exact (mul_le_mul_of_nonneg_left hw.2 (abs_nonneg _)).trans hb

lemma rad_small {c k : ℝ} (hc : 0 < c) (hk : 0 < k) (b : ℝ) :
    1 - exp (-(2*damping c k)) - (b/k)^2 - c/k^2*16 ≤ radInt c b k := by
  have hl : 0 ≤ 2*damping c k := by unfold damping;positivity
  have h₁ : Continuous (basal (b/k)) := by unfold basal;fun_prop
  have h₂ : Continuous (rayReal c b k) := by unfold rayReal;fun_prop
  have h₃ : Continuous gaussianLoss := by unfold gaussianLoss;fun_prop
  refine le_trans ?_ (intervalIntegral.integral_mono_on hl
    (((h₁.intervalIntegrable _ _).sub ((h₃.intervalIntegrable _ _).const_mul (c/k^2))))
    (h₂.intervalIntegrable _ _) (fun _ hw => rad_quadratic hc hk hw.1 hw.2 b))
  rw [intervalIntegral.integral_sub (h₁.intervalIntegrable _ _)
    ((h₃.intervalIntegrable _ _).const_mul _),intervalIntegral.integral_const_mul]
  exact sub_le_sub (basal_int _ hl) (mul_le_mul_of_nonneg_left (gauss_loss_int hl) (by positivity))

lemma rad_high {c k b : ℝ} (hc : 0 < c) (hk : 4 ≤ k) (hb : |b| ≤ 1)
    (hl : 6 ≤ 2*damping c k) :
    1 - exp (-(2*damping c k)) - (b/k)^2 - 2*exp (-3) ≤ radInt c b k := by
  let L := 2*damping c k
  have h₀ : 6 ≤ L := hl
  have hk' : 0 < k := by linarith
  have h₁ : Continuous (basal (b/k)) := by unfold basal;fun_prop
  have h₂ : Continuous (rayReal c b k) := by unfold rayReal;fun_prop
  have h₃ : Continuous (fun w : ℝ => exp (-w/2)) := by fun_prop
  have ha : (∫ w in (0:ℝ)..6,basal (b/k) w) ≤ ∫ w in (0:ℝ)..6,rayReal c b k w := by
    apply intervalIntegral.integral_mono_on (by norm_num) (h₁.intervalIntegrable _ _) (h₂.intervalIntegrable _ _)
    intro w hw
    apply rad_pos hc
    rw [abs_mul,abs_div,abs_of_pos hk',abs_of_nonneg hw.1]
    have h : |b|/k ≤ 1/4 := (div_le_iff₀ hk').mpr (by linarith)
    nlinarith [hw.1,hw.2,Real.pi_gt_three]
  have hd : (∫ w in (6:ℝ)..L,basal (b/k) w - exp (-w/2)) ≤
      ∫ w in (6:ℝ)..L,rayReal c b k w := by
    apply intervalIntegral.integral_mono_on h₀ ((h₁.sub h₃).intervalIntegrable _ _) (h₂.intervalIntegrable _ _)
    intro w hw
    have hp : 0 ≤ w := by linarith [hw.1]
    exact (sub_le_sub_left ((sub_le_self _ (exp_pos _).le).trans (rad_upper hc hk' hp hw.2)) _).trans
      (rad_any hc hk' hp hw.2 b)
  rw [intervalIntegral.integral_sub (h₁.intervalIntegrable _ _) (h₃.intervalIntegrable _ _)] at hd
  have ht : (∫ w in (6:ℝ)..L, exp (-w/2)) ≤ 2*exp (-3) := by
    have hh (w : ℝ) : HasDerivAt (fun t => -2*exp (-t/2)) (exp (-w/2)) w := by
      convert (((hasDerivAt_id' w).neg.div_const 2).exp.const_mul (-2)) using 1 <;> try rfl
      simp;ring
    rw [integral_eq_sub_of_hasDerivAt (fun w _ => hh w) (h₃.intervalIntegrable _ _),
      show -(6:ℝ)/2 = -3 by norm_num]
    linarith [exp_pos (-L/2)]
  have h := basal_int (b/k) (show 0 ≤ L by linarith)
  rw [←integral_add_adjacent_intervals (h₁.intervalIntegrable 0 6) (h₁.intervalIntegrable 6 L)] at h
  unfold radInt
  rw [←integral_add_adjacent_intervals (h₂.intervalIntegrable 0 6) (h₂.intervalIntegrable 6 L)]
  change 1-exp (-L)-(b/k)^2 - _ ≤ _
  linarith only [h,ha,hd,ht]

#print axioms rad_medium
#print axioms rad_high
#print axioms rad_small
end
end BorosMoll
