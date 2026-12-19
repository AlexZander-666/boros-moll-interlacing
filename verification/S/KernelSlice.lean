import Slice
import Mathlib.Analysis.Convolution

namespace BorosMoll
open MeasureTheory Set Real
noncomputable section

def smoothK (n i : ℕ) (p : ℝ) := jacobian p*(1/cosh p^2)^n*exp (-2*p)^i
def atom (n i j : ℕ) (z v : ℝ) := smoothK n i (pval z v) * smoothK n j (qval z v)
def blend (n i j : ℕ) (z v : ℝ) := (atom n i j z v + atom n j i z v)/2

lemma smoothK_cont (n i : ℕ) : Continuous (smoothK n i) := by
  have h : Continuous (fun t : ℝ => 1/cosh t^2) :=
    continuous_const.div (continuous_cosh.pow 2) (fun t => pow_ne_zero _ (cosh_pos t).ne')
  exact (jacobian_cont.mul (h.pow n)).mul
    (show Continuous (fun p : ℝ => exp (-2*p)^i) by fun_prop)

lemma smoothK_eq {p : ℝ} (hp : 0 < p) (n i : ℕ) : √p * kernel n i p = smoothK n i p := by
  have ht := Real.sqrt_pos.mpr hp
  unfold kernel smoothK
  field_simp

lemma atom_cont (n i j : ℕ) (v : ℝ) : Continuous (fun t => atom n i j (sin t) v) := by
  unfold atom pval qval
  have h₁ := smoothK_cont n i
  have h₂ := smoothK_cont n j
  fun_prop

lemma atom_nonneg (n i j : ℕ) {t v : ℝ} (hv : 0 ≤ v) :
    0 ≤ atom n i j (sin t) v := by
  have hp : 0 ≤ pval (sin t) v := div_nonneg (mul_nonneg
    (by linarith [neg_one_le_sin t]) hv) (by norm_num)
  have hq : 0 ≤ qval (sin t) v := div_nonneg (mul_nonneg
    (by linarith [sin_le_one t]) hv) (by norm_num)
  have h₁ := (jacobian_bounds hp).1
  have h₂ := (jacobian_bounds hq).1
  unfold atom smoothK
  positivity

lemma half_eq (n i j : ℕ) {v : ℝ} (hv : 0 < v) :
    IntervalIntegrable (fun p => kernel n i p * kernel n j (v-p)) volume (v/2) v ∧
    (∫ p in v/2..v, kernel n i p * kernel n j (v-p)) =
      ∫ t in (0:ℝ)..π/2, atom n i j (sin t) v := by
  let F (p : ℝ) := kernel n i p * kernel n j (v-p)
  have h : EqOn (fun t => |cutSpeed v t| • F (cutPoint v t)) (fun t => atom n i j (sin t) v)
      (Ioo 0 (π/2)) := by
    intro t ht
    have ha := cut_pos hv ht
    have hp : 0 < pval (sin t) v := (half_pos hv).trans ha.1
    have he : v-cutPoint v t=qval (sin t) v := by unfold cutPoint pval qval;ring
    have hq : 0 < qval (sin t) v := by rw [←he];exact sub_pos.mpr ha.2.1
    dsimp only [F,atom]
    rw [smul_eq_mul,cut_speed hv ht,he,←smoothK_eq hp,←smoothK_eq hq]
    unfold cutPoint;ring
  have hI := integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo
    (fun t _ => (cut_diff v t).hasDerivWithinAt) (cut_bij hv).injOn F
  have hJ := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
    (fun t _ => (cut_diff v t).hasDerivWithinAt) (cut_bij hv).injOn F
  rw [(cut_bij hv).image_eq] at hI hJ
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (by linarith : v/2 ≤ v),
    intervalIntegral.integral_of_le (by linarith : v/2 ≤ v),integral_Ioc_eq_integral_Ioo,
    intervalIntegral.integral_of_le (by positivity : 0 ≤ π/2),integral_Ioc_eq_integral_Ioo]
  have hc : IntegrableOn (fun t => atom n i j (sin t) v) (Ioo 0 (π/2)) :=
    (atom_cont n i j v).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  exact ⟨hI.mpr (hc.congr_fun h.symm measurableSet_Ioo),hJ.trans (setIntegral_congr_fun measurableSet_Ioo h)⟩

lemma whole_eq (n i j : ℕ) {v : ℝ} (hv : 0 < v) :
    (∫ p in (0:ℝ)..v, kernel n i p * kernel n j (v-p)) =
      2*(∫ t in (0:ℝ)..π/2, blend n i j (sin t) v) := by
  have h₁ := half_eq n i j hv
  have h₂ := half_eq n j i hv
  have h₃ := h₂.1.comp_sub_left v
  simp only [sub_sub_cancel,sub_self,show v-v/2=v/2 by ring,mul_comm (kernel n j _)] at h₃
  have he := intervalIntegral.integral_comp_sub_left (a:=v/2) (b:=v)
    (fun p => kernel n i p * kernel n j (v-p)) v
  simp only [sub_sub_cancel,sub_self,show v-v/2=v/2 by ring,mul_comm (kernel n i _)] at he
  rw [←intervalIntegral.integral_add_adjacent_intervals h₃.symm h₁.1,h₁.2]
  unfold blend
  rw [intervalIntegral.integral_div,intervalIntegral.integral_add
    ((atom_cont _ _ _ _).intervalIntegrable _ _) ((atom_cont _ _ _ _).intervalIntegrable _ _)]
  rw [←h₂.2]
  simp only [mul_comm (kernel n i _)] at *
  linarith


def spaceVol : Measure (ℝ × ℝ) :=
  ((volume : Measure ℝ).restrict (Ioi (0:ℝ))).prod (volume.restrict (Ioc (0:ℝ) (π/2)))

def sampled (f : ℝ → ℝ → ℝ) (a : ℝ × ℝ) := f (sin a.2) a.1

lemma atom_pair_cont (n i j : ℕ) : Continuous (sampled (atom n i j)) := by
  unfold sampled atom pval qval
  have h₁ := smoothK_cont n i
  have h₂ := smoothK_cont n j
  fun_prop

lemma blend_int {n i j : ℕ} (hi : i ≤ n) (hj : j ≤ n) :
    Integrable (sampled (blend n i j)) spaceVol := by
  have hc : Continuous (sampled (blend n i j)) :=
    ((atom_pair_cont n i j).add (atom_pair_cont n j i)).div_const _
  unfold spaceVol
  rw [integrable_prod_iff hc.aestronglyMeasurable]
  constructor
  · filter_upwards with v
    have h : Continuous (fun t => sampled (blend n i j) (v,t)) :=
      hc.comp (continuous_const.prodMk continuous_id)
    exact h.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  · have hi' := (beta_axis hi).1
    have hj' := (beta_axis hj).1
    have hk := integrable_posConvolution hi' hj' (ContinuousLinearMap.mul ℝ ℝ)
    apply ((hk.div_const 2).integrableOn).congr
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
    simp only [posConvolution,indicator_of_mem hv,ContinuousLinearMap.mul_apply']
    rw [whole_eq n i j hv,intervalIntegral.integral_of_le (by positivity : 0 ≤ π/2),mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro t ht
    have hb : 0 ≤ blend n i j (sin t) v := div_nonneg
      (add_nonneg (atom_nonneg _ _ _ (le_of_lt hv)) (atom_nonneg _ _ _ (le_of_lt hv))) (by norm_num)
    exact (Real.norm_of_nonneg hb).symm

def joint (f : ℝ → ℝ → ℝ) := ∫ a, sampled f a ∂spaceVol

theorem blend_value {n i j : ℕ} (hi : i ≤ n) (hj : j ≤ n) :
    2*joint (blend n i j) = betaMoment n i * betaMoment n j := by
  have ht := blend_int hi hj
  unfold joint spaceVol
  rw [integral_prod _ ht,←MeasureTheory.integral_const_mul]
  rw [←(beta_axis hi).2,←(beta_axis hj).2]
  have he := integral_posConvolution (beta_axis hi).1 (beta_axis hj).1 (ContinuousLinearMap.mul ℝ ℝ)
  simp only [ContinuousLinearMap.mul_apply'] at he
  rw [←he]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro v hv
  dsimp only
  rw [whole_eq n i j hv,intervalIntegral.integral_of_le (by positivity : 0 ≤ π/2)]
  rfl

#print axioms blend_int
#print axioms blend_value
end
end BorosMoll
