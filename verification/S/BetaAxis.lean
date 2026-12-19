import Moments
import Mathlib.Analysis.SpecialFunctions.Artanh
import Mathlib.MeasureTheory.Function.JacobianOneDim

namespace BorosMoll
open Real Set MeasureTheory
noncomputable section

def betaCoord (p : ℝ) := √(tanh p)
def betaD (p : ℝ) := 1/(2*√(tanh p)*cosh p^2)
def kernel (n i : ℕ) (p : ℝ) := jacobian p / √p * (1/cosh p^2)^n * exp (-2*p)^i

lemma tanh_open {p : ℝ} (hp : 0 < p) : 0 < tanh p ∧ tanh p < 1 := by
  rw [tanh_eq_sinh_div_cosh]
  exact ⟨div_pos (hp.trans_le (self_le_sinh_iff.mpr hp.le)) (cosh_pos _),
    (div_lt_one (cosh_pos _)).mpr (by linarith [cosh_sub_sinh p,exp_pos (-p)])⟩

lemma betaCoord_map : BijOn betaCoord (Ioi 0) (Ioo 0 1) := by
  refine ⟨?_,?_,?_⟩
  · intro p hp
    have ht := tanh_open hp
    exact ⟨sqrt_pos.mpr ht.1,by unfold betaCoord; nlinarith [sq_sqrt ht.1.le,ht.2]⟩
  · intro p hp q hq h
    apply Real.tanh_injective
    have hh := congrArg (·^2) h
    rwa [betaCoord, betaCoord,Real.sq_sqrt (tanh_open hp).1.le,Real.sq_sqrt (tanh_open hq).1.le] at hh
  · intro t ht
    have h₁ : 0 < t^2 := by have := ht.1; positivity
    have h₂ : t^2 < 1 := by nlinarith [ht.1,ht.2]
    refine ⟨artanh (t^2),artanh_pos ⟨h₁,h₂⟩,?_⟩
    rw [betaCoord,tanh_artanh ⟨by linarith,h₂⟩,sqrt_sq ht.1.le]

lemma betaCoord_diff (p : ℝ) (hp : p ∈ Ioi (0:ℝ)) :
    HasDerivWithinAt betaCoord (betaD p) (Ioi (0:ℝ)) p := by
  have hc := cosh_pos p
  have ht := (tanh_open hp).1
  have h : HasDerivAt tanh (1 / cosh p ^ 2) p := by
    rw [show tanh = sinh / cosh by ext t; simp [tanh_eq_sinh_div_cosh]]
    convert (hasDerivAt_sinh p).div (hasDerivAt_cosh p) hc.ne' using 1 <;> try rfl
    congr 1
    nlinarith [cosh_sq_sub_sinh_sq p]
  apply HasDerivAt.hasDerivWithinAt
  convert h.sqrt ht.ne' using 1 <;> try rfl
  unfold betaD
  ring

lemma beta_weight {n i : ℕ} (hi : i ≤ n) {p : ℝ} (hp : 0 < p) :
    betaTerm n i (betaCoord p) = (1/cosh p^2)^n * exp (-2*p)^i := by
  have ht := (tanh_open hp).1
  have hc := cosh_pos p
  have h₁ : (1-tanh p)*(1+tanh p) = 1/cosh p^2 := by
    rw [tanh_eq_sinh_div_cosh]
    field_simp
    nlinarith [cosh_sq_sub_sinh_sq p]
  have h₂ : 1-tanh p = exp (-2*p)*(1+tanh p) := by
    rw [tanh_eq_sinh_div_cosh]
    field_simp
    rw [cosh_sub_sinh,cosh_add_sinh,←exp_add]
    ring_nf
  unfold betaTerm betaCoord
  rw [Real.sq_sqrt ht.le,pow_add,←h₁,mul_pow]
  have hw : (1-tanh p)^i*(1+tanh p)^(n-i) = exp (-2*p)^i*(1+tanh p)^n := by
    rw [h₂,mul_pow,mul_assoc,←pow_add,Nat.add_sub_of_le hi]
  rw [mul_assoc,hw];ring

lemma kernel_point {n i : ℕ} (hi : i ≤ n) {p : ℝ} (hp : 0 < p) :
    |betaD p| • (2*betaTerm n i (betaCoord p)) = kernel n i p := by
  have ht := (tanh_open hp).1
  have hc := cosh_pos p
  rw [smul_eq_mul,betaD,abs_of_pos (by positivity),beta_weight hi hp,kernel,
    jacobian,if_neg hp.ne',Real.sqrt_div hp.le]
  have he := Real.sqrt_pos.mpr ht
  field_simp

theorem beta_axis {n i : ℕ} (hi : i ≤ n) :
    IntegrableOn (kernel n i) (Ioi 0) ∧
    (∫ p in Ioi (0:ℝ), kernel n i p) = betaMoment n i := by
  let F (t : ℝ) := 2*betaTerm n i t
  have hc : Continuous F := by unfold F betaTerm;fun_prop
  have hi' : IntegrableOn F (betaCoord '' Ioi 0) := by
    rw [betaCoord_map.image_eq]
    exact hc.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have h := (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
    betaCoord_diff betaCoord_map.injOn F).mp hi'
  have he := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    betaCoord_diff betaCoord_map.injOn F
  have eq : EqOn (fun p => |betaD p| • F (betaCoord p)) (kernel n i) (Ioi 0) :=
    fun _ hp => kernel_point hi hp
  refine ⟨h.congr_fun eq measurableSet_Ioi,?_⟩
  rw [←setIntegral_congr_fun measurableSet_Ioi eq,←he,betaCoord_map.image_eq,
    ←integral_Ioc_eq_integral_Ioo,←intervalIntegral.integral_of_le zero_le_one]
  unfold F betaMoment
  rw [intervalIntegral.integral_const_mul]

theorem coeff_kernel {n i : ℕ} (hi : i ≤ n) :
    n.choose i * (∫ p in Ioi (0:ℝ), kernel n i p) = betaScale n * coeff n i := by
  rw [(beta_axis hi).2,beta_coeff]

#print axioms coeff_kernel
end
end BorosMoll
