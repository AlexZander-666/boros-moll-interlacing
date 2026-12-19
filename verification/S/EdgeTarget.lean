import EdgeMajor

namespace BorosMoll
open Real Set MeasureTheory intervalIntegral
noncomputable section

def edgeDen (n : ℕ) (r y : ℝ) : ℂ := 1 - ↑(wave n r y)*Complex.I
def edgeRef (n : ℕ) (x r y : ℝ) := Yn n x r 0 / edgeDen n r y
def factor (n : ℕ) (y : ℝ) := 2*n*y
def drift (n : ℕ) (r y : ℝ) : ℂ := -(factor n y : ℂ) * edgeDen n r y
lemma edgeDen_sq (n : ℕ) (r y : ℝ) : ‖edgeDen n r y‖^2 = 1 + (wave n r y)^2 := by
  rw [Complex.sq_norm,Complex.normSq_apply]
  simp [edgeDen,sq]

namespace Edge
variable {n : ℕ} {x r y z : ℝ} (H : Edge n x r y z)
include H

lemma fac : 0 < factor n y := mul_pos (mul_pos (by norm_num) H.np) H.yp
lemma factor_cut : 10 < factor n y * 0.04 := by unfold factor; nlinarith [H.nt,H.hy]
lemma target_eq : ‖edgeRef n x r y‖ = 1 / ‖edgeDen n r y‖ := by
  rw [edgeRef,norm_div,Y_init H.hr H.ni]
lemma target_high : ‖edgeRef n x r y‖ ≤ 1 := by
  rw [H.target_eq]
  have h : 1 ≤ ‖edgeDen n r y‖ := by nlinarith [edgeDen_sq n r y,norm_nonneg (edgeDen n r y)]
  exact (div_le_one (by linarith)).mpr h
lemma target_low : 0.49 < ‖edgeRef n x r y‖ := by
  rw [H.target_eq]
  have h : 0 < ‖edgeDen n r y‖ := by nlinarith [edgeDen_sq n r y,norm_nonneg (edgeDen n r y)]
  apply (lt_div_iff₀ h).mpr
  nlinarith [edgeDen_sq n r y,H.wave_pos,H.wave_le]
lemma target_near (hy : 0.9 ≤ y) : 0.94 < ‖edgeRef n x r y‖ := by
  rw [H.target_eq]
  have h : 0 < ‖edgeDen n r y‖ := by nlinarith [edgeDen_sq n r y,norm_nonneg (edgeDen n r y)]
  apply (lt_div_iff₀ h).mpr
  nlinarith [edgeDen_sq n r y,H.wave_pos,H.wave_near hy]

lemma drift_eq : drift n r y = -(factor n y:ℂ) + ↑(freq n*r)*Complex.I := by
  have hf := H.fac
  have hw : factor n y * wave n r y = freq n*r := by
    change factor n y * (freq n*r*(1/factor n y)) = _
    field_simp
  unfold drift edgeDen
  rw [←hw,Complex.ofReal_mul]
  ring
lemma drift_ne : drift n r y ≠ 0 := by
  intro h
  have h' := congrArg Complex.re h
  simp [H.drift_eq] at h'
  exact H.fac.ne' h'

lemma edge_model_eq (v : ℝ) :
    edgeModel n x r y v = Complex.exp (drift n r y * v) * Yn n x r 0 := by
  unfold edgeModel reference osc
  rw [Complex.real_smul,←mul_assoc,Complex.ofReal_exp,←Complex.exp_add,H.drift_eq]
  change Complex.exp (↑(-(factor n y*v)) + _) * _ = _
  push_cast
  ring_nf

lemma model_cut (d : ℝ) :
    factor n y • (∫ v in (0:ℝ)..d, edgeModel n x r y v) =
      edgeRef n x r y - Complex.exp (drift n r y*d)*edgeRef n x r y := by
  simp_rw [H.edge_model_eq]
  rw [intervalIntegral.integral_mul_const,integral_exp_mul_complex H.drift_ne,
    Complex.ofReal_zero,mul_zero,Complex.exp_zero,Complex.real_smul]
  have h : 0 < ‖edgeDen n r y‖ := by nlinarith [edgeDen_sq n r y,norm_nonneg (edgeDen n r y)]
  have hd := norm_pos_iff.mp h
  have hp : (factor n y:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr H.fac.ne'
  unfold edgeRef drift
  field_simp
  ring

lemma model_small :
    ‖factor n y • (∫ v in (0:ℝ)..0.04, edgeModel n x r y v) - edgeRef n x r y‖ < 0.00005 := by
  rw [H.model_cut,sub_right_comm,sub_self,zero_sub,norm_neg,norm_mul,Complex.norm_exp]
  apply lt_of_le_of_lt (mul_le_of_le_one_right (exp_pos _).le H.target_high)
  apply lt_of_le_of_lt _ exp_10
  rw [H.drift_eq,exp_le_exp]
  norm_num
  linarith [H.factor_cut]
#print axioms model_small
end Edge
end
end BorosMoll
