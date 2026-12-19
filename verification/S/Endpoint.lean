import EdgeTarget

namespace BorosMoll
open Real Set MeasureTheory intervalIntegral
noncomputable section

def edgeLimit (n : ℕ) (r : ℝ) := 7420/103823+(5833750/4879681)*loss n r

namespace Edge
variable {n : ℕ} {x r y z : ℝ} (H : Edge n x r y z)
include H

lemma near_integral (adj : Bool) :
    ‖factor n y • (∫ v in (0:ℝ)..0.04, trueIntegrand adj n x r y z v) -
      factor n y • (∫ v in (0:ℝ)..0.04, edgeModel n x r y v)‖ ≤ edgeLimit n r := by
  have ht : Continuous (trueIntegrand adj n x r y z) :=
    (adjMass_cont n y z).smul (component_cont adj n H.hu y z)
  have hm : Continuous (edgeModel n x r y) := by
    exact (show Continuous (fun v => exp (-rate n y v)) by unfold rate;fun_prop).smul (reference_cont n x r)
  have he : Continuous (fun v => nearMajor (loss n r) (rate n y v)) := by
    unfold nearMajor rate;fun_prop
  have h := integrated_dist (by norm_num : (0:ℝ) ≤ 0.04) ht hm he
    (fun _ hv => H.near_error adj hv.1 hv.2)
  rw [←smul_sub,norm_smul,Real.norm_of_nonneg H.fac.le]
  apply (mul_le_mul_of_nonneg_left h H.fac.le).trans
  change factor n y • (∫ v in (0:ℝ)..0.04, nearMajor (loss n r) (factor n y*v)) ≤ _
  rw [smul_integral_comp_mul_left,mul_zero]
  exact near_int H.loss_pos.le (by linarith [H.factor_cut])

lemma mid_integral (adj : Bool) :
    ‖factor n y • (∫ v in (0.04:ℝ)..0.32, trueIntegrand adj n x r y z v)‖ < 0.050 := by
  have ht : Continuous (trueIntegrand adj n x r y z) :=
    (adjMass_cont n y z).smul (component_cont adj n H.hu y z)
  have he : Continuous (fun v => midMajor (rate n y v)) := by unfold midMajor rate;fun_prop
  have hd : (0.04:ℝ) ≤ 0.32 := by norm_num
  have h : ‖∫ v in (0.04:ℝ)..0.32, trueIntegrand adj n x r y z v‖ ≤
      ∫ v in (0.04:ℝ)..0.32, midMajor (rate n y v) := by
    refine le_trans ?_ (intervalIntegral.integral_mono_on hd
      (ht.norm.intervalIntegrable _ _) (he.intervalIntegrable _ _)
      (fun t h => H.mid_error adj (by linarith [h.1]) h.2))
    rw [intervalIntegral.integral_of_le hd,intervalIntegral.integral_of_le hd]
    exact norm_integral_le_integral_norm _
  rw [norm_smul,Real.norm_of_nonneg H.fac.le]
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left h H.fac.le)
  change factor n y • (∫ v in (0.04:ℝ)..0.32, midMajor (factor n y*v)) < _
  rw [smul_integral_comp_mul_left]
  exact mid_int H.factor_cut.le (mul_le_mul_of_nonneg_left hd H.fac.le)

lemma tail_integral (adj : Bool) :
    ‖factor n y • fullVector adj n x r y z -
      factor n y • (∫ v in (0:ℝ)..0.32, trueIntegrand adj n x r y z v)‖ < 0.00018 := by
  have ht := tail_remainder adj H.hn H.hxy H.hu H.hr H.hnr H.yp.le H.hY H.hz H.hZ
  have h₁ : factor n y ≤ 2*n := mul_le_of_le_one_right (by positivity) H.hY.le
  rw [←smul_sub,norm_smul,Real.norm_of_nonneg H.fac.le]
  exact lt_of_le_of_lt (mul_le_mul h₁ ht (norm_nonneg _) (by positivity)) (tail_small H.nt)

lemma total_error (adj : Bool) :
    ‖factor n y • fullVector adj n x r y z - edgeRef n x r y‖ <
      edgeLimit n r + 0.05023 := by
  let V := trueIntegrand adj n x r y z
  let A := factor n y • fullVector adj n x r y z
  let B := factor n y • (∫ v in (0:ℝ)..0.32, V v)
  let C := factor n y • (∫ v in (0:ℝ)..0.04, V v)
  let D := factor n y • (∫ v in (0:ℝ)..0.04, edgeModel n x r y v)
  let E := edgeRef n x r y
  have ht : Continuous V := (adjMass_cont n y z).smul (component_cont adj n H.hu y z)
  have h₂ : ‖B-C‖ < 0.050 := by
    have he : B = C + factor n y • (∫ v in (0.04:ℝ)..0.32, V v) := by
      unfold B C
      rw [←smul_add,integral_add_adjacent_intervals
        (ht.intervalIntegrable _ _) (ht.intervalIntegrable _ _)]
    rw [he,add_sub_cancel_left]
    exact H.mid_integral adj
  have h₁ : ‖A-B‖ < 0.00018 := H.tail_integral adj
  have h₃ : ‖C-D‖ ≤ edgeLimit n r := H.near_integral adj
  have h₄ : ‖D-E‖ < 0.00005 := H.model_small
  change ‖A-E‖ < _
  linarith only [h₁,h₂,h₃,h₄,norm_sub_le_norm_sub_add_norm_sub A B E,
    norm_sub_le_norm_sub_add_norm_sub B C E,norm_sub_le_norm_sub_add_norm_sub C D E]

theorem section_six (adj : Bool) :
    ‖factor n y • fullVector adj n x r y z - edgeRef n x r y‖ + 0.14 <
      ‖edgeRef n x r y‖ := by
  have h := H.total_error adj
  unfold edgeLimit loss at h
  rcases le_total y 0.9 with hy|hy
  · linarith [H.target_low,H.inverse_far hy]
  · linarith [H.target_near hy,H.inverse_le]

#print axioms section_six
end Edge
end
end BorosMoll
