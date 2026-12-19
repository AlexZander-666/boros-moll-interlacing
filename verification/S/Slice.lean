import BetaAxis
namespace BorosMoll
open Real MeasureTheory Set
noncomputable section

def cutPoint (v t : ℝ) := pval (sin t) v
def cutSpeed (v t : ℝ) := cos t*v/2

lemma cut_pos {v t : ℝ} (hv : 0 < v) (ht : t ∈ Ioo (0:ℝ) (π/2)) :
    v/2 < cutPoint v t ∧ cutPoint v t < v ∧ 0 < cutSpeed v t := by
  have h₁ := sin_pos_of_pos_of_lt_pi ht.1 (by linarith [pi_pos,ht.2])
  have h₂ : sin t < 1 := by
    have hh := strictMonoOn_sin (show t ∈ Icc (-(π/2)) (π/2) from
      ⟨by linarith [pi_pos,ht.1],ht.2.le⟩) (right_mem_Icc.mpr (by linarith [pi_pos])) ht.2
    simpa using hh
  have hc := cos_pos_of_mem_Ioo (show t ∈ Ioo (-(π/2)) (π/2) from ⟨by linarith [pi_pos,ht.1],ht.2⟩)
  unfold cutPoint pval cutSpeed
  exact ⟨by nlinarith,by nlinarith,by positivity⟩

lemma cut_bij {v : ℝ} (hv : 0 < v) :
    BijOn (cutPoint v) (Ioo 0 (π/2)) (Ioo (v/2) v) := by
  refine ⟨fun t ht => ⟨(cut_pos hv ht).1,(cut_pos hv ht).2.1⟩,?_,?_⟩
  · intro a ha b hb h
    apply injOn_sin ⟨by linarith [pi_pos,ha.1],ha.2.le⟩ ⟨by linarith [pi_pos,hb.1],hb.2.le⟩
    unfold cutPoint pval at h
    exact add_left_cancel (mul_right_cancel₀ hv.ne' ((div_left_inj' (by norm_num : (2:ℝ) ≠ 0)).mp h))
  · intro p hp
    have h₁ : 0 < 2*p/v-1 := sub_pos.mpr ((lt_div_iff₀ hv).mpr (by linarith [hp.1]))
    have h₂ : 2*p/v-1 < 1 := sub_lt_iff_lt_add.mpr ((div_lt_iff₀ hv).mpr (by linarith [hp.2]))
    refine ⟨arcsin (2*p/v-1),⟨arcsin_pos.mpr h₁,arcsin_lt_pi_div_two.mpr h₂⟩,?_⟩
    unfold cutPoint pval
    rw [sin_arcsin (by linarith) h₂.le]
    field_simp
    ring

lemma cut_diff (v t : ℝ) :
    HasDerivAt (cutPoint v) (cutSpeed v t) t := by
  convert (((hasDerivAt_sin t).const_add 1).mul_const v).div_const 2 using 1 <;> try rfl

lemma cut_speed {v t : ℝ} (hv : 0 < v) (ht : t ∈ Ioo (0:ℝ) (π/2)) :
    |cutSpeed v t| = √(pval (sin t) v) * √(qval (sin t) v) := by
  have h := cut_pos hv ht
  have hp : 0 < pval (sin t) v := (half_pos hv).trans h.1
  rw [←sqrt_mul hp.le,abs_of_pos h.2.2]
  symm
  apply (Real.sqrt_eq_iff_mul_self_eq_of_pos h.2.2).mpr
  unfold pval qval cutSpeed
  linear_combination (v^2/4)*(sin_sq_add_cos_sq t)

lemma slice_reflect {v : ℝ} (hv : 0 < v) (F : ℝ → ℝ → ℝ)
    (hs : ∀ p q, 0 < p → 0 < q → F p q = F q p)
    (hi : IntervalIntegrable (fun p => F p (v-p)) volume 0 v) :
    (∫ p in (0:ℝ)..v, F p (v-p)) =
      2 * (∫ p in v/2..v, F p (v-p)) := by
  have he := intervalIntegral.integral_comp_sub_left (a:=v/2) (b:=v) (fun p => F p (v-p)) v
  simp only [sub_sub_cancel,sub_self,show v-v/2=v/2 by ring] at he
  have hh : (∫ p in v/2..v,F (v-p) p) = ∫ p in v/2..v,F p (v-p) := by
    rw [intervalIntegral.integral_of_le (by linarith : v/2 ≤ v),intervalIntegral.integral_of_le (by linarith : v/2 ≤ v),
      integral_Ioc_eq_integral_Ioo,integral_Ioc_eq_integral_Ioo]
    exact setIntegral_congr_fun measurableSet_Ioo (fun p hp => hs _ _ (sub_pos.mpr hp.2)
      ((half_pos hv).trans hp.1))
  have hmem : v/2 ∈ uIcc (0:ℝ) v := by
    rw [uIcc_of_le hv.le]; constructor <;> linarith
  have h := intervalIntegral.integral_add_adjacent_intervals
    (hi.mono_set (uIcc_subset_uIcc_left hmem)) (hi.mono_set (uIcc_subset_uIcc_right hmem))
  linarith

lemma slice_formula {v : ℝ} (hv : 0 < v) (F : ℝ → ℝ → ℝ)
    (hs : ∀ p q, 0 < p → 0 < q → F p q = F q p)
    (hi : IntervalIntegrable (fun p => F p (v-p)) volume 0 v) :
    (∫ p in (0:ℝ)..v, F p (v-p)) =
      2 * (∫ t in (0:ℝ)..π/2, √(pval (sin t) v)*√(qval (sin t) v)*
        F (pval (sin t) v) (qval (sin t) v)) := by
  rw [slice_reflect hv F hs hi]
  congr 1
  have h := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
    (fun t _ => (cut_diff v t).hasDerivWithinAt) (cut_bij hv).injOn (fun p => F p (v-p))
  rw [(cut_bij hv).image_eq] at h
  rw [intervalIntegral.integral_of_le (by linarith : v/2 ≤ v),integral_Ioc_eq_integral_Ioo,h,
    intervalIntegral.integral_of_le (by positivity : 0 ≤ π/2),integral_Ioc_eq_integral_Ioo]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro t ht
  dsimp only
  rw [smul_eq_mul,cut_speed hv ht,show v-cutPoint v t=qval (sin t) v by unfold cutPoint pval qval;ring]
  rfl

#print axioms slice_formula
end
end BorosMoll
