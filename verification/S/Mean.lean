import Endpoint
import Angular

namespace BorosMoll
open Real Set MeasureTheory intervalIntegral
noncomputable section

def mean (f : ℝ → ℂ) := (2/π:ℝ) • ∫ θ in (0:ℝ)..π/2, f (sin θ)

lemma full_measurable (adj : Bool) (n : ℕ) {x r : ℝ} (hu : x^2+r^2 = 1)
    (y : ℝ) : StronglyMeasurable (fullVector adj n x r y) := by
  have hc (z : ℝ) : Continuous (trueIntegrand adj n x r y z) :=
    (adjMass_cont n y z).smul (component_cont adj n hu y z)
  have hd (v : ℝ) : Continuous (fun z => trueIntegrand adj n x r y z v) := by
    have hp : Continuous (fun z => pval z v) := by unfold pval;fun_prop
    have hq : Continuous (fun z => qval z v) := by unfold qval;fun_prop
    have hw : Continuous (fun z => W y z v) := by
      have h : Continuous (fun z => susc z v) :=
        continuous_const.div (((continuous_cosh.comp hp).pow 2).mul ((continuous_cosh.comp hq).pow 2))
          (fun t => mul_ne_zero (pow_ne_zero _ (cosh_pos _).ne') (pow_ne_zero _ (cosh_pos _).ne'))
      exact h.mul continuous_const
    have he : Continuous (fun z => excess z v) := by unfold excess;fun_prop
    have hm : Continuous (fun z => adjMass n y z v) :=
      ((jacobian_cont.comp hp).mul (jacobian_cont.comp hq)).mul (hw.pow n)
    have hl : Continuous (fun z => fieldVec adj n x r y z v) := by
      apply continuous_v2
      all_goals cases adj <;> simp only [fieldVec,rawNext,rawSlope,rawJ,S,S₁,v2,ite_false,
        ite_true,Bool.false_eq_true] <;> fun_prop
    exact hm.smul (hl.div_const _)
  have h := measurable_uncurry_of_continuous_of_measurable
    (u:=trueIntegrand adj n x r y) hd (fun z => (hc z).measurable)
  exact h.stronglyMeasurable.integral_prod_right' (ν:=volume.restrict (Ioi (0:ℝ)))

lemma mean_dist {f : ℝ → ℂ} {s p : ℝ} {Y : ℂ} (hf : StronglyMeasurable f)
    (h : ∀ z ∈ Icc (0:ℝ) 1, ‖s • f z - Y‖ ≤ p) : ‖s • mean f - Y‖ ≤ p := by
  have hp : 0 ≤ p := (norm_nonneg _).trans (h 0 (left_mem_Icc.mpr zero_le_one))
  have hd : (0:ℝ) ≤ π/2 := by positivity
  let F (θ : ℝ) := s • f (sin θ)
  have he (θ : ℝ) (hθ : θ ∈ Icc (0:ℝ) (π/2)) : ‖F θ - Y‖ ≤ p :=
    h _ ⟨sin_nonneg_of_nonneg_of_le_pi hθ.1 (by linarith [hθ.2]),sin_le_one _⟩
  have ha : IntegrableOn F (Ioc 0 (π/2)) := by
    have hm : StronglyMeasurable F := (hf.comp_measurable continuous_sin.measurable).const_smul s
    apply Integrable.mono' (integrableOn_const (C:=p+‖Y‖) (s:=Ioc 0 (π/2)) (by simp))
      hm.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ hθ
    exact (norm_le_norm_sub_add _ Y).trans (add_le_add_left (he θ (Ioc_subset_Icc_self hθ)) _)
  have hi : IntervalIntegrable F volume 0 (π/2) := (intervalIntegrable_iff_integrableOn_Ioc_of_le hd).mpr ha
  have hh : ‖∫ θ in (0:ℝ)..π/2, F θ - Y‖ ≤ ∫ _θ in (0:ℝ)..π/2, p := by
    refine le_trans ?_ (intervalIntegral.integral_mono_on hd
      (hi.sub intervalIntegrable_const).norm intervalIntegrable_const he)
    rw [intervalIntegral.integral_of_le hd,intervalIntegral.integral_of_le hd]
    exact norm_integral_le_integral_norm _
  have hm : s • mean f - Y = (2/π:ℝ) • (∫ θ in (0:ℝ)..π/2,F θ - Y) := by
    rw [intervalIntegral.integral_sub hi intervalIntegrable_const,
      intervalIntegral.integral_const,sub_zero,smul_sub,smul_smul,
      show 2/π * (π/2) = 1 by field_simp,one_smul]
    unfold mean F
    rw [intervalIntegral.integral_smul,smul_comm]
  rw [hm,norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ 2/π)]
  apply (mul_le_mul_of_nonneg_left hh (by positivity)).trans
  rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul,←mul_assoc,
    show 2/π * (π/2) = 1 by field_simp,one_mul]

def averageVec (adj : Bool) (n : ℕ) (x r y : ℝ) := mean (fullVector adj n x r y)

theorem edge_mean {n : ℕ} {x r y : ℝ} (adj : Bool) (hn : 513 ≤ n)
    (hxy : x = 1-2*y) (hu : x^2+r^2=1) (hr : 0 < r) (hnr : 1.99 < n*r)
    (hy : 1/4 ≤ y) (hy' : y < 1) :
    ‖factor n y • averageVec adj n x r y - edgeRef n x r y‖ < ‖edgeRef n x r y‖ := by
  have h := mean_dist (s:=factor n y) (Y:=edgeRef n x r y) (p:=‖edgeRef n x r y‖-0.14)
    (full_measurable adj n hu y) (fun z hz => by
      have he : Edge n x r y z := ⟨hn,hxy,hu,hr,hnr,hy,hy',hz.1,hz.2⟩
      linarith [he.section_six adj])
  exact lt_of_le_of_lt h (by linarith)

#print axioms edge_mean
end
end BorosMoll
