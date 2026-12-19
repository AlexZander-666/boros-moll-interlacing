import ScaledMain

namespace BorosMoll.Dual
open Real Set MeasureTheory intervalIntegral
noncomputable section

def common (n : ℕ) (y z v : ℝ) :=
  -(n*shape z)*v^2 - (2*n*y)*v + phaseDelta (n*shape z) (2*n*y) v + 3*v

lemma errors_weight {n : ℕ} {x r y z v : ℝ} (hxy : x = 1-2*y)
    (hr : 0 < r) (hy : 0 ≤ y) (hv : 0 ≤ v) {w : ℝ}
    (hw : exp (common n y z v) ≤ w) :
    errors n x r y z v ≤ w * rawPoly n x r y z v := by
  have hc : 0 ≤ cost x (n*shape z) (2*n*y) v := by
    have : 0 ≤ 1-0.405*x := by linarith
    unfold cost shape
    positivity
  have hs : 0 ≤ (2.5-1.5*x)*v+shape z*v^2 := by
    have : 0 ≤ 2.5-1.5*x := by linarith
    unfold shape;positivity
  have he : 0 ≤ errVec n r y z v := by
    unfold errVec errP boundJ elim shape freq;positivity
  have h₁ : exp (-(n*shape z)*v^2 - (2*n*y)*v + phaseDelta (n*shape z) (2*n*y) v + 1.5*v) ≤ w := by
    apply le_trans _ hw;rw [exp_le_exp,common];linarith
  have h₂ : BorosMoll.phaseWeight (n*shape z) (2*n*y) v ≤ w := by
    have h : 0 ≤ phaseDelta (n*shape z) (2*n*y) v := by unfold phaseDelta shape; positivity
    apply le_trans _ hw;rw [BorosMoll.phaseWeight,exp_le_exp,common];linarith
  unfold errors rawPoly boundOne allowance correction
  unfold common at hw
  linarith only [mul_le_mul_of_nonneg_right hw he,mul_le_mul_of_nonneg_left h₁ hc,
    mul_le_mul_of_nonneg_right h₂ hs]

lemma common_scaled {n : ℕ} {x r y t a b k : ℝ} (h : WaveParams n x r y t a b k)
    (z : ℝ) {u : ℝ} (hu : 0 ≤ u) (hv : t*u ≤ 0.32) :
    common n y z (t*u) ≤ -(0.98*(a*shape z))*u^2 - (b-3*t)*u + b*t*u^2 := by
  have h₁ : (t*u)^2/6 ≤ 0.02 := by nlinarith [mul_nonneg h.ht.le hu]
  have h₂ := mul_le_mul_of_nonneg_right h₁
    (show 0 ≤ n*shape z*(t*u)^2 by unfold shape;positivity)
  rw [h.ha,h.hb]
  unfold common phaseDelta
  linarith only [h₂]

def admissible (t b c g l : ℝ) : Prop :=
  (g+b*t ≤ 0.98*c ∧ l+3*t ≤ b) ∨ (g ≤ 0.98*c ∧ l+3*t ≤ 0.68*b)

lemma common_le {n : ℕ} {x r y t a b k : ℝ} (h : WaveParams n x r y t a b k)
    {z g l : ℝ} (he : admissible t b (a*shape z) g l)
    {u : ℝ} (hu : 0 ≤ u) (hv : t*u ≤ 0.32) :
    exp (common n y z (t*u)) ≤ weight g l u := by
  rw [weight,exp_le_exp]
  apply (common_scaled h z hu hv).trans
  rcases he with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
  · linarith only [mul_le_mul_of_nonneg_right h₁ (sq_nonneg u),mul_le_mul_of_nonneg_right h₂ hu]
  · linarith only [mul_le_mul_of_nonneg_right h₁ (sq_nonneg u),mul_le_mul_of_nonneg_right h₂ hu,
      mul_le_mul_of_nonneg_right hv (mul_nonneg h.bp hu)]

theorem one_cell {n : ℕ} {x r y t a b k : ℝ} (h : WaveParams n x r y t a b k)
    {z ℓ : ℝ} (hℓ : 0 ≤ ℓ) {C : Cell} (hen : check C = true)
    (he : admissible t b (a*shape z) (C.g/D) (C.l/D))
    (hq : ∀ u : ℝ, 0 ≤ u →
      combined t (ℓ*t) (ℓ*k*t) (ℓ*t/k) b (shape z) (a*shape z) y (z^2) u ≤ qpoly C u) :
    ℓ/t*mainError n x r y z ≤ C.a/P := by
  rw [scaled_eq h.ht]
  have hc : Continuous (fun u => ℓ*errors n x r y z (t*u)) :=
    continuous_const.mul ((errors_cont n x r y z).comp (continuous_const.mul continuous_id))
  have hd : Continuous (fun u => weight (C.g/D) (C.l/D) u * qpoly C u) := by
    unfold weight qpoly poly;fun_prop
  have ht := h.ht
  have hT : 0 ≤ 0.32/t := by positivity
  refine le_trans (intervalIntegral.integral_mono_on hT (hc.intervalIntegrable _ _)
    (hd.intervalIntegrable _ _) ?_) (cell_bound hen hT)
  intro u hu
  have hv : t*u ≤ 0.32 := by rw [mul_comm];exact (le_div_iff₀ ht).mp hu.2
  apply le_trans (mul_le_mul_of_nonneg_left
    (errors_weight h.hxy h.hr h.hy (mul_nonneg ht.le hu.1) (common_le h he hu.1 hv)) hℓ)
  rw [mul_left_comm,combine_exact h]
  exact mul_le_mul_of_nonneg_left (hq u hu.1) (exp_pos _).le
#print axioms one_cell
end
end BorosMoll.Dual
