import Decay

namespace BorosMoll
open Real Set MeasureTheory
noncomputable section

lemma freq_upper {n : ℕ} (hn : 513 ≤ n) :
    freq n ≤ (n:ℝ)+1.5 ∧ (n+3:ℝ)/freq n ≤ 1.007 := by
  have hn' : 513 ≤ (n:ℝ) := by exact_mod_cast hn
  have hf := freq_pos (n:=n) (by omega)
  rw [div_le_iff₀ hf]
  constructor <;> nlinarith [freq_sq n]

lemma J_global {n : ℕ} {X R E v : ℝ} (hn : 513 ≤ n)
    (hu : X^2+R^2=1) (hR : 0 ≤ R) (hv : 0 ≤ v)
    (he : 0 ≤ E) (hh : E ≤ exp (2*v)) :
    ‖rawJ n X R E‖ ≤ n * exp (2*v) * ‖rawY n X R‖ := by
  have hn' : 513 ≤ (n:ℝ) := by exact_mod_cast hn
  have hf := freq_pos (n:=n) (by omega)
  have hR' : R ≤ 1 := by nlinarith [sq_nonneg X]
  have h : 1+freq n*R/2 ≤ (n:ℝ)-1 := by nlinarith [(freq_upper hn).1]
  have ha := mul_le_mul hh h (by positivity) (exp_pos _).le
  have hb : 1 ≤ exp (2*v) := one_le_exp_iff.mpr (by positivity)
  apply (norm_le_norm_sub_add _ (rawY n X R)).trans
  apply (add_le_add_left (J_bound (by omega) hu hR he) _).trans
  rw [←add_one_mul]
  exact mul_le_mul_of_nonneg_right (by nlinarith) (norm_nonneg _)

lemma global_slope {n : ℕ} {x R v : ℝ} (hn : 513 ≤ n) (hx : |x| ≤ 1)
    (hR : 0 ≤ R) (hR' : R ≤ 1) (hv : 0 ≤ v) :
    (stretch x v-1)^2 + ((n:ℝ)/freq n * R * sinh v)^2 ≤ (1.5*n*exp v)^2 := by
  have hs := stretch_abs hx hv
  have hv' : 1 ≤ exp v := one_le_exp_iff.mpr hv
  have h : |stretch x v-1| ≤ exp v := by
    rw [abs_le]
    constructor <;> linarith [exp_pos (-v)]
  have h₁ : 0 ≤ (n:ℝ)/freq n := by
    have hf := freq_pos (n:=n) (by omega)
    positivity
  have h₂ := (le_abs_self _).trans (freq_bounds (n:=n) (by omega)).1
  have h₃ : (n:ℝ)/freq n * R * sinh v ≤ exp v := by
    apply (mul_le_of_le_one_left (sinh_nonneg_iff.mpr hv) (mul_le_one₀ h₂ hR hR')).trans
    linarith [cosh_add_sinh v,cosh_pos v]
  have ha := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs] at ha
  have hb := pow_le_pow_left₀
    (mul_nonneg (mul_nonneg h₁ hR) (sinh_nonneg_iff.mpr hv)) h₃ 2
  have hn' : 513 ≤ (n:ℝ) := by exact_mod_cast hn
  refine le_trans (add_le_add ha hb) ?_
  have h₄ : 2*exp v ≤ 1.5*n*exp v :=
    mul_le_mul_of_nonneg_right (by linarith) (exp_pos _).le
  nlinarith [pow_le_pow_left₀ (by positivity) h₄ 2]

lemma global_next {n : ℕ} {x X r R W v : ℝ} (hn : 513 ≤ n)
    (hx : |x| ≤ 1) (hX : |X| ≤ 1) (hr : 0 < r) (hnr : 1.99 < n*r)
    (hw : |W| ≤ 1) (hh : |W*(R/r)| ≤ 1) (hv : 0 ≤ v) :
    |W*(R/r)-1| + |((n+3:ℝ)/freq n)*((W*X-x)/r)| ≤ 1.5*n*exp v := by
  have ha := abs_sub (W*(R/r)) 1
  rw [abs_one] at ha
  have h₁ : |W*X-x| ≤ 2 := by
    apply (abs_sub _ _).trans
    rw [abs_mul]
    linarith [mul_le_one₀ hw (abs_nonneg _) hX]
  have hf := freq_pos (n:=n) (by omega)
  have hn' : 513 ≤ (n:ℝ) := by exact_mod_cast hn
  have hb : |(W*X-x)/r| ≤ 1.01*n := by
    rw [abs_div, abs_of_pos hr,div_le_iff₀ hr]
    linarith
  rw [abs_mul,abs_of_pos (by positivity : 0 < (n+3:ℝ)/freq n)]
  have hd := mul_le_mul (freq_upper hn).2 hb (abs_nonneg _) (by norm_num)
  nlinarith [one_le_exp_iff.mpr hv]

lemma field_global {n : ℕ} {x r y z v : ℝ} (adj : Bool) (hn : 513 ≤ n)
    (hxy : x = 1-2*y) (hu : x^2+r^2=1) (hr : 0 < r) (hnr : 1.99 < n*r)
    (hy : 0 ≤ y) (hy' : y < 1) (hz : 0 ≤ z) (hz' : z ≤ 1) (hv : 0 ≤ v) :
    ‖fieldVec adj n x r y z v‖ ≤ 2*(n:ℝ)^2 * exp (3*v) *
      ‖rawY n (axis x v) (radius x r v)‖ := by
  have hn' : 513 ≤ (n:ℝ) := by exact_mod_cast hn
  have hn₀ : 0 < n := by omega
  have hu' := axis_unit (v:=v) hu
  have hx : |x| ≤ 1 := by rw [abs_le];constructor <;> nlinarith [sq_nonneg r]
  have hX : |axis x v| ≤ 1 := by
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg (radius x r v)]
  have hR : 0 < radius x r v := div_pos hr (den_pos hx)
  have hR' : radius x r v ≤ 1 := by nlinarith [sq_nonneg (axis x v)]
  obtain ⟨he,he'⟩ := excess_exp hz hz' hv
  let Y := rawY n (axis x v) (radius x r v)
  let J := rawJ n (axis x v) (radius x r v) (excess z v)
  have h₁ : ‖J‖ ≤ n * exp (2*v) * ‖Y‖ := J_global hn hu' hR.le hv he he'
  have h₂ : ‖fieldVec adj n x r y z v - J‖ ≤ 1.5*n*exp v*‖J‖+exp (2*v)*‖Y‖ := by
    cases adj
    · exact (slope_bound (by positivity) (global_slope hn hx hR.le hR' hv)).trans
        (le_add_of_nonneg_right (by positivity))
    · have hh := (weight_moves hx hxy hr hy hz hz' hv).1
      have hw := W_bounds hy hy' hz hz' hv
      exact (next_bound hn₀ hr hu' he hh (global_next hn hx hX hr hnr
        (by rw [abs_of_pos hw.1]; exact hw.2) hh hv)).trans
        (add_le_add le_rfl (mul_le_mul_of_nonneg_right he' (norm_nonneg _)))
  apply (norm_le_norm_sub_add _ J).trans
  apply (add_le_add h₂ h₁).trans
  apply (add_le_add (add_le_add (mul_le_mul_of_nonneg_left h₁ (by positivity)) le_rfl) le_rfl).trans
  have hk : 1.5*n*exp v*(n*exp (2*v)) + exp (2*v) + n*exp (2*v) ≤
      2*(n:ℝ)^2 * exp (3*v) := by
    rw [show 3*v = v+2*v by ring, exp_add]
    have hu₀ : 1 + (n:ℝ) ≤ 0.5*n^2 := by nlinarith
    have ht := hu₀.trans (le_mul_of_one_le_right (by positivity) (one_le_exp_iff.mpr hv))
    nlinarith only [mul_le_mul_of_nonneg_right ht (exp_pos (2*v)).le]
  convert mul_le_mul_of_nonneg_right hk (norm_nonneg Y) using 1
  ring

lemma component_global {n : ℕ} {x r y z v : ℝ} (adj : Bool) (hn : 513 ≤ n)
    (hxy : x = 1-2*y) (hu : x^2+r^2=1) (hr : 0 < r) (hnr : 1.99 < n*r)
    (hy : 0 ≤ y) (hy' : y < 1) (hz : 0 ≤ z) (hz' : z ≤ 1) (hv : 0 ≤ v) :
    ‖component adj n x r y z v‖ ≤ 2*(n:ℝ)^2*exp (6*v) := by
  have h := field_global adj hn hxy hu hr hnr hy hy' hz hz' hv
  rw [rawY_eq] at h
  have hY := (normalized_flow hr (n:=n) (by omega) hu hv).1
  rw [component,norm_div,show 6*v=3*v+3*v by ring,exp_add,←mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hY (by positivity))
  unfold Yn
  rw [norm_div,←mul_div_assoc]
  exact div_le_div_of_nonneg_right h (norm_nonneg _)

def tailMajor (n v : ℝ) :=
  2*n^2*exp (-n*(0.05-0.31*0.32))*exp ((6-0.31*n)*v)

lemma true_tail {n : ℕ} {x r y z v : ℝ} (adj : Bool) (hn : 513 ≤ n)
    (hxy : x = 1-2*y) (hu : x^2+r^2=1) (hr : 0 < r) (hnr : 1.99 < n*r)
    (hy : 0 ≤ y) (hy' : y < 1) (hz : 0 ≤ z) (hz' : z ≤ 1) (hv : 0.32 ≤ v) :
    ‖trueIntegrand adj n x r y z v‖ ≤ tailMajor n v := by
  have hv' : 0 ≤ v := by linarith
  have hp := (mass_upper n hy hy' hz hz' hv').1
  rw [trueIntegrand,norm_smul,Real.norm_of_nonneg hp.le]
  apply (mul_le_mul (mass_tail n hy hy' hz hz' hv)
      (component_global adj hn hxy hu hr hnr hy hy' hz hz' hv') (norm_nonneg _) (exp_pos _).le).trans
  unfold tailMajor
  rw [mul_left_comm,←exp_add,mul_assoc (2*(n:ℝ)^2),←exp_add]
  exact le_of_eq (by ring_nf)

#print axioms true_tail
end
end BorosMoll
