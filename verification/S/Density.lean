import Phase
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

namespace BorosMoll
open Real MeasureTheory Set
noncomputable section

private lemma from_zero {f g : ℝ → ℝ} (h : ∀ s, HasDerivAt f (g s) s)
    (hp : ∀ s, 0 ≤ s → 0 ≤ g s) {u : ℝ} (hu : 0 ≤ u) :
    f 0 ≤ f u := by
  have hcont : Continuous f := continuous_iff_continuousAt.mpr (fun s => (h s).continuousAt)
  have hmono : MonotoneOn f (Ici 0) := monotoneOn_of_hasDerivWithinAt_nonneg
    (convex_Ici _) hcont.continuousOn (fun s _ => (h s).hasDerivWithinAt)
    (fun s hs => hp s (interior_subset hs))
  exact hmono (by simp) hu hu

private lemma tanhD (s : ℝ) : HasDerivAt tanh (1-tanh s ^ 2) s := by
  have H := (hasDerivAt_sinh s).div (hasDerivAt_cosh s) (cosh_pos s).ne'
  rw [show tanh = sinh / cosh by ext x; simp [tanh_eq_sinh_div_cosh]]
  convert! H using 1
  simp only [Pi.div_apply]
  have hh := cosh_pos s
  field_simp

lemma tanh_bounds {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ tanh u ∧ tanh u ≤ u ∧ u-u^3/3 ≤ tanh u := by
  have hpos {s : ℝ} (hs : 0 ≤ s) : 0 ≤ tanh s := by
    rw [tanh_eq_sinh_div_cosh]
    exact div_nonneg (sinh_nonneg_iff.mpr hs) (cosh_pos _).le
  have ht {s : ℝ} (hs : 0 ≤ s) : tanh s ≤ s := by
    have h := from_zero (fun x => (hasDerivAt_id' x).sub (tanhD x))
      (fun x _ => by nlinarith [sq_nonneg (tanh x)]) hs
    simpa using h
  refine ⟨hpos hu, ht hu,?_⟩
  have h := from_zero (fun x => (tanhD x).sub
    ((hasDerivAt_id' x).sub (((hasDerivAt_id' x).pow 3).div_const 3)))
    (fun x hx => by
      norm_num
      nlinarith [pow_le_pow_left₀ (hpos hx) (ht hx) 2]) hu
  simpa using h

private lemma logCoshD (s : ℝ) : HasDerivAt (fun t => log (cosh t)) (tanh s) s := by
  rw [tanh_eq_sinh_div_cosh]
  exact (hasDerivAt_cosh s).log (cosh_pos s).ne'

lemma log_cosh_bounds {u : ℝ} (hu : 0 ≤ u) :
    u^2/2-u^4/12 ≤ log (cosh u) ∧ log (cosh u) ≤ u^2/2 := by
  constructor
  · have h := from_zero (fun x => (logCoshD x).sub
      ((((hasDerivAt_id' x).pow 2).div_const 2).sub (((hasDerivAt_id' x).pow 4).div_const 12)))
      (fun x hx => by norm_num; linarith [(tanh_bounds hx).2.2]) hu
    simpa using h
  · have h := from_zero (fun x => (((hasDerivAt_id' x).pow 2).div_const 2).sub (logCoshD x))
      (fun x hx => by norm_num; linarith [(tanh_bounds hx).2.1]) hu
    simpa using h

lemma exp_neg_upper {u : ℝ} (hu : 0 ≤ u) : exp (-u) ≤ 1-u+u^2/2 := by
  have h := from_zero (fun x => (((hasDerivAt_const x (1:ℝ)).sub (hasDerivAt_id' x)).add
    (((hasDerivAt_id' x).pow 2).div_const 2)).sub ((hasDerivAt_id' x).neg.exp))
    (fun x hx => by norm_num; linarith [one_sub_le_exp_neg x]) hu
  simpa using h

def tilt (y v : ℝ) := 1-y+y*exp (-2*v)
lemma tilt_pos {y : ℝ} (hy : 0 ≤ y) (hy' : y < 1) (v : ℝ) : 0 < tilt y v :=
  add_pos_of_pos_of_nonneg (sub_pos.mpr hy') (mul_nonneg hy (exp_pos _).le)

lemma tilt_log {y v : ℝ} (hy : 0 ≤ y) (hy' : y < 1) (hv : 0 ≤ v) :
    -2*y*v ≤ log (tilt y v) ∧ log (tilt y v) ≤ -2*y*v+2*y*v^2 := by
  constructor
  · rw [← exp_le_exp, exp_log (tilt_pos hy hy' v)]
    have tangent (t : ℝ) :
        (t-(-2*y*v)+1)*exp (-2*y*v) ≤ exp t := by
      have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (t-(-2*y*v))) (exp_pos (-2*y*v)).le
      rwa [← exp_add,sub_add_cancel] at h
    have hz := tangent 0
    rw [exp_zero] at hz
    unfold tilt
    linarith [mul_le_mul_of_nonneg_left hz (sub_nonneg.mpr hy'.le),
      mul_le_mul_of_nonneg_left (tangent (-2*v)) hy]
  · apply (log_le_sub_one_of_pos (tilt_pos hy hy' v)).trans
    have h := exp_neg_upper (show 0 ≤ 2*v by positivity)
    rw [← neg_mul] at h
    unfold tilt
    linarith [mul_le_mul_of_nonneg_left h hy]

def jacobian (s : ℝ) : ℝ := if s=0 then 1 else √(s / tanh s) / cosh s ^ 2

lemma jacobian_bounds {s : ℝ} (hs : 0 ≤ s) :
    0 < jacobian s ∧ -s^2 ≤ log (jacobian s) ∧ log (jacobian s) ≤ 0 := by
  rcases hs.eq_or_lt with h|h
  · rw [← h]; simp [jacobian]
  rw [jacobian,if_neg h.ne']
  have hc := cosh_pos s
  have ht : 0 < tanh s := by
    rw [tanh_eq_sinh_div_cosh]
    exact div_pos (h.trans_le (self_le_sinh_iff.mpr h.le)) hc
  have hlo : 1 ≤ s / tanh s := (one_le_div ht).mpr (tanh_bounds h.le).2.1
  have hhi : s / tanh s ≤ cosh s ^ 2 := by
    apply (div_le_iff₀ ht).mpr
    rw [tanh_eq_sinh_div_cosh]
    field_simp
    exact (self_le_sinh_iff.mpr h.le).trans
      (le_mul_of_one_le_left (sinh_nonneg_iff.mpr h.le) (one_le_cosh _))
  have q := div_pos h ht
  refine ⟨by positivity,?_,?_⟩
  · rw [log_div (by positivity) (by positivity), log_pow, log_sqrt q.le]
    norm_num
    linarith [(log_cosh_bounds h.le).2, log_nonneg hlo]
  · apply Real.log_nonpos (by positivity)
    apply (div_le_one (by positivity : 0 < cosh s ^ 2)).mpr
    have e := Real.sqrt_le_sqrt hhi
    rw [Real.sqrt_sq hc.le] at e
    exact e.trans (by nlinarith [one_le_cosh s])

lemma log_mass {p q y v : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hy : 0 ≤ y) (hy' : y < 1) (hv : 0 ≤ v) :
    -(p^2+q^2)-2*y*v ≤ log (tilt y v)-2*log (cosh p)-2*log (cosh q) ∧
    log (tilt y v)-2*log (cosh p)-2*log (cosh q) ≤
      -(p^2+q^2)-2*y*v + (p^2+q^2)^2/6+2*y*v^2 := by
  have th := tilt_log hy hy' hv
  have lp := log_cosh_bounds hp
  have lq := log_cosh_bounds hq
  constructor
  · linarith
  · nlinarith [sq_nonneg (p*q)]

def density (n x y v p q : ℝ) : ℝ :=
  jacobian p * jacobian q *
    exp (n * (log (tilt y v)-2*log (cosh p)-2*log (cosh q)) - 1.5*log (stretch x v))

theorem density_log {n x y v p q A : ℝ}
    (hn : 0 ≤ n) (hx : 0 ≤ x) (hx' : x ≤ 1)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hy : 0 ≤ y) (hy' : y < 1) (hv : 0 ≤ v)
    (hA : A ≤ 1) (hshape : p^2+q^2=A*v^2) :
    0 < density n x y v p q ∧
    -(n*A)*v^2-(2*n*y)*v+1.5*x*v-A*v^2 ≤ log (density n x y v p q) ∧
    log (density n x y v p q) ≤
      -(n*A)*v^2-(2*n*y)*v+phaseDelta (n*A) (2*n*y) v-1.5*log (stretch x v) := by
  obtain ⟨gp,lp,up⟩ := jacobian_bounds hp
  obtain ⟨gq,lq,uq⟩ := jacobian_bounds hq
  unfold density
  refine ⟨by positivity,?_⟩
  rw [log_mul (by positivity) (by positivity), log_mul gp.ne' gq.ne',log_exp]
  have hl := log_le_log (stretch_pos hx hx' v) (stretch_exp hx hx' hv).2
  rw [log_exp] at hl
  have h := log_mass hp hq hy hy' hv
  rw [hshape] at h
  constructor
  · linarith [mul_le_mul_of_nonneg_left h.1 hn]
  · have hs : (A*v^2)^2 ≤ A*v^4 := by
      have haa : 0 ≤ A*v^2 := by rw [← hshape]; positivity
      have ha := mul_le_of_le_one_left (sq_nonneg v) hA
      nlinarith [mul_le_mul_of_nonneg_left ha haa]
    unfold phaseDelta
    linarith [mul_le_mul_of_nonneg_left h.2 hn, mul_le_mul_of_nonneg_left hs hn]
#print axioms density_log
end
end BorosMoll
