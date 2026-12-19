import Rotate

namespace BorosMoll
open Real Set MeasureTheory
noncomputable section

def den (x v : ℝ) := cosh v + x * sinh v
def num (x v : ℝ) := sinh v + x * cosh v
def axis (x v : ℝ) := num x v / den x v
def radius (x r v : ℝ) := r / den x v

lemma den_pos {x v : ℝ} (hx : |x| ≤ 1) : 0 < den x v := by
  have hs : |sinh v| < cosh v := by
    rw [abs_lt]
    constructor
    · linarith [Real.cosh_add_sinh v, Real.exp_pos v]
    · linarith [Real.cosh_sub_sinh v, Real.exp_pos (-v)]
  have h : |x * sinh v| < cosh v := by
    rw [abs_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (abs_nonneg _) hx) hs
  unfold den
  linarith [(abs_lt.mp h).1]

lemma den_deriv (x v : ℝ) : HasDerivAt (den x) (num x v) v :=
  (hasDerivAt_cosh v).add ((hasDerivAt_sinh v).const_mul _)
lemma num_deriv (x v : ℝ) : HasDerivAt (num x) (den x v) v :=
  (hasDerivAt_sinh v).add ((hasDerivAt_cosh v).const_mul _)

lemma den_sq {x r v : ℝ} (hu : x^2 + r^2 = 1) : den x v ^2 - num x v ^2 = r^2 := by
  unfold den num
  linear_combination (1-x^2) * Real.cosh_sq_sub_sinh_sq v - hu

lemma axis_unit {x r v : ℝ} (hu : x^2 + r^2 = 1) :
    axis x v ^ 2 + radius x r v ^ 2 = 1 := by
  have hx : |x| ≤ 1 := by rw [abs_le];constructor <;> nlinarith [sq_nonneg r]
  have h : 0 < den x v := den_pos hx
  unfold axis radius
  field_simp
  linarith [den_sq (v := v) hu]

lemma axis_deriv {x r : ℝ} (hu : x^2 + r^2 = 1) (v : ℝ) :
    HasDerivAt (axis x) (radius x r v ^ 2) v := by
  have hx : |x| ≤ 1 := by rw [abs_le];constructor <;> nlinarith [sq_nonneg r]
  have h : 0 < den x v := den_pos hx
  convert (num_deriv x v).div (den_deriv x v) h.ne' using 1 <;> try rfl
  unfold radius
  rw [div_pow,←sq,←sq,den_sq hu]

lemma radius_deriv {x r : ℝ} (hx : |x| ≤ 1) (v : ℝ) :
    HasDerivAt (radius x r) (-axis x v * radius x r v) v := by
  have h : 0 < den x v := den_pos hx
  convert (hasDerivAt_const v r).div (den_deriv x v) h.ne' using 1 <;> try rfl
  unfold axis radius
  ring

lemma travel_all {x : ℝ} (hx : |x| ≤ 1) (v : ℝ) :
    HasDerivAt (travel x) (stretch x v) v := by
  have hc : Continuous (stretch x) := by
    apply continuous_const.div (continuous_cosh.add (continuous_const.mul continuous_sinh))
    exact fun u => (den_pos (v := u) hx).ne'
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

def jacVec (C D : ℝ → ℝ) (x r ν v : ℝ) : ℂ :=
  ↑(C (axis x v)) - ↑(radius x r v * D (axis x v) / ν) * Complex.I

structure JacobiODE (C D D₂ : ℝ → ℝ) (ν : ℝ) : Prop where
  dC : ∀ t : ℝ, HasDerivAt C (D t) t
  dD : ∀ t : ℝ, HasDerivAt D (D₂ t) t
  ode : ∀ t : ℝ, (1-t^2)*D₂ t - 4*t*D t + ν^2*C t = 0

lemma jac_deriv {x r ν : ℝ} {C D D₂ : ℝ → ℝ} (hu : x^2 + r^2 = 1)
    (hn : 0 < ν) (hJ : JacobiODE C D D₂ ν) (v : ℝ) :
    HasDerivAt (jacVec C D x r ν)
      (gen (ν*radius x r v) (axis x v) (jacVec C D x r ν v)) v := by
  have hx : |x| ≤ 1 := by rw [abs_le];constructor <;> nlinarith [sq_nonneg r]
  have hc := (hJ.dC _).comp v (axis_deriv hu v)
  have hd := (hJ.dD _).comp v (axis_deriv hu v)
  have hi := (((radius_deriv (r:=r) hx v).mul hd).div_const ν).ofReal_comp.mul_const Complex.I
  have h := hJ.ode (axis x v)
  rw [show 1-axis x v ^2 = radius x r v ^2 by linarith [axis_unit (v:=v) hu]] at h
  convert hc.ofReal_comp.sub hi using 1 <;> try rfl
  apply Complex.ext <;> simp [gen,jacVec,pow_two] <;> field_simp
  · linear_combination radius x r v * h

def osc (p v : ℝ) (z : ℂ) := Complex.exp (↑(p*v) * Complex.I) * z

lemma osc_unit {z : ℂ} (hz : ‖z‖ = 1) (p v : ℝ) : ‖osc p v z‖ = 1 := by
  simp [osc,Complex.norm_exp,hz]

theorem jac_flow {x r ν : ℝ} {C D D₂ : ℝ → ℝ} (hu : x^2 + r^2 = 1)
    (hn : 0 < ν) (hJ : JacobiODE C D D₂ ν) (h0 : ‖jacVec C D x r ν 0‖ = 1)
    {v : ℝ} (hv : 0 ≤ v) :
    let Y := jacVec C D x r ν
    let M := osc (ν*r) (travel x v) (Y 0)
    ‖Y v‖ ≤ exp (3*v) ∧
    ‖Y v - M‖ ≤ 3*v * exp (3*v) ∧
    ‖Y v - (exp (-1.5 * log (stretch x v)):ℂ) * M‖ ≤ 1.5*v * exp (3*v) := by
  have hx : |x| ≤ 1 := by rw [abs_le];constructor <;> nlinarith [sq_nonneg r]
  have ha : ∀ t ∈ Icc 0 v, |axis x t| ≤ 1 := by
    intro t _
    rw [abs_le];constructor <;> nlinarith [axis_unit (v:=t) hu,sq_nonneg (radius x r t)]
  let U (t : ℝ) := ν*r*travel x t
  let H (t : ℝ) := log (den x t)
  have hd : ∀ t ∈ Icc 0 v, HasDerivAt U (ν*radius x r t) t := by
    intro t _
    convert (travel_all hx t).const_mul (ν*r) using 1 <;> try rfl
    unfold radius stretch den
    ring
  have he : ∀ t ∈ Icc 0 v, HasDerivAt H (axis x t) t := by
    intro t _
    exact (den_deriv x t).log (den_pos hx).ne'
  have hU : U 0 = 0 := by simp [U,travel]
  have hH : H 0 = 0 := by simp [H,den]
  have hy := fun t (_ : t ∈ Icc 0 v) => jac_deriv hu hn hJ t
  have hr := rotate_raw hv h0 hU ha hy hd
  have hc := rotate_centered hv h0 hU hH ha hy hd he
  refine ⟨hr.1,hr.2,?_⟩
  have hw : -1.5 * log (stretch x v) = 1.5 * H v := by
    change -1.5 * log (1 / den x v) = 1.5 * log (den x v)
    rw [one_div,Real.log_inv]; ring
  simp only [osc,hw,← mul_assoc]
  exact hc

#print axioms jac_flow
end
end BorosMoll
