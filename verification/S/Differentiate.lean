import Expansion
namespace BorosMoll
open MeasureTheory Real Finset
noncomputable section

lemma angular_eq (n : ℕ) {φ : ℝ} (hp : 0 < φ) (hq : φ < π) :
    angular n φ = rowB n (cos φ) := by
  have hc : 0 < cos (φ/2) := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos],by linarith⟩
  have h := Real.cos_two_mul (φ/2)
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at h
  have ha : (cos φ+1)/2 = cos (φ/2)^2 := by linarith
  have hb : (cos φ-1)/2 = -(tan (φ/2)^2)*cos (φ/2)^2 := by
    rw [Real.tan_eq_sin_div_cos]
    field_simp
    nlinarith [sin_sq_add_cos_sq (φ/2)]
  unfold angular row rowB evaluate
  rw [mul_sum]
  apply sum_congr rfl
  intro i hi
  have k := Nat.le_of_lt_succ (mem_range.mp hi)
  unfold bern
  dsimp only
  rw [ha,hb,mul_pow,mul_assoc _ ((cos (φ/2)^2)^i),←pow_add,Nat.add_sub_of_le k]
  ring

lemma angular_slope (n : ℕ) {φ : ℝ} (hp : 0 < φ) (hq : φ < π) :
    deriv (angular n) φ = -sin φ * rowD n (cos φ) := by
  have h : HasDerivAt (angular n) (rowD n (cos φ) * -sin φ) φ := by
    apply ((rowB_diff _ _).comp φ (hasDerivAt_cos _)).congr_of_eventuallyEq
    filter_upwards [isOpen_Ioo.mem_nhds (show φ ∈ Set.Ioo (0:ℝ) π from ⟨hp,hq⟩)] with t ht
    exact angular_eq _ ht.1 ht.2
  rw [h.deriv,mul_comm]

lemma axis_x {x : ℝ} (hx : |x| ≤ 1) (v : ℝ) :
    HasDerivAt (fun t => axis t v) (stretch x v ^2) x := by
  have hp : 0 < (cosh v + x*sinh v) := den_pos hx
  have h₁ := ((hasDerivAt_id' x).mul_const (cosh v)).const_add (sinh v)
  have h₂ := ((hasDerivAt_id' x).mul_const (sinh v)).const_add (cosh v)
  convert h₁.div h₂ hp.ne' using 1 <;> try rfl
  unfold stretch
  simp
  field_simp
  nlinarith [cosh_sq_sub_sinh_sq v]

lemma W_x {x : ℝ} (hx : |x| ≤ 1) (z v : ℝ) :
    HasDerivAt (fun t => W ((1-t)/2) z v) (W ((1-x)/2) z v*sinh v*stretch x v) x := by
  have hp : 0 < (cosh v + x*sinh v) := den_pos hx
  have he (t : ℝ) : W ((1-t)/2) z v = susc z v * (exp (-v) * (cosh v+t*sinh v)) := by
    rw [W,(tilt_form (by ring : t=1-2*((1-t)/2)) v).1]
    rfl
  simp_rw [he]
  have h := ((hasDerivAt_id' x).mul_const (sinh v)).const_add (cosh v)
  convert (h.const_mul (exp (-v))).const_mul (susc z v) using 1 <;> try rfl
  unfold stretch
  field_simp

lemma mass_x (n : ℕ) {x : ℝ} (hx : |x| ≤ 1) (z v : ℝ) :
    HasDerivAt (fun t => adjMass n ((1-t)/2) z v)
      (n * adjMass n ((1-x)/2) z v*sinh v*stretch x v) x := by
  convert ((W_x hx z v).pow n).const_mul (jacobian (pval z v) * jacobian (qval z v))
    using 1 <;> try rfl
  unfold adjMass
  cases n with
  | zero => simp
  | succ k => rw [Nat.succ_sub_one,pow_succ];ring

lemma S_diff (n : ℕ) (x E : ℝ) : HasDerivAt (fun t => S n t E) (S₁ n x E) x :=
  (((jac_ode n).dC x).const_mul (1+E)).sub ((L_deriv n x).const_mul E)

lemma shellD_eq (n : ℕ) {x : ℝ} (hx : |x| < 1) (z v : ℝ) :
    shellD n x z v = n * adjMass n ((1-x)/2) z v*sinh v*stretch x v *
      S n (axis x v) (excess z v) + adjMass n ((1-x)/2) z v *
      (S₁ n (axis x v) (excess z v) * stretch x v ^ 2) := by
  have hS := (S_diff n _ (excess z v)).comp x (axis_x hx.le v)
  exact (shell_diff n hx z v).unique ((mass_x n hx.le z v).mul hS)

lemma radius_identity (x r v : ℝ) : radius x r v = r*stretch x v := by
  unfold radius den stretch
  ring

lemma slope_identity (n : ℕ) {x : ℝ} (hx : |x| < 1) (r z v : ℝ) :
    (trueIntegrand false n x r ((1-x)/2) z v).im =
      (-r / (amplitude n x r * freq n)) * shellD n x z v := by
  rw [shellD_eq n hx]
  unfold trueIntegrand component fieldVec
  simp only [Bool.false_eq_true,ite_false,Complex.smul_im,smul_eq_mul,Complex.div_ofReal_im,
    rawSlope,rawJ,v2,radius_identity]
  ring

lemma next_shell (n : ℕ) (x r z v : ℝ) :
    (trueIntegrand true n x r ((1-x)/2) z v).im =
      ((n+3:ℝ)/(amplitude n x r * freq n * r)) *
        (shell (n+1) x z v - x*shell n x z v) := by
  unfold trueIntegrand component fieldVec
  simp only [ite_true,Complex.smul_im,smul_eq_mul,Complex.div_ofReal_im,
    rawNext,v2,shell,adjMass,pow_succ]
  ring

lemma main_shell (adj : Bool) (n : ℕ) (x r z v : ℝ) :
    (trueIntegrand adj n x r ((1-x)/2) z v).re =
      (amplitude n x r)⁻¹ * shell n x z v := by
  unfold trueIntegrand component fieldVec
  cases adj <;> simp only [Bool.false_eq_true,ite_false,ite_true,Complex.smul_re,
    smul_eq_mul,Complex.div_ofReal_re,rawSlope,rawNext,v2,shell] <;> ring

#print axioms slope_identity
#print axioms next_shell
#print axioms angular_slope
end
end BorosMoll
