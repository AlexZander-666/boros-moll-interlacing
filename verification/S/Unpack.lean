import Differentiate
namespace BorosMoll
open MeasureTheory Set Real
noncomputable section

def lifted (adj : Bool) (n : ℕ) (x r : ℝ) (a : ℝ × ℝ) :=
  trueIntegrand adj n x r ((1-x)/2) (sin a.2) a.1

lemma lifted_integrable (adj : Bool) (n : ℕ) {x : ℝ} (hx : |x| < 1) (r : ℝ) :
    Integrable (lifted adj n x r) spaceVol := by
  have hr : Integrable (fun a => (lifted adj n x r a).re) spaceVol := by
    unfold lifted
    simp_rw [main_shell]
    exact (shell_joint n hx.le).1.const_mul _
  have hi : Integrable (fun a => (lifted adj n x r a).im) spaceVol := by
    unfold lifted
    cases adj
    · simp_rw [slope_identity n hx]
      exact (shellD_joint n x).1.const_mul _
    · simp_rw [next_shell]
      exact ((shell_joint (n+1) hx.le).1.sub ((shell_joint n hx.le).1.const_mul x)).const_mul _
  have h := (hr.ofReal (𝕜:=ℂ)).add ((hi.ofReal (𝕜:=ℂ)).mul_const Complex.I)
  exact h.congr (Filter.Eventually.of_forall fun _ => Complex.re_add_im _)

lemma average_eq (adj : Bool) (n : ℕ) {x : ℝ} (hx : |x| < 1) (r : ℝ) :
    averageVec adj n x r ((1-x)/2) =
      (2/π:ℝ) • ∫ a, lifted adj n x r a ∂spaceVol := by
  unfold averageVec mean
  rw [intervalIntegral.integral_of_le (by positivity : (0:ℝ) ≤ π/2)]
  have h := lifted_integrable adj n hx r
  unfold spaceVol at h ⊢
  rw [integral_prod_symm _ h]
  rfl

def mainScale (n : ℕ) (x r : ℝ) := betaScale n^2/(π * amplitude n x r)
def successorScale (n : ℕ) (x r : ℝ) :=
  ((n+3:ℝ)/(freq n*r)) * (betaScale (n+1)^2/(π * amplitude n x r))
def oldScale (n : ℕ) (x r : ℝ) := ((n+3:ℝ)/(freq n*r)) * x * mainScale n x r

lemma average_re (adj : Bool) (n : ℕ) {x : ℝ} (hx : |x| < 1) (r : ℝ) :
    (averageVec adj n x r ((1-x)/2)).re = mainScale n x r * rowB n x := by
  rw [average_eq adj n hx r,Complex.smul_re,smul_eq_mul]
  have h := Complex.reCLM.integral_comp_comm (lifted_integrable adj n hx r)
  change (∫ a,(lifted adj n x r a).re ∂spaceVol) = (∫ a,lifted adj n x r a ∂spaceVol).re at h
  rw [←h]
  simp only [lifted,main_shell]
  rw [integral_const_mul,mainScale]
  have he := (shell_joint n hx.le).2
  unfold joint sampled at he
  linear_combination (π⁻¹*(amplitude n x r)⁻¹)*he

lemma average_false (n : ℕ) {x : ℝ} (hx : |x| < 1) (r : ℝ) :
    (averageVec false n x r ((1-x)/2)).im =
      (mainScale n x r/freq n) * (-r*rowD n x) := by
  rw [average_eq false n hx r,Complex.smul_im,smul_eq_mul]
  have h := Complex.imCLM.integral_comp_comm (lifted_integrable false n hx r)
  change (∫ a,(lifted false n x r a).im ∂spaceVol) = (∫ a,lifted false n x r a ∂spaceVol).im at h
  rw [←h]
  simp only [lifted,slope_identity n hx]
  rw [integral_const_mul,mainScale]
  have he := (shellD_joint n x).2
  unfold joint sampled at he
  linear_combination (π⁻¹*(-r)*(amplitude n x r)⁻¹*(freq n)⁻¹)*he

lemma average_true (n : ℕ) {x : ℝ} (hx : |x| < 1) (r : ℝ) :
    (averageVec true n x r ((1-x)/2)).im =
      successorScale n x r * rowB (n+1) x - oldScale n x r * rowB n x := by
  rw [average_eq true n hx r,Complex.smul_im,smul_eq_mul]
  have h := Complex.imCLM.integral_comp_comm (lifted_integrable true n hx r)
  change (∫ a,(lifted true n x r a).im ∂spaceVol) = (∫ a,lifted true n x r a ∂spaceVol).im at h
  rw [←h]
  simp only [lifted,next_shell]
  have h₁ := (shell_joint (n+1) hx.le).1
  have h₂ := ((shell_joint n hx.le).1.const_mul x)
  unfold sampled at h₁ h₂
  rw [integral_const_mul,integral_sub h₁ h₂,
    integral_const_mul,successorScale,oldScale,mainScale]
  have he := (shell_joint n hx.le).2
  have hd := (shell_joint (n+1) hx.le).2
  unfold joint sampled at he hd
  linear_combination ((n+3:ℝ)*π⁻¹*(amplitude n x r)⁻¹*(freq n)⁻¹*r⁻¹)*(hd-x*he)

theorem beta_bridge : BetaBridge := by
  intro n hn φ hp hq _
  let x := cos φ
  let r := sin φ
  have hr : 0 < r := sin_pos_of_pos_of_lt_pi hp hq
  have ht : x^2+r^2=1 := cos_sq_add_sin_sq _
  have hx : |x| < 1 := by rw [abs_lt];constructor <;> nlinarith
  have hn' : 0 < n := by omega
  have hf := freq_pos hn'
  have hs : 0 < amplitude n x r := jac_norm_pos hr hn'
  have h₁ := betaScale_pos n
  have h₂ := betaScale_pos (n+1)
  have ha : 0 < mainScale n x r := by unfold mainScale;positivity
  have hc : 0 < successorScale n x r := by unfold successorScale;positivity
  refine ⟨mainScale n x r,mainScale n x r / freq n,successorScale n x r,oldScale n x r,
    ha,div_pos ha hf,hc,?_,?_⟩
  · rw [angular_eq _ hp hq,angular_slope _ hp hq]
    exact Complex.ext (average_re false n hx r) (average_false n hx r)
  · rw [angular_eq _ hp hq,angular_eq _ hp hq]
    exact Complex.ext (average_re true n hx r) (average_true n hx r)

theorem from_main_certificate (small : ∀ n, 1 ≤ n → n ≤ 512 → Pair n)
    (hC : MainCertificate) : Problem :=
  reduction small beta_bridge hC

#print axioms beta_bridge
#print axioms from_main_certificate
end
end BorosMoll
