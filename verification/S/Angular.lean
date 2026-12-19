import SignStep
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

namespace BorosMoll
open Real Polynomial
noncomputable section

def angular (n : ℕ) (φ : ℝ) : ℝ :=
  (cos (φ/2)^2)^n * row n (-(tan (φ/2)^2))

/-- The two-vector criterion restricted to the part of the angular interval
    where an actual root is possible. Positive scales include the normalizations
    in the integral representation. -/
def AngularEstimate : Prop :=
  ∀ (n : ℕ), 513 ≤ n → ∀ φ : ℝ, 0 < φ → φ < π → 1.99 < (n:ℝ) * sin φ →
    angular n φ = 0 →
    ∃ (x y s t : ℝ), 0 < s ∧ 0 < t ∧
      x^2 + (s * deriv (angular n) φ - y)^2 < x^2 + y^2 ∧
      x^2 + (t * angular (n+1) φ - y)^2 < x^2 + y^2

lemma angular_deriv_root {n : ℕ} {t : ℝ} (hr : row n (-(t^2)) = 0) :
    deriv (angular n) (2*arctan t) =
      -(cos (arctan t)^2)^n * t * (1 / cos (arctan t)^2) *
        (rowPoly n).derivative.eval (-(t^2)) := by
  let φ := 2 * arctan t
  have hh : φ/2 = arctan t := by unfold φ; ring
  have hhalf : HasDerivAt (fun x : ℝ => x/2) (1/2) φ :=
    (hasDerivAt_id' φ).div_const 2
  have hc : cos (φ/2) ≠ 0 := by rw [hh]; exact (cos_arctan_pos _).ne'
  have ht := ((Real.hasDerivAt_tan hc).comp φ hhalf).pow 2
  have hd := ((((Real.hasDerivAt_cos _).comp φ hhalf).pow 2).pow n).mul
    (((rowPoly n).hasDerivAt _).comp φ ht.neg)
  have he := hd.deriv
  simp only [Pi.pow_apply, Pi.neg_apply, Function.comp_apply,
    eval_rowPoly, hh, tan_arctan, hr] at he
  change deriv (angular n) φ = _
  unfold angular
  convert he using 1
  · apply congrArg (fun f : ℝ → ℝ => deriv f φ); funext x
    simp
  · push_cast
    ring

lemma angle_sin (t : ℝ) : sin (2*arctan t) = 2*t/(1+t^2) := by
  rw [sin_two_mul, sin_arctan, cos_arctan]
  have h := Real.sq_sqrt (by positivity : 0 ≤ 1+t^2)
  have hs : 0 < √(1+t^2) := by positivity
  field_simp
  rw [h]

theorem angular_step (est : AngularEstimate) (n : ℕ) (hn : 513 ≤ n)
    {a : Fin n → ℝ} (ha : Rows n a) : Pair n := by
  apply pair_from_derivative ha
  intro i
  let t := √(-a i)
  have ht : 0 < t := Real.sqrt_pos.mpr (neg_pos.mpr (ha.2.1 i))
  have ht' : -(t^2) = a i := by
    rw [show t = √(-a i) from rfl, Real.sq_sqrt (neg_nonneg.mpr (ha.2.1 i).le), neg_neg]
  have hr : row n (-(t^2)) = 0 := by
    rw [ht', ha.2.2]
    exact ⟨i,rfl⟩
  have hsin := (true_root_range hn ha ht hr).2.2
  rw [← angle_sin] at hsin
  have h1 : 0 < 2*arctan t := mul_pos (by norm_num) (arctan_pos.mpr ht)
  have h2 : 2*arctan t < π := by linarith [arctan_lt_pi_div_two t]
  have eval (m : ℕ) : angular m (2*arctan t) =
      (cos (arctan t)^2)^m * row m (-(t^2)) := by
    simp [angular]
  obtain ⟨x,y,s,u,hs,hu,hD,hN⟩ := est n hn _ h1 h2 hsin (by rw [eval, hr, mul_zero])
  have key := common_target hs hu hD hN
  rw [angular_deriv_root hr,eval,ht'] at key
  have hc := cos_arctan_pos t
  have hpos : 0 < (cos (arctan t)^2)^n * t * (1 / cos (arctan t)^2) *
      (cos (arctan t)^2)^(n+1) := by positivity
  apply lt_of_mul_lt_mul_left _ hpos.le
  rw [mul_zero]
  convert neg_neg_of_pos key using 1
  ring

theorem from_angles
    (small : ∀ n, 1 ≤ n → n ≤ 512 → Pair n) (est : AngularEstimate) :
    Problem := by
  apply assemble small
  rintro n hn ⟨a,ha⟩
  exact angular_step est n hn ha

#print axioms from_angles
end
end BorosMoll
