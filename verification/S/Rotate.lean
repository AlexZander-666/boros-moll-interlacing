import MainPhase
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

namespace BorosMoll
open Real Set
open scoped ComplexConjugate
noncomputable section

theorem growth {f d : ℝ → ℂ} {v k : ℝ} (hv : 0 ≤ v) (hk : 0 ≤ k)
    (h₀ : ‖f 0‖ = 1)
    (hf : ∀ x ∈ Icc 0 v, HasDerivAt f (d x) x)
    (hb : ∀ x ∈ Icc 0 v, ‖d x‖ ≤ k * ‖f x‖) :
    ‖f v‖ ≤ exp (k*v) ∧ ‖f v - f 0‖ ≤ k * v * exp (k*v) := by
  have h : ∀ x ∈ Icc 0 v, ‖f x‖ ≤ exp (k*x) := by
    have hc : ContinuousOn f (Icc 0 v) := fun x hx => (hf x hx).continuousAt.continuousWithinAt
    have ha := norm_le_gronwallBound_of_norm_deriv_right_le (f' := d) (K := k) (ε := 0)
      hc (fun x hx => (hf x (Ico_subset_Icc_self hx)).hasDerivWithinAt) h₀.le
      (fun x hx => by simpa using hb x (Ico_subset_Icc_self hx))
    simpa [gronwallBound_ε0] using ha
  refine ⟨h _ (right_mem_Icc.mpr hv), ?_⟩
  have he : ∀ x ∈ Ico 0 v, ‖d x‖ ≤ k * exp (k*v) := by
    intro x hx
    have hx' := Ico_subset_Icc_self hx
    exact (hb x hx').trans (mul_le_mul_of_nonneg_left
      ((h x hx').trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_left hx'.2 hk))) hk)
  have e := norm_image_sub_le_of_norm_deriv_le_segment'
    (fun x hx => (hf x hx).hasDerivWithinAt) he v (right_mem_Icc.mpr hv)
  rwa [sub_zero,mul_right_comm] at e

theorem rotate_perturb {Y P d b : ℝ → ℂ} {k v : ℝ}
    (hv : 0 ≤ v) (hk : 0 ≤ k)
    (hY₀ : ‖Y 0‖ = 1) (hP₀ : P 0 = 0)
    (hY : ∀ t ∈ Icc 0 v, HasDerivAt Y (d t * Y t + b t) t)
    (hP : ∀ t ∈ Icc 0 v, HasDerivAt P (d t) t)
    (hb : ∀ t ∈ Icc 0 v, ‖b t‖ ≤ k * ‖Y t‖) :
    ‖Y v‖ ≤ exp ((P v).re + k*v) ∧
    ‖Y v - Complex.exp (P v) * Y 0‖ ≤ k*v * exp ((P v).re + k*v) := by
  let A (t : ℝ) := Complex.exp (-P t)
  have hf : ∀ t ∈ Icc 0 v, HasDerivAt (fun s => A s * Y s) (A t * b t) t := by
    intro t ht
    convert ((hP t ht).neg.cexp.mul (hY t ht)) using 1 <;> try rfl
    unfold A; simp only [Pi.neg_apply]; ring
  have h₀ : ‖A 0 * Y 0‖ = 1 := by simp [A,hP₀,hY₀]
  have he : ∀ t ∈ Icc 0 v, ‖A t * b t‖ ≤ k * ‖A t * Y t‖ := by
    intro t ht
    rw [norm_mul,norm_mul,mul_left_comm k]
    exact mul_le_mul_of_nonneg_left (hb t ht) (norm_nonneg _)
  obtain ⟨h₁,h₂⟩ := growth hv hk h₀ hf he
  have hau : Complex.exp (P v) * A v = 1 := by simp [A,←Complex.exp_add]
  have ha₀ : A 0 = 1 := by simp [A,hP₀]
  rw [ha₀,one_mul] at h₂
  have h₃ := mul_le_mul_of_nonneg_left h₁ (norm_nonneg (Complex.exp (P v)))
  have h₄ := mul_le_mul_of_nonneg_left h₂ (norm_nonneg (Complex.exp (P v)))
  rw [← norm_mul,←mul_assoc,hau,one_mul,Complex.norm_exp,← Real.exp_add] at h₃
  rw [← norm_mul,mul_sub,←mul_assoc,hau,one_mul,Complex.norm_exp,mul_left_comm,←Real.exp_add] at h₄
  exact ⟨h₃,h₄⟩

def gen (u x : ℝ) (z : ℂ) := (u : ℂ) * Complex.I * z +
  3 * (x:ℂ) * Complex.I * (z.im:ℂ)

lemma gen_decomp (u x : ℝ) (z : ℂ) : gen u x z =
    (1.5 * (x:ℂ) + u * Complex.I) * z - 1.5 * (x:ℂ) * conj z := by
  unfold gen
  apply Complex.ext <;> simp; ring

lemma rotate_raw {Y : ℝ → ℂ} {U u x : ℝ → ℝ} {v : ℝ}
    (hv : 0 ≤ v) (hY₀ : ‖Y 0‖ = 1) (hU₀ : U 0 = 0)
    (hx : ∀ t ∈ Icc 0 v, |x t| ≤ 1)
    (hY : ∀ t ∈ Icc 0 v, HasDerivAt Y (gen (u t) (x t) (Y t)) t)
    (hU : ∀ t ∈ Icc 0 v, HasDerivAt U (u t) t) :
    ‖Y v‖ ≤ exp (3*v) ∧
    ‖Y v - Complex.exp (U v * Complex.I) * Y 0‖ ≤ 3*v * exp (3*v) := by
  let P (t : ℝ) := (U t : ℂ) * Complex.I
  let d (t : ℝ) := (u t : ℂ) * Complex.I
  let b (t : ℝ) := 3 * (x t:ℂ) * Complex.I * ((Y t).im:ℂ)
  have hb : ∀ t ∈ Icc 0 v, ‖b t‖ ≤ 3 * ‖Y t‖ := by
    intro t ht
    simp only [b,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs]
    norm_num
    exact mul_le_mul (mul_le_of_le_one_right (by norm_num) (hx t ht))
      (Complex.abs_im_le_norm _) (abs_nonneg _) (by norm_num)
  have hp : ∀ t ∈ Icc 0 v, HasDerivAt P (d t) t := fun t ht =>
    (hU t ht).ofReal_comp.mul_const _
  have ha := rotate_perturb hv (by norm_num : (0:ℝ) ≤ 3) hY₀
    (show P 0 = 0 by simp [P,hU₀]) hY hp hb
  simpa [P] using ha

lemma rotate_centered {Y : ℝ → ℂ} {U H u x : ℝ → ℝ} {v : ℝ}
    (hv : 0 ≤ v) (hY₀ : ‖Y 0‖ = 1) (hU₀ : U 0 = 0) (hH₀ : H 0 = 0)
    (hx : ∀ t ∈ Icc 0 v, |x t| ≤ 1)
    (hY : ∀ t ∈ Icc 0 v, HasDerivAt Y (gen (u t) (x t) (Y t)) t)
    (hU : ∀ t ∈ Icc 0 v, HasDerivAt U (u t) t)
    (hH : ∀ t ∈ Icc 0 v, HasDerivAt H (x t) t) :
    ‖Y v - (exp (1.5 * H v):ℂ) * Complex.exp (U v * Complex.I) * Y 0‖ ≤
      1.5*v * exp (3*v) := by
  let P (t : ℝ) := 1.5 * (H t : ℂ) + U t * Complex.I
  let d (t : ℝ) := 1.5 * (x t : ℂ) + u t * Complex.I
  let b (t : ℝ) := -(1.5 * (x t:ℂ) * conj (Y t))
  have hb : ∀ t ∈ Icc 0 v, ‖b t‖ ≤ 1.5 * ‖Y t‖ := by
    intro t ht
    simp only [b,norm_neg,norm_mul,Complex.norm_conj,Complex.norm_real,Real.norm_eq_abs]
    norm_num
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by norm_num) (hx t ht))
      (norm_nonneg _)
  have hp : ∀ t ∈ Icc 0 v, HasDerivAt P (d t) t := fun t ht =>
    ((hH t ht).ofReal_comp.const_mul _).add ((hU t ht).ofReal_comp.mul_const _)
  have hy : ∀ t ∈ Icc 0 v, HasDerivAt Y (d t * Y t + b t) t := by
    intro t ht
    simpa [gen_decomp,d,b,sub_eq_add_neg] using hY t ht
  have ha := (rotate_perturb hv (by norm_num : (0:ℝ) ≤ 1.5) hY₀
    (show P 0 = 0 by simp [P,hU₀,hH₀]) hy hp hb).2
  have he : H v ≤ v := by
    have k := norm_image_sub_le_of_norm_deriv_le_segment'
      (fun t ht => (hH t ht).hasDerivWithinAt)
      (fun t ht => by simpa using hx t (Ico_subset_Icc_self ht)) v (right_mem_Icc.mpr hv)
    simp [hH₀] at k
    exact (le_abs_self _).trans k
  have e : Complex.exp (P v) = (exp (1.5 * H v):ℂ) *
      Complex.exp (U v * Complex.I) := by
    rw [Complex.ofReal_exp,Complex.ofReal_mul,←Complex.exp_add]
    simp [P]
  rw [e] at ha
  apply ha.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.exp_le_exp.mpr
  simp [P]
  linarith

#print axioms rotate_centered
#print axioms rotate_raw
end
end BorosMoll
