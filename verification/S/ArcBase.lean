import ArcCheck

namespace BorosMoll.Dual
open Real Set MeasureTheory intervalIntegral
noncomputable section

def E : ℤ := 100000000000000000000000000000000
def seed : ℤ := 99691733373312797619777340874204
def knot (i : ℕ) : ℝ := i*π/80
def Near (i : ℕ) (q : ℤ) (e : ℕ) := |E*cos (2*knot i)-(q:ℝ)| ≤ (e:ℝ)

lemma knot_mono (i : ℕ) : knot i ≤ knot (i+1) := by
  unfold knot;push_cast;linarith [Real.pi_pos]

lemma half_close {x : ℝ} {p q : ℤ} (hx : 0 ≤ cos x)
    (hp : |E*cos (2*x)-(p:ℝ)| ≤ 2)
    (h : 2 ≤ q ∧ 2*(q-2)^2 ≤ E*(E+p-2) ∧ E*(E+p+2) ≤ 2*(q+2)^2) :
    |E*cos x-(q:ℝ)| ≤ 2 := by
  have hq : (2:ℝ) ≤ q := by exact_mod_cast h.1
  have h₁ := (Int.cast_le (R:=ℝ)).mpr h.2.1
  have h₂ := (Int.cast_le (R:=ℝ)).mpr h.2.2
  have e : (0:ℝ) ≤ E := by unfold E; norm_num
  push_cast at h₁ h₂
  rw [Real.cos_two_mul,abs_le] at hp
  have hl : (q:ℝ)-2 ≤ E*cos x := by
    apply le_of_sq_le_sq _ (by positivity)
    linarith only [h₁,mul_le_mul_of_nonneg_left hp.1 e]
  have hu : E*cos x ≤ (q:ℝ)+2 := by
    apply le_of_sq_le_sq _ (by linarith)
    linarith only [h₂,mul_le_mul_of_nonneg_left hp.2 e]
  rw [abs_le]
  constructor <;> linarith

lemma first_near : Near 1 seed 2 := by
  have h₀ : |E*cos (π/5)-(80901699437494742410229341718282:ℤ)| ≤ 2 := by
    rw [Real.cos_pi_div_five]
    have hs : √(5:ℝ)^2=5 := Real.sq_sqrt (by norm_num)
    have hl : (223606797749978969640917366873125:ℝ)/10^32 ≤ √5 := by
      apply le_of_sq_le_sq _ (by positivity)
      rw [hs];norm_num
    have hu : √5 ≤ (223606797749978969640917366873129:ℝ)/10^32 := by
      apply le_of_sq_le_sq _ (by positivity)
      rw [hs];norm_num
    unfold E;push_cast
    rw [abs_le];constructor <;> linarith
  have hcos {x : ℝ} (h : 0 ≤ x ∧ x ≤ π/2) : 0 ≤ cos x :=
    cos_nonneg_of_mem_Icc ⟨by linarith [h.1,Real.pi_pos],h.2⟩
  rw [show π/5=2*(π/10) by ring] at h₀
  have h₁ := half_close (q:=95105651629515357211643933337938)
    (hcos (by constructor <;> linarith [Real.pi_pos])) h₀ (by decide +kernel)
  rw [show π/10=2*(π/20) by ring] at h₁
  have h₂ := half_close (q:=98768834059513772619004024769344)
    (hcos (by constructor <;> linarith [Real.pi_pos])) h₁ (by decide +kernel)
  rw [show π/20=2*(π/40) by ring] at h₂
  have h₃ := half_close (q:=seed)
    (hcos (by constructor <;> linarith [Real.pi_pos])) h₂ (by decide +kernel)
  simpa [Near,knot,show (2:ℝ)*(π/80)=π/40 by ring] using h₃

lemma zero_near : Near 0 E 0 := by simp [Near,knot]

lemma step_near {i : ℕ} {p q r : ℤ} {a b c : ℕ} (h₀ : Near i p a)
    (h₁ : Near (i+1) q b)
    (hh : |2*seed*q-E*p-E*r| ≤ E ∧ 5+a+2*b ≤ c) :
    Near (i+2) r c := by
  have h₂ := first_near
  unfold Near at *
  have h₃ := (Int.cast_le (R:=ℝ)).mpr hh.1
  have h₄ : (5:ℝ)+a+2*b ≤ c := by exact_mod_cast hh.2
  push_cast at h₂ h₃
  have hp : (0:ℝ) < E := by unfold E;norm_num
  have hd : |(seed:ℝ)| ≤ E := by unfold E seed;norm_num
  have he : cos (2*knot (i+2))+cos (2*knot i) =
      2*cos (2*knot (i+1))*cos (2*knot 1) := by
    rw [Real.cos_add_cos]
    congr 2 <;> unfold knot <;> push_cast <;> ring
  have ht := mul_le_mul (Real.abs_cos_le_one (2*knot (i+1))) h₂ (abs_nonneg _) zero_le_one
  have hu := mul_le_mul hd h₁ (abs_nonneg _) hp.le
  rw [←abs_mul,abs_le] at ht hu
  rw [abs_le] at h₀ h₃
  rw [abs_le]
  constructor <;> apply le_of_mul_le_mul_left _ hp <;>
    linarith only [h₃.1,h₃.2,mul_le_mul_of_nonneg_left h₄ hp.le,
      mul_le_mul_of_nonneg_left h₀.1 hp.le,mul_le_mul_of_nonneg_left h₀.2 hp.le,
      mul_le_mul_of_nonneg_left ht.1 hp.le,mul_le_mul_of_nonneg_left ht.2 hp.le,
      hu.1,hu.2,congrArg (fun a : ℝ => a*(E:ℝ)^2) he]

#print axioms first_near
#print axioms step_near
end
end BorosMoll.Dual
