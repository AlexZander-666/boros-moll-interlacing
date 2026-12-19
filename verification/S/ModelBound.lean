import WaveParams

namespace BorosMoll
open Real Set MeasureTheory
noncomputable section

def mainA (k : ℝ) : ℝ :=
  if k ≤ 1 then 0.53 else if k ≤ 1.5 then 0.30 else if k ≤ 2 then 0.4 else
    if k ≤ 3 then 0.56 else if k ≤ 4 then 0.69 else if k ≤ 5 then 0.76 else 0.79

def mainB (k : ℝ) : ℝ :=
  if k ≤ 3 then 0.45 else if k ≤ 4 then 0.66 else if k ≤ 5 then 0.76 else 0.79

namespace WaveParams
variable {n : ℕ} {x r y t a b k : ℝ} (p : WaveParams n x r y t a b k)
include p

lemma shift_lo : -0.111 ≤ b-2.5*t := by linarith [p.bp,p.tMax]
lemma shift_hi : b-2.5*t ≤ 1 := by linarith [p.hb',p.ht]
lemma shift_pos (hk : 4 ≤ k) : 0 ≤ b-2.5*t := by
  have h₁ := mul_le_mul_of_nonneg_right (by nlinarith : 16 ≤ k^2) p.ht.le
  have h₂ := mul_le_mul_of_nonneg_right p.ha' p.bp
  linarith [p.kMax,p.ht]
lemma shift_sparse (hb : b = 1) : 0 ≤ b-2.5*t := by linarith [p.tMax]
lemma shift_zero (ha : a = 1) (hk : k ≤ 2) : b-2.5*t ≤ 0 := by
  have h₁ := mul_le_mul_of_nonneg_right (by nlinarith [p.kp] : k^2 ≤ 4) p.ht.le
  linarith [p.kMin ha,p.ht]
lemma shift_three (ha : a = 1) (hk : k ≤ 3) : b-2.5*t ≤ 0.095 := by
  have h₁ := mul_le_mul_of_nonneg_right (by nlinarith [p.kp] : k^2 ≤ 9) p.ht.le
  linarith [p.kMin ha,p.tMax]
lemma shift_four (ha : a = 1) (hk : k ≤ 4) : b-2.5*t ≤ 0.26 := by
  have h₁ := mul_le_mul_of_nonneg_right (by nlinarith [p.kp] : k^2 ≤ 16) p.ht.le
  linarith [p.kMin ha,p.tMax]

lemma im_bound_A (ha : a = 1) (hk : 1 < k) {c : ℝ} (hc : 0.5 ≤ c) (hc' : c ≤ 1) :
    mainA k ≤ k*(fourier c (b-2.5*t) k).im := by
  unfold mainA
  rw [if_neg hk.not_ge]
  split_ifs with h₁ h₂ h₃ h₄ h₅
  · exact medium_one hc hc' p.shift_lo (p.shift_zero ha (by linarith)) hk.le h₁
  · exact medium_two hc hc' p.shift_lo (p.shift_zero ha h₂) (by linarith) h₂
  · exact medium_three hc hc' p.shift_lo (p.shift_three ha h₃) (by linarith) h₃
  · exact medium_four hc hc' p.shift_lo (p.shift_four ha h₄) (by linarith) h₄
  · exact high_four (by linarith) hc' (p.shift_pos (by linarith)) p.shift_hi (by linarith)
  · exact high_five (by linarith) hc' (p.shift_pos (by linarith)) p.shift_hi (by linarith)

lemma im_bound_B (hb : b = 1) {c : ℝ} (hc : 0 < c) (hc' : c ≤ a) :
    mainB k ≤ k*(fourier c (b-2.5*t) k).im := by
  obtain ⟨hl,hu⟩ := p.kSparse hb
  have hs : 2052*c ≤ (1+k^2)^2 := by linarith
  unfold mainB
  split_ifs with h₁ h₂ h₃
  · exact sparse_one hc hs (p.shift_sparse hb) p.shift_hi p.kp hl (by linarith)
  · exact sparse_two hc hs (p.shift_sparse hb) p.shift_hi (by linarith) h₂
  · exact high_four hc (hc'.trans p.ha') (p.shift_sparse hb) p.shift_hi (by linarith)
  · exact high_five hc (hc'.trans p.ha') (p.shift_sparse hb) p.shift_hi (by linarith)

theorem model_bound_A (ha : a = 1) : mainA k ≤ max 1 k/t*‖mean (model n x r y)‖ := by
  apply project_from_wave p.ht p.hn' x p.hr y (by positivity)
  rw [←p.ha,←p.hb,←p.hk]
  rcases le_or_gt k 1 with h|h
  · left
    rw [mainA,if_pos h,max_eq_left h]
    intro z hz
    rw [one_mul,fourierWave,ha,one_mul]
    exact low_project (by unfold shape;nlinarith) (by unfold shape;nlinarith [hz.1,hz.2])
      p.shift_lo (p.shift_zero ha (by linarith)) p.kp h
  · right
    rw [max_eq_right h.le]
    intro z hz
    rw [fourierWave,ha,one_mul]
    exact p.im_bound_A ha h (by unfold shape;nlinarith) (by unfold shape;nlinarith [hz.1,hz.2])

theorem model_bound_B (hb : b = 1) : mainB k ≤ max 1 k/t*‖mean (model n x r y)‖ := by
  apply project_from_wave p.ht p.hn' x p.hr y (by positivity)
  have h : 1 ≤ k := by nlinarith [p.kp,(p.kSparse hb).1]
  rw [←p.ha,←p.hb,←p.hk,max_eq_right h]
  right
  intro z hz
  apply p.im_bound_B hb (by have := p.ap;unfold shape;positivity)
  exact mul_le_of_le_one_right p.ap.le (by unfold shape;nlinarith [hz.1,hz.2])
end WaveParams

def MomentCertificate : Prop :=
  ∀ n : ℕ, ∀ x r y t a b k : ℝ, WaveParams n x r y t a b k →
    let e := max 1 k/t*meanReal (mainError n x r y)+0.001
    (a = 1 → e < mainA k) ∧ (b = 1 → e < mainB k)

theorem main_certificate (hm : MomentCertificate) : MainCertificate := by
  intro n hn x r y hxy hu hr hnr hy hy'
  obtain ⟨t,a,b,k,p⟩ := obtain_wave hn hxy hu hr hnr hy hy'
  refine ⟨max 1 k/t,div_pos (by positivity) p.ht,p.scale,
    ((model_cont p.hn' x r y).comp continuous_sin).intervalIntegrable _ _,
    ((mainError_cont n x r y).comp continuous_sin).intervalIntegrable _ _,?_⟩
  obtain ⟨h₁,h₂⟩ := hm _ _ _ _ _ _ _ _ p
  rcases p.caseAB with h|h
  · exact (h₁ h).trans_le (p.model_bound_A h)
  · exact (h₂ h).trans_le (p.model_bound_B h)

theorem from_moment_certificate (small : ∀ n, 1 ≤ n → n ≤ 512 → Pair n)
    (hm : MomentCertificate) : Problem :=
  from_main_certificate small (main_certificate hm)
#print axioms from_moment_certificate
#print axioms WaveParams.model_bound_A
#print axioms WaveParams.model_bound_B
end
end BorosMoll
