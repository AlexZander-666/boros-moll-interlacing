import LowFreq

namespace BorosMoll
open Real Set MeasureTheory
noncomputable section

lemma exp_upper_eighth {x l t : ℝ} (hl : 0 ≤ l) (hx : l ≤ x)
    (ht : 0 ≤ t) (hm : 1 ≤ t*(l/8+1)^8) : exp (-x) ≤ t := by
  rw [exp_neg,←one_div,div_le_iff₀ (exp_pos _)]
  refine hm.trans (mul_le_mul_of_nonneg_left ?_ ht)
  have h := pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp (l/8)) 8
  rw [←Real.exp_nat_mul] at h
  exact h.trans (Real.exp_le_exp.mpr (by push_cast; linarith))

lemma damp_max (t : ℝ) : t*exp (-t) ≤ 0.37 := by
  have h : t ≤ exp (t-1) := by linarith [Real.add_one_le_exp (t-1)]
  refine (mul_le_mul_of_nonneg_right h (exp_pos (-t)).le).trans ?_
  rw [←exp_add,show t-1 + -t = -1 by ring,exp_neg,←one_div,div_le_iff₀ (exp_pos _)]
  linarith [Real.exp_one_gt_d9]

def lossTerm (c b k : ℝ) := k*exp (-damping c k)*sin (turn c b k)*halfMass c b

lemma medium_loss {c b k d : ℝ} (hc : 0.5 ≤ c) (hb : -0.111 ≤ b)
    (hk : 0 < k) (hk' : k ≤ 4) (hd : 0 ≤ d) (hd' : b ≤ d) :
    lossTerm c b k ≤ d*0.37*2.51 := by
  have h : 0 < c := by linarith
  unfold lossTerm turn
  rcases le_total b 0 with he|he
  · have hs : sin (k*b/(2*c)) ≤ 0 := by
      apply sin_nonpos_of_nonpos_of_neg_pi_le
      · exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hk.le he) (by positivity)
      · rw [le_div_iff₀ (by positivity)]
        nlinarith [Real.pi_gt_d2]
    have hp : 0 ≤ halfMass c b := integral_nonneg (fun _ => (exp_pos _).le)
    exact le_trans (mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (by positivity) hs) hp) (by positivity)
  · obtain ⟨hp,ht⟩ := tilted_bounds h he
    have hs : √(π/c) ≤ 2.51 := by
      rw [sqrt_le_iff]
      exact ⟨by norm_num,(div_le_iff₀ h).mpr (by linarith [Real.pi_lt_d2])⟩
    apply le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (sin_le (show 0 ≤ k*b/(2*c) by positivity)) (by positivity)) hp)
    apply le_trans (mul_le_mul_of_nonneg_left ht (by positivity))
    rw [show k * exp (-damping c k) * (k*b/(2*c)) * (√(π/c)/2) =
      b*(damping c k * exp (-damping c k))*√(π/c) by unfold damping;ring]
    apply mul_le_mul _ hs (by positivity) (by positivity)
    exact mul_le_mul hd' (damp_max _) (by unfold damping;positivity) hd

lemma medium_general {c b k d e l h j : ℝ} (hc : 0.5 ≤ c) (hc' : c ≤ 1)
    (hb : -0.111 ≤ b) (hk : 1 ≤ k) (hk' : k ≤ 4) (hd : 0 ≤ d) (hd' : b ≤ d)
    (hd₂ : d ≤ 0.26) (hb₂ : |b| ≤ h*k) (hl : 0 ≤ l) (hl' : 2*l ≤ k^2)
    (he : 0 ≤ e) (hx : 1 ≤ e*(l/8+1)^8) (hj : j ≤ 1-e-h^2-d*0.37*2.51) :
    j ≤ k*(fourier c b k).im := by
  have cp : 0 < c := by linarith
  have kp : 0 < k := by linarith
  have hr : |b/k| * (2*damping c k) ≤ π/2 := by
    rw [abs_div,abs_of_pos kp,damping]
    field_simp
    have hm : |b| ≤ 0.26 := abs_le.mpr ⟨by linarith,by linarith⟩
    nlinarith [Real.pi_gt_d2]
  have hl₂ : l ≤ 2*damping c k := by
    unfold damping; field_simp; nlinarith
  have hb₃ : (b/k)^2 ≤ h^2 := sq_le_sq.mpr (by
    rw [abs_div,abs_of_pos kp];exact ((div_le_iff₀ kp).mpr hb₂).trans (le_abs_self _))
  have he₂ := exp_upper_eighth hl hl₂ he hx
  have hr₂ := rad_medium cp hr
  have ht := medium_loss hc hb kp hk' hd hd'
  rw [fourier_sine cp kp]
  unfold lossTerm at ht
  unfold radInt at hr₂
  linarith

theorem medium_one {c b k : ℝ} (hc : 0.5 ≤ c) (hc' : c ≤ 1) (hb : -0.111 ≤ b)
    (hb' : b ≤ 0) (hk : 1 ≤ k) (hk' : k ≤ 1.5) :
    0.30 ≤ k*(fourier c b k).im := by
  apply medium_general (e:=0.62) (l:=0.5) (h:=0.12) hc hc' hb hk (by linarith) le_rfl hb'
  all_goals first | norm_num; done | rw [abs_le]; constructor <;> linarith | nlinarith

theorem medium_two {c b k : ℝ} (hc : 0.5 ≤ c) (hc' : c ≤ 1) (hb : -0.111 ≤ b)
    (hb' : b ≤ 0) (hk : 1.5 ≤ k) (hk' : k ≤ 2) :
    0.4 ≤ k*(fourier c b k).im := by
  apply medium_general (e:=0.4) (l:=1.125) (h:=0.12) hc hc' hb (by linarith) (by linarith) le_rfl hb'
  all_goals first | norm_num; done | rw [abs_le]; constructor <;> linarith | nlinarith

theorem medium_three {c b k : ℝ} (hc : 0.5 ≤ c) (hc' : c ≤ 1) (hb : -0.111 ≤ b)
    (hb' : b ≤ 0.095) (hk : 2 ≤ k) (hk' : k ≤ 3) :
    0.56 ≤ k*(fourier c b k).im := by
  apply medium_general (e:=0.2) (l:=2) (h:=0.12) hc hc' hb (by linarith) (by linarith) (by norm_num) hb'
  all_goals first | norm_num; done | rw [abs_le]; constructor <;> linarith | nlinarith

theorem medium_four {c b k : ℝ} (hc : 0.5 ≤ c) (hc' : c ≤ 1) (hb : -0.111 ≤ b)
    (hb' : b ≤ 0.26) (hk : 3 ≤ k) (hk' : k ≤ 4) :
    0.69 ≤ k*(fourier c b k).im := by
  apply medium_general (e:=0.03) (l:=4.5) (h:=0.10) hc hc' hb (by linarith) hk' (by norm_num) hb'
  all_goals first | norm_num; done | rw [abs_le]; constructor <;> linarith | nlinarith

#print axioms medium_four
end
end BorosMoll
