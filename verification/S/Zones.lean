import ArcData

namespace BorosMoll.Dual
open Real Set MeasureTheory intervalIntegral
noncomputable section

structure Zone where
  first : Bool
  lo : ℕ
  hi : ℕ
  cap : ℕ

def param (v : Zone) (a b : ℝ) := if v.first then b else a
def axisFixed (v : Zone) (a b : ℝ) := if v.first then a else b
structure Inside (v : Zone) (a b k : ℝ) : Prop where
  eq : axisFixed v a b = 1
  low : val v.lo ≤ k
  high : v.hi ≠ 0 → k ≤ val v.hi

variable {n : ℕ} {x r y t a b k : ℝ} (p : WaveParams n x r y t a b k)
include p

lemma param_bounds (v : Zone) : 0 ≤ param v a b ∧ param v a b ≤ 1 := by
  unfold param;split
  · exact ⟨p.bp,p.hb'⟩
  · exact ⟨p.ap.le,p.ha'⟩

lemma y_sq_A (h : a = 1) : 2052*y^2 ≤ b^2 := by
  have hm := p.yId
  rw [h] at hm
  have h₁ := mul_le_mul_of_nonneg_right (p.tSq.trans p.ha') (sq_nonneg b)
  linarith only [h₁,congrArg (fun z : ℝ => z^2) hm]

lemma y_sq_B (h : b = 1) : 2052*a*y^2 ≤ 1 := by
  have hm := p.yId
  rw [h,one_mul] at hm
  have hs := p.tSq
  rw [hm] at hs
  apply le_of_mul_le_mul_left _ p.ap
  linarith only [hs]

lemma m_small : t/k ≤ 0.51 := by
  rw [div_le_iff₀ p.kp,p.hk,←mul_assoc]
  have hl : (n:ℝ) ≤ freq n := by
    apply le_of_sq_le_sq _ (freq_pos p.hn').le
    rw [freq_sq];nlinarith
  have hh := mul_le_mul_of_nonneg_right hl p.hr.le
  have hh' : 1 ≤ 0.51*(freq n*r) := by linarith [p.hnr]
  simpa only [one_mul] using mul_le_mul_of_nonneg_right hh' p.ht.le

lemma t_bound {v : Zone} (h : Inside v a b k) {A B T : ℝ} (ha : a ≤ A) (hb : b ≤ B)
    (ht : 0 ≤ T) (hc : A ≤ 513*T^2 ∨ 0 < val v.lo ∧ 2.012*A*B ≤ val v.lo^2*T) :
    t ≤ T := by
  rcases hc with h₁|⟨h₁,h₂⟩
  · apply le_of_sq_le_sq _ ht
    linarith [p.tSq]
  · apply le_of_mul_le_mul_left _ (pow_pos h₁ 2)
    calc
      _ ≤ k^2*t := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h₁.le h.low 2) p.ht.le
      _ ≤ _ := p.kMax
      _ ≤ 2.012*A*B := mul_le_mul (mul_le_mul_of_nonneg_left ha (by norm_num))
        hb p.bp (mul_nonneg (by norm_num) (p.ap.le.trans ha))
      _ ≤ _ := h₂

lemma spm_low {v : Zone} (h : Inside v a b k) {T S J M : ℝ} (ht : t ≤ T)
    (hh : v.hi ≠ 0) (hh' : val v.hi ≤ 1) (hs : T ≤ S) (hj : val v.hi*T ≤ J)
    (hm : 0.51 ≤ M ∨ 0 < val v.lo ∧ T ≤ M*val v.lo) :
    max 1 k*t ≤ S ∧ max 1 k*k*t ≤ J ∧ max 1 k*t/k ≤ M := by
  have hu := h.high hh
  rw [max_eq_left (hu.trans hh'),one_mul,one_mul]
  refine ⟨ht.trans hs,(mul_le_mul hu ht p.ht.le (val_nn _)).trans hj,?_⟩
  rcases hm with h₁ | ⟨h₁,h₂⟩
  · exact (m_small p).trans h₁
  · have hm : 0 ≤ M := nonneg_of_mul_nonneg_left ((p.ht.le.trans ht).trans h₂) h₁
    rw [div_le_iff₀ p.kp]
    exact (ht.trans h₂).trans (mul_le_mul_of_nonneg_left h.low hm)

lemma spm_high {v : Zone} (h : Inside v a b k) {A B T S J M : ℝ} (ha : a ≤ A)
    (hb : b ≤ B) (ht : t ≤ T) (hl : 1 ≤ val v.lo) (hs : 0 ≤ S) (hs' : J*T ≤ S^2)
    (hj : 2.012*A*B ≤ J ∨ v.hi ≠ 0 ∧ val v.hi ^ 2 * T ≤ J) (hm : T ≤ M) :
    max 1 k*t ≤ S ∧ max 1 k*k*t ≤ J ∧ max 1 k*t/k ≤ M := by
  have hp : k^2*t ≤ J := by
    rcases hj with h₁|⟨h₁,h₂⟩
    · exact p.kMax.trans ((mul_le_mul (mul_le_mul_of_nonneg_left ha (by norm_num))
        hb p.bp (mul_nonneg (by norm_num) (p.ap.le.trans ha))).trans h₁)
    · exact (mul_le_mul (pow_le_pow_left₀ p.kp.le (h.high h₁) 2) ht p.ht.le (sq_nonneg _)).trans h₂
  rw [max_eq_right (hl.trans h.low),←sq,mul_div_cancel_left₀ _ p.kp.ne']
  refine ⟨le_of_sq_le_sq ?_ hs,hp,ht.trans hm⟩
  have hj' : 0 ≤ J := (mul_nonneg (sq_nonneg _) p.ht.le).trans hp
  have h₁ := mul_le_mul hp ht p.ht.le hj'
  linarith only [h₁,hs']

lemma discard_A {v : Zone} (h : Inside v a b k) (ha : a = 1) (hi : v.hi ≠ 0) :
    513*(1.955*b)^2 ≤ val v.hi ^ 4 := by
  have h₁ := pow_le_pow_left₀ (mul_nonneg (by norm_num) p.bp) (p.kMin ha) 2
  have h₂ := mul_le_mul_of_nonneg_left (p.tSq.trans p.ha') (pow_nonneg p.kp.le 4)
  have h₃ := pow_le_pow_left₀ p.kp.le (h.high hi) 4
  linarith only [h₁,h₂,h₃]

lemma discard_B {v : Zone} (h : Inside v a b k) (hb : b = 1) (hi : v.hi ≠ 0) :
    2052*a ≤ (1+val v.hi^2)^2 := by
  apply (p.kSparse hb).2.trans
  have := p.kp
  have := h.high hi
  gcongr

#print axioms spm_high
end
end BorosMoll.Dual
