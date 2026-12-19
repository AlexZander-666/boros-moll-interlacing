import Projection

namespace BorosMoll
open Real Set MeasureTheory
noncomputable section

structure WaveParams (n : ℕ) (x r y t a b k : ℝ) : Prop where
  hn : 513 ≤ n
  hxy : x = 1-2*y
  hu : x^2+r^2=1
  hr : 0 < r
  hnr : 1.99 < n*r
  hy : 0 ≤ y
  hy' : y ≤ 1/4
  ht : 0 < t
  ha : a = n*t^2
  hb : b = 2*n*y*t
  hk : k = freq n*r*t
  ha' : a ≤ 1
  hb' : b ≤ 1
  caseAB : a = 1 ∨ b = 1

lemma obtain_wave {n : ℕ} {x r y : ℝ} (hn : 513 ≤ n) (hxy : x = 1-2*y)
    (hu : x^2+r^2 = 1) (hr : 0 < r) (hnr : 1.99 < n*r) (hy : 0 ≤ y) (hy' : y ≤ 1/4) :
    ∃ t a b k, WaveParams n x r y t a b k := by
  have hn' : 0 < n := by omega
  let m := max √(n:ℝ) (2*n*y)
  have hm : 0 < m := lt_max_of_lt_left (by positivity)
  refine ⟨1/m,_,_,_,hn,hxy,hu,hr,hnr,hy,hy',by positivity,rfl,rfl,rfl,?_,?_,?_⟩
  · rw [div_pow,one_pow,←div_eq_mul_one_div,div_le_iff₀ (by positivity),one_mul]
    exact (sq_sqrt (by positivity : 0 ≤ (n:ℝ))).symm.le.trans
      (pow_le_pow_left₀ (by positivity) (le_max_left _ _) 2)
  · rw [←div_eq_mul_one_div,div_le_iff₀ hm,one_mul]
    exact le_max_right _ _
  · rcases le_total (2*n*y) √(n:ℝ) with h|h
    · left
      rw [div_pow,one_pow,←div_eq_mul_one_div,div_eq_iff (by positivity),one_mul]
      unfold m
      rw [max_eq_left h,sq_sqrt (by positivity)]
    · right
      rw [←div_eq_mul_one_div,div_eq_iff hm.ne',one_mul]
      exact (max_eq_right h).symm

namespace WaveParams
variable {n : ℕ} {x r y t a b k : ℝ} (p : WaveParams n x r y t a b k)
include p

lemma hn' : 0 < n := lt_of_lt_of_le (by norm_num) p.hn
lemma hN : 513 ≤ (n:ℝ) := by exact_mod_cast p.hn
lemma ap : 0 < a := by rw [p.ha];exact mul_pos (by exact_mod_cast p.hn') (pow_pos p.ht _)
lemma bp : 0 ≤ b := by rw [p.hb];exact mul_nonneg (mul_nonneg (by positivity) p.hy) p.ht.le
lemma kp : 0 < k := by rw [p.hk];exact mul_pos (mul_pos (freq_pos p.hn') p.hr) p.ht

lemma tSq : 513*t^2 ≤ a := p.ha ▸ mul_le_mul_of_nonneg_right p.hN (sq_nonneg _)
lemma tMax : t ≤ 0.0442 := by nlinarith [p.tSq,p.ha']

lemma scale : max 1 k / t ≤ 2*n := by
  rw [div_le_iff₀ p.ht,max_le_iff]
  constructor
  · rcases p.caseAB with h|h
    · nlinarith [p.ha,p.tMax,p.ht,mul_nonneg (by positivity : 0 ≤ (n:ℝ))
        (show 0 ≤ t-t^2 by nlinarith [p.tMax,p.ht])]
    · nlinarith [p.hb,mul_le_mul_of_nonneg_left p.hy' (by have := p.ht;positivity : 0 ≤ (n:ℝ)*t)]
  · rw [p.hk]
    apply mul_le_mul_of_nonneg_right _ p.ht.le
    have h : r ≤ 1 := by nlinarith [p.hu]
    exact (mul_le_of_le_one_right (freq_pos p.hn').le h).trans (by linarith [(freq_upper p.hn).1,p.hN])

lemma kId : k^2*t = 2*a*b*(1-y)*(1+3/(n:ℝ)) := by
  have h := p.hn'
  have he : r^2 = 4*y*(1-y) := by
    have hh := p.hu
    rw [p.hxy] at hh
    nlinarith
  rw [p.hk,mul_pow,mul_pow,freq_sq,he,p.ha,p.hb]
  field_simp
  ring

lemma kMax : k^2*t ≤ 2.012*a*b := by
  have h := p.hn'
  have hu : 1+3/(n:ℝ) ≤ 1.006 := by
    have hm : 3/(n:ℝ) ≤ 0.006 := (div_le_iff₀ (by positivity)).mpr (by linarith [p.hN])
    linarith
  rw [p.kId]
  calc
    _ ≤ 2*a*b*1*1.006 := mul_le_mul
      (mul_le_mul_of_nonneg_left (by linarith [p.hy]) (by have := p.ap;have := p.bp; positivity))
      hu (by positivity) (by have := p.ap;have := p.bp;positivity)
    _ = _ := by ring

lemma yId : b*t = 2*a*y := by rw [p.hb,p.ha];ring

lemma kMin (ha : a = 1) : 1.955*b ≤ k^2*t := by
  have hy : y ≤ 0.0221 := by
    have h := p.yId
    rw [ha] at h
    nlinarith [p.hb',p.tMax,p.ht]
  have h : 1 ≤ 1+3/(n:ℝ) := by simpa using (by positivity : 0 ≤ 3/(n:ℝ))
  rw [p.kId,ha]
  apply le_trans _ (mul_le_mul_of_nonneg_left h (mul_nonneg (by have := p.bp;positivity) (by linarith)))
  nlinarith [p.bp]

lemma kSparse (hb : b = 1) : 3 ≤ k^2 ∧ 2052*a ≤ (1+k^2)^2 := by
  have hy : 0 < y := lt_of_le_of_ne p.hy (by intro h;have he:=p.hb;rw [←h] at he;nlinarith)
  have he : k^2*y = (1-y)*(1+3/(n:ℝ)) := by
    apply mul_right_cancel₀ p.ht.ne'
    rw [mul_assoc,mul_comm y,←mul_assoc,kId p,hb]
    have hu := p.yId
    rw [hb,one_mul] at hu
    rw [hu];ring
  have hl : 1 ≤ (1+k^2)*y := by
    have hh : 0 ≤ (1-y)*(3/(n:ℝ)) := mul_nonneg (by linarith [p.hy']) (by positivity)
    nlinarith
  constructor
  · nlinarith [p.hy',sq_nonneg k]
  · have hs : 2052*a*y^2 ≤ 1 := by
      have h := p.yId
      rw [hb,one_mul] at h
      have h' := p.tSq
      rw [h] at h'
      apply le_of_mul_le_mul_left _ p.ap
      nlinarith
    apply le_of_mul_le_mul_right _ (pow_pos hy 2)
    nlinarith [pow_le_pow_left₀ (by norm_num) hl 2]
end WaveParams
#print axioms WaveParams.kSparse
end
end BorosMoll
