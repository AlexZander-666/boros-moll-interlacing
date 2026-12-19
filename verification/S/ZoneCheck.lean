import Zones

namespace BorosMoll.Dual
open Real Set MeasureTheory intervalIntegral
noncomputable section

def base : ℕ := 1000000000
def mark (i : ℕ) : ℝ := val (i*10000000)

structure Tile where
  t : ℕ
  s : ℕ
  p : ℕ
  m : ℕ
  y : ℕ
  cs : List Cell

def indexed (v : Zone) (i : ℕ) (w : Tile) : Band :=
  if v.first then ⟨base,base,i*10000000,(i+1)*10000000,w.t,w.s,w.p,w.m,w.y⟩
  else ⟨i*10000000,(i+1)*10000000,base,base,w.t,w.s,w.p,w.m,w.y⟩

def timeCheck (v : Zone) (e : Band) : Bool :=
  decide (base*e.a ≤ 513*e.t^2) ||
  (decide (0 < v.lo) && decide (2012*base*e.a*e.b ≤ 1000*v.lo^2*e.t))

def yCheck (v : Zone) (e : Band) : Bool :=
  if v.first then decide (e.b^2 ≤ 2052*e.y^2)
  else decide (base ≤ 4*e.y) || decide (base^3 ≤ 2052*e.a₀*e.y^2)

def lowCheck (v : Zone) (e : Band) : Bool :=
  decide (v.hi ≠ 0) && decide (v.hi ≤ base) && decide (e.t ≤ e.s) &&
  decide (v.hi*e.t ≤ e.p*base) &&
  (decide (510000000 ≤ e.m) || (decide (0 < v.lo) && decide (e.t*base ≤ e.m*v.lo)))

def highCheck (v : Zone) (e : Band) : Bool :=
  decide (base ≤ v.lo) && decide (e.p*e.t ≤ e.s^2) &&
  (decide (2012*e.a*e.b ≤ 1000*e.p*base) ||
    (decide (v.hi ≠ 0) && decide (v.hi^2*e.t ≤ e.p*base^2))) &&
  decide (e.t ≤ e.m)

def geoCheck (v : Zone) (e : Band) : Bool :=
  timeCheck v e && yCheck v e && (lowCheck v e || highCheck v e)

lemma val_base : val base = 1 := by norm_num [val,D,base]
lemma val_mono {i j : ℕ} (h : i ≤ j) : val i ≤ val j := by
  unfold val D
  gcongr
lemma val_pos {i : ℕ} (h : 0 < i) : 0 < val i := by unfold val D; positivity

variable {n : ℕ} {x r y t a b k : ℝ} (p : WaveParams n x r y t a b k)
  {v : Zone} (h : Inside v a b k) {e : Band}
include p h

lemma checkTime (ha : a ≤ val e.a) (hb : b ≤ val e.b) (hh : timeCheck v e = true) :
    t ≤ val e.t := by
  simp only [timeCheck,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at hh
  apply t_bound p h ha hb (val_nn _)
  rcases hh with h₁|⟨h₂,h₃⟩
  · left
    have hl := (Nat.cast_le (α:=ℝ)).mpr h₁
    unfold base at hl
    unfold val D;push_cast at *
    linarith only [hl]
  · right;refine ⟨val_pos h₂,?_⟩
    have hl := (Nat.cast_le (α:=ℝ)).mpr h₃
    unfold base at hl
    unfold val D;push_cast at *
    linarith only [hl]

lemma checkY (ha : val e.a₀ ≤ a) (hb : b ≤ val e.b) (hh : yCheck v e = true) :
    y ≤ val e.y := by
  have he := h.eq
  unfold yCheck at hh
  unfold axisFixed at he
  split at hh
  · rename_i hn
    rw [if_pos hn] at he
    have hl := (Nat.cast_le (α:=ℝ)).mpr (decide_eq_true_eq.mp hh)
    have h₁ := y_sq_A p he
    have h₂ := pow_le_pow_left₀ p.bp hb 2
    apply le_of_sq_le_sq _ (val_nn _)
    unfold val D at h₂ ⊢;push_cast at *
    linarith only [hl,h₁,h₂]
  · rename_i hn
    rw [if_neg hn] at he
    simp only [Bool.or_eq_true,decide_eq_true_eq] at hh
    rcases hh with h₁|h₂
    · have hl := (Nat.cast_le (α:=ℝ)).mpr h₁
      unfold base at hl
      unfold val D;push_cast at *
      linarith [p.hy']
    · have hl := (Nat.cast_le (α:=ℝ)).mpr h₂
      have h₃ : 1 ≤ 2052*val e.a₀*(val e.y)^2 := by
        unfold base at hl;unfold val D;push_cast at *
        linarith only [hl]
      apply le_of_sq_le_sq _ (val_nn _)
      apply le_of_mul_le_mul_left _ (mul_pos (by norm_num : (0:ℝ)<2052) p.ap)
      exact (y_sq_B p he).trans (h₃.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left ha (by norm_num)) (sq_nonneg _)))

lemma checkLow (ht : t ≤ val e.t) (hh : lowCheck v e = true) :
    max 1 k*t ≤ val e.s ∧ max 1 k*k*t ≤ val e.p ∧ max 1 k*t/k ≤ val e.m := by
  simp only [lowCheck,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at hh
  obtain ⟨⟨⟨⟨hi,h₁⟩,h₂⟩,h₃⟩,h₄⟩ := hh
  apply spm_low p h ht hi ((val_mono h₁).trans val_base.le) (val_mono h₂)
  · have hl := (Nat.cast_le (α:=ℝ)).mpr h₃
    unfold base at hl;unfold val D;push_cast at *
    linarith only [hl]
  · rcases h₄ with hm|⟨hl,hm⟩
    · left; exact le_trans (by norm_num [val,D]) (val_mono hm)
    · right;refine ⟨val_pos hl,?_⟩
      have hw := (Nat.cast_le (α:=ℝ)).mpr hm
      unfold base at hw;unfold val D;push_cast at *
      linarith only [hw]

lemma checkHigh (ha : a ≤ val e.a) (hb : b ≤ val e.b) (ht : t ≤ val e.t)
    (hh : highCheck v e = true) :
    max 1 k*t ≤ val e.s ∧ max 1 k*k*t ≤ val e.p ∧ max 1 k*t/k ≤ val e.m := by
  simp only [highCheck,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at hh
  obtain ⟨⟨⟨h₁,h₂⟩,h₃⟩,h₄⟩ := hh
  apply spm_high p h ha hb ht (val_base.symm.le.trans (val_mono h₁)) (val_nn _) _ _ (val_mono h₄)
  · have hl := (Nat.cast_le (α:=ℝ)).mpr h₂
    unfold val D;push_cast at *
    linarith only [hl]
  · rcases h₃ with hm|⟨hl,hm⟩
    · left
      have hw := (Nat.cast_le (α:=ℝ)).mpr hm
      unfold base at hw;unfold val D;push_cast at *
      linarith only [hw]
    · right;refine ⟨hl,?_⟩
      have hw := (Nat.cast_le (α:=ℝ)).mpr hm
      unfold base at hw;unfold val D;push_cast at *
      linarith only [hw]

lemma geo_ok {i : ℕ} {w : Tile}
    (hu : mark i ≤ param v a b) (hu' : param v a b ≤ mark (i+1))
    (hg : geoCheck v (indexed v i w) = true) :
    Covers (indexed v i w) a b t k y := by
  let e := indexed v i w
  have hb : val e.a₀ ≤ a ∧ a ≤ val e.a ∧ val e.b₀ ≤ b ∧ b ≤ val e.b := by
    have he := h.eq
    cases hv : v.first <;> simp [e,indexed,param,axisFixed,hv,val_base,mark] at he hu hu' ⊢ <;>
      simp [he,hu,hu']
  obtain ⟨ha,ha',hb,hb'⟩ := hb
  simp only [geoCheck,Bool.or_eq_true,Bool.and_eq_true] at hg
  have ht := checkTime p h ha' hb' hg.1.1
  have hy := checkY p h ha hb' hg.1.2
  have hs := hg.2.elim (checkLow p h ht) (checkHigh p h ha' hb' ht)
  exact ⟨ha,ha',hb,hb',ht,hs.1,hs.2.1,hs.2.2,hy⟩
#print axioms geo_ok
end
end BorosMoll.Dual
