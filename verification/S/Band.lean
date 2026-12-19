import Exponent

namespace BorosMoll.Dual
open Real Set MeasureTheory intervalIntegral
noncomputable section

structure Band where
  a₀ : ℕ
  a : ℕ
  b₀ : ℕ
  b : ℕ
  t : ℕ
  s : ℕ
  p : ℕ
  m : ℕ
  y : ℕ

structure Arc where
  lo : ℕ
  hi : ℕ

def val (m : ℕ) : ℝ := (m:ℝ)/D
lemma val_nn (m : ℕ) : 0 ≤ val m := by unfold val D; positivity

structure Covers (e : Band) (a b t k y : ℝ) : Prop where
  alo : val e.a₀ ≤ a
  ahi : a ≤ val e.a
  blo : val e.b₀ ≤ b
  bhi : b ≤ val e.b
  thi : t ≤ val e.t
  shi : max 1 k*t ≤ val e.s
  phi : max 1 k*k*t ≤ val e.p
  mhi : max 1 k*t/k ≤ val e.m
  yhi : y ≤ val e.y

def shape2 (w : ℝ) := (1+w)/2
def target (e : Band) (z : Arc) (u : ℝ) : ℝ :=
  combined (val e.t) (val e.s) (val e.p) (val e.m) (val e.b)
    (shape2 (val z.hi)) (val e.a*shape2 (val z.hi)) (val e.y) (val z.hi) u

lemma combine_mono {n : ℕ} {x r y t a b k : ℝ} (h : WaveParams n x r y t a b k)
    {e : Band} {z : Arc} {w : ℝ} (he : Covers e a b t k y) (hz : w^2 ≤ val z.hi)
    {u : ℝ} (hu : 0 ≤ u) :
    combined t (max 1 k*t) (max 1 k*k*t) (max 1 k*t/k) b (shape w) (a*shape w) y (w^2) u ≤
      target e z u := by
  obtain ⟨_,ha',_,hb',ht',hs',hp',hm',hy'⟩ := he
  have ha := h.ap
  have hb := h.bp
  have ht := h.ht
  have hk := h.kp
  have hy := h.hy
  have hl := val_nn z.hi
  have ho := val_nn e.s
  have h₁ := val_nn e.a
  have h₂ := val_nn e.b
  have h₃ := val_nn e.t
  have h₄ := val_nn e.p
  have h₅ := val_nn e.m
  have h₆ := val_nn e.y
  have hA : shape w ≤ shape2 (val z.hi) := by unfold shape shape2;linarith
  have hA' : 0 ≤ shape w := by unfold shape;positivity
  have hA'' : 0 ≤ shape2 (val z.hi) := by unfold shape2;positivity
  have hs (v : ℝ) : 1-0.405*(1-2*v) = 0.595+0.81*v := by ring
  unfold target combined poly q₁ q₂ q₃ q₄
  simp_rw [hs]
  gcongr

def expCheck (e : Band) (z : Arc) (C : Cell) : Bool :=
  (decide (100*C.g*D+100*(e.b:ℤ)*e.t ≤ 49*(e.a₀:ℤ)*(D+z.lo)) &&
   decide (C.l+3*(e.t:ℤ) ≤ e.b₀)) ||
  (decide (100*C.g*D ≤ 49*(e.a₀:ℤ)*(D+z.lo)) &&
   decide (100*(C.l+3*(e.t:ℤ)) ≤ 68*(e.b₀:ℤ)))

lemma expCheck_ok {e : Band} {z : Arc} {C : Cell} (hh : expCheck e z C = true) :
    (C.g/D ≤ 0.98*(val e.a₀*shape2 (val z.lo)) ∧
       C.l/D+3*(val e.t) ≤ 0.68*val e.b₀) ∨
      (C.g/D + val e.b * val e.t ≤ 0.98*(val e.a₀*shape2 (val z.lo)) ∧
       C.l/D+3*(val e.t) ≤ val e.b₀) := by
  simp only [expCheck,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at hh
  rcases hh with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
  · right
    have h₁' := (Int.cast_le (R:=ℝ)).mpr h₁
    have h₂' := (Int.cast_le (R:=ℝ)).mpr h₂
    unfold shape2 val D at *
    push_cast at *
    constructor <;> linarith
  · left
    have h₁' := (Int.cast_le (R:=ℝ)).mpr h₁
    have h₂' := (Int.cast_le (R:=ℝ)).mpr h₂
    unfold shape2 val D at *
    push_cast at *
    constructor <;> linarith
end
end BorosMoll.Dual
