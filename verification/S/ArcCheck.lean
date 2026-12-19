import Band

namespace BorosMoll.Dual
open Real Set MeasureTheory intervalIntegral
noncomputable section

def coeffCheck (e : Band) (z : Arc) (C : Cell) : Bool :=
  let t : ℤ := e.t
  let s : ℤ := e.s
  let p : ℤ := e.p
  let m : ℤ := e.m
  let a : ℤ := e.a
  let b : ℤ := e.b
  let y : ℤ := e.y
  let w : ℤ := z.hi
  decide ((3500*D+3000*y)*s+1007*m*b ≤ 1000*D*C.q₁) &&
  decide (2000*s*(D+w)*t+1007*m*a*(D+w)+2080*w*(4*s*t+p*D)
            +4*s*((595*D+810*y)*b+1250*t*D) ≤ 2000*D^2*C.q₂) &&
  decide (208*w*t*(1000*D*(2*s*t+p*D)+1007*b*(2*m*t+s*D)) ≤ 200000*D^4*C.q₃) &&
  decide (3*208*w*t*(D+w)*(1000*t*(2*s*t+p*D)+1007*a*(2*m*t+s*D))
            +200000*s*a*t*(D+w)*D^2 ≤ 1200000*D^5*C.q₄)

set_option maxHeartbeats 1000000 in
lemma coeffCheck_ok {e : Band} {z : Arc} {C : Cell} (hh : coeffCheck e z C = true)
    {u : ℝ} (hu : 0 ≤ u) : target e z u ≤ qpoly C u := by
  simp only [coeffCheck,Bool.and_eq_true,decide_eq_true_eq] at hh
  obtain ⟨⟨⟨h₁,h₂⟩,h₃⟩,h₄⟩ := hh
  have h₁' : q₁ (val e.s) (val e.m) (val e.b) (val e.y) ≤ val C.q₁ := by
    have h := (Int.cast_le (R:=ℝ)).mpr h₁
    unfold q₁ val D
    unfold D at h
    push_cast at *
    linarith only [h]
  have h₂' : q₂ (val e.t) (val e.s) (val e.p) (val e.m) (val e.b)
      (shape2 (val z.hi)) (val e.a*shape2 (val z.hi)) (val e.y) (val z.hi) ≤ val C.q₂ := by
    have h := (Int.cast_le (R:=ℝ)).mpr h₂
    unfold q₂ shape2 val D
    unfold D at h
    push_cast at *
    linarith only [h]
  have h₃' : q₃ (val e.t) (val e.s) (val e.p) (val e.m) (val e.b)
      (val z.hi) ≤ val C.q₃ := by
    have h := (Int.cast_le (R:=ℝ)).mpr h₃
    unfold q₃ val D
    unfold D at h
    push_cast at *
    linarith only [h]
  have h₄' : q₄ (val e.t) (val e.s) (val e.p) (val e.m)
      (shape2 (val z.hi)) (val e.a*shape2 (val z.hi)) (val z.hi) ≤ val C.q₄ := by
    have h := (Int.cast_le (R:=ℝ)).mpr h₄
    unfold q₄ shape2 val D
    unfold D at h
    push_cast at *
    linarith only [h]
  unfold val at h₁' h₂' h₃' h₄'
  unfold target combined qpoly poly val
  gcongr

def arcCheck (e : Band) (z : Arc) (C : Cell) : Bool :=
  check C && expCheck e z C && coeffCheck e z C

theorem arcCheck_ok {n : ℕ} {x r y t a b k : ℝ} (h : WaveParams n x r y t a b k)
    {e : Band} {z : Arc} {w : ℝ} (he : Covers e a b t k y)
    (hz : val z.lo ≤ w^2) (hz' : w^2 ≤ val z.hi)
    {C : Cell} (hc : arcCheck e z C = true) :
    max 1 k/t*mainError n x r y w ≤ C.a/P := by
  simp only [arcCheck,Bool.and_eq_true] at hc
  obtain ⟨⟨h₁,h₂⟩,h₃⟩ := hc
  apply one_cell h (by positivity) h₁ _ (fun u hu =>
    (combine_mono h he hz' hu).trans (coeffCheck_ok h₃ hu))
  have h₀ : val e.a₀*shape2 (val z.lo) ≤ a*shape w := by
    exact mul_le_mul he.alo (by unfold shape2 shape;linarith) (by
      have := val_nn z.lo;unfold shape2;positivity) h.ap.le
  have ht := he.thi
  have hb := he.blo
  rcases expCheck_ok h₂ with ⟨hg,hl⟩|⟨hg,hl⟩
  · right;constructor <;> linarith
  · left
    have hm := mul_le_mul he.bhi ht h.ht.le (val_nn _)
    constructor <;> linarith

#print axioms arcCheck_ok
end
end BorosMoll.Dual
