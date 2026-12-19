import ZoneCheck

namespace BorosMoll.Dual
open Real Set MeasureTheory intervalIntegral
noncomputable section

def tileCheck (v : Zone) (i : ℕ) (w : Tile) : Bool :=
  let e := indexed v i w
  geoCheck v e && matchesGrid e arcs w.cs &&
    decide (base*(total w.cs+40000000000) < 40000000000000*v.cap)

lemma tile_ok {v : Zone} {i : ℕ} {w : Tile} (ht : tileCheck v i w = true)
    {n : ℕ} {x r y t a b k : ℝ} (p : WaveParams n x r y t a b k)
    (h : Inside v a b k) (hl : mark i ≤ param v a b) (hu : param v a b ≤ mark (i+1)) :
    max 1 k/t*meanReal (mainError n x r y)+0.001 < val v.cap := by
  simp only [tileCheck,Bool.and_eq_true,decide_eq_true_eq] at ht
  have hg := geo_ok p h hl hu ht.1.1
  have hi := grid_mean arcs_good p hg ht.1.2
  have hb := (Nat.cast_lt (α:=ℝ)).mpr ht.2
  unfold val D
  unfold P at hi
  unfold base at hb
  push_cast at *
  linarith only [hi,hb]

def Block (v : Zone) (i j : ℕ) : Prop :=
  ∀ n : ℕ, ∀ x r y t a b k : ℝ, WaveParams n x r y t a b k → Inside v a b k →
    mark i < param v a b → param v a b ≤ mark j →
    max 1 k/t*meanReal (mainError n x r y)+0.001 < val v.cap

def blockCheck (v : Zone) : ℕ → List Tile → Bool
| _,[] => true
| i,w::ws => tileCheck v i w && blockCheck v (i+1) ws

theorem block_ok {v : Zone} {ws : List Tile} {i : ℕ} (hc : blockCheck v i ws = true) :
    Block v i (i+ws.length) := by
  intro n x r y t a b k p h
  induction ws generalizing i with
  | nil =>
    simp only [List.length_nil,Nat.add_zero]
    exact fun hl hu => False.elim (hl.not_ge hu)
  | cons w ws ih =>
    rw [blockCheck,Bool.and_eq_true] at hc
    intro hl hu
    rcases le_or_gt (param v a b) (mark (i+1)) with h₁|h₁
    · exact tile_ok hc.1 p h hl.le h₁
    · rw [List.length_cons,show i+(ws.length+1)=i+1+ws.length by omega] at hu
      exact ih hc.2 h₁ hu

theorem checked {v : Zone} {i j : ℕ} (ws : List Tile)
    (hc : blockCheck v i ws = true) (hj : i+ws.length=j) : Block v i j := hj ▸ block_ok hc

theorem join {v : Zone} {i j k : ℕ} (a : Block v i j) (b : Block v j k) : Block v i k := by
  intro n x r y t A B K p h hl hu
  rcases le_or_gt (param v A B) (mark j) with h₁|h₁
  · exact a _ _ _ _ _ _ _ _ p h hl h₁
  · exact b _ _ _ _ _ _ _ _ p h h₁ hu

def Done (v : Zone) (j : ℕ) : Prop :=
  1 ≤ mark j ∨ v.hi ≠ 0 ∧
    if v.first then val v.hi^4 < 513*(1.955*mark j)^2
    else (1+val v.hi^2)^2 < 2052*mark j

def Verified (v : Zone) : Prop :=
  ∀ n : ℕ, ∀ x r y t a b k : ℝ, WaveParams n x r y t a b k → Inside v a b k →
    max 1 k/t*meanReal (mainError n x r y)+0.001 < val v.cap

theorem finish {v : Zone} {j : ℕ} (hc : Block v 0 j) (hj : Done v j) : Verified v := by
  intro n x r y t a b k p h
  apply hc _ _ _ _ _ _ _ _ p h
  · rw [show mark 0 = 0 by norm_num [mark,val,D]]
    unfold param
    split
    · have hy : 0 < y := lt_of_le_of_ne p.hy (by
        intro hz
        have h₁ : x = 1 := by linarith [p.hxy]
        have h₂ := p.hu
        rw [h₁] at h₂
        nlinarith [p.hr])
      rw [p.hb]
      have := p.ht
      have := p.hn'
      positivity
    · exact p.ap
  · rcases hj with hm|⟨hi,hd⟩
    · exact (param_bounds p v).2.trans hm
    · have he := h.eq
      have hm : 0 ≤ mark j := val_nn _
      unfold axisFixed at he
      unfold param
      split at hd
      · rename_i h₁
        rw [if_pos h₁] at he ⊢
        have hh := discard_A p h he hi
        by_contra! hb
        exact hd.not_ge (le_trans (by gcongr) hh)
      · rename_i h₁
        rw [if_neg h₁] at he ⊢
        linarith [discard_B p h he hi]
#print axioms finish
#print axioms checked
end
end BorosMoll.Dual
