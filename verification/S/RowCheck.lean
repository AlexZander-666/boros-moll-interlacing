import EvalCheck

namespace BorosMoll.Fast
noncomputable section

structure Data where
  n : ℕ
  a : List ℕ
  c : List ℕ
  lo : List ℕ
  hi : List ℕ

def bounds (r : Data) : Bool :=
  checkAll (fun i => decide (0 < val r.lo i ∧ val r.lo i < val r.hi i ∧
    val r.hi i < 2^53 ∧ (i+1 < r.n → val r.hi i < val r.lo (i+1)))) r.n

def test (r : Data) (i : ℕ) : Bool :=
  decide (signAt r.c (val r.lo i) * signAt r.c (val r.hi i) < 0)

theorem check_join {p : ℕ → Bool} {k m : ℕ} (h : checkAll p k = true)
    (t : checkAll (fun i => p (k+i)) m = true) : checkAll p (k+m) = true := by
  induction m with
  | zero => exact h
  | succ m ih =>
    rw [checkAll, Bool.and_eq_true] at t
    rw [← Nat.add_assoc, checkAll, Bool.and_eq_true]
    exact ⟨t.1,ih t.2⟩

structure Passed (r : Data) : Prop where
  weights : rawCheck r.n r.a = true
  deltas : deltaCheck r.n r.a r.c = true
  intervals : bounds r = true
  signs : checkAll (test r) r.n = true

theorem bound_ok {r : Data} (h : bounds r = true) (i : ℕ) (hi : i < r.n) :
    0 < val r.lo i ∧ val r.lo i < val r.hi i ∧
    val r.hi i < 2^53 ∧ (i+1 < r.n → val r.hi i < val r.lo (i+1)) :=
  decide_eq_true_eq.mp (of_check h i hi)

theorem separated {r : Data} (h : bounds r = true) (i j : ℕ)
    (hij : i < j) (hj : j < r.n) : val r.hi i < val r.lo j := by
  induction j with
  | zero => omega
  | succ j ih =>
    have z := bound_ok h j (by omega)
    by_cases e : i = j
    · rw [e]; exact z.2.2.2 hj
    exact (ih (by omega) (by omega)).trans (z.2.1.trans (z.2.2.2 hj))

def certificate (r : Data) (h : Passed r) : Certificate r.n where
  lo i := (val r.lo i:ℤ)-Q
  hi i := (val r.hi i:ℤ)-Q
  width i := by
    have := (bound_ok h.intervals _ i.isLt).2.1
    omega
  low i := by
    have := (bound_ok h.intervals _ i.isLt).1
    omega
  high i := by
    have := (bound_ok h.intervals _ i.isLt).2.2.1
    unfold Q
    norm_num at *
    omega
  order i j hij := by
    have := separated h.intervals _ _ hij j.isLt
    omega
  signs i := by
    have e := bound_ok h.intervals _ i.isLt
    rw [← signAt_ok h.weights h.deltas (e.2.1.trans e.2.2.1),
        ← signAt_ok h.weights h.deltas e.2.2.1]
    exact decide_eq_true_eq.mp (of_check h.signs _ i.isLt)

def crossed (r s : Data) : Bool :=
  checkAll (fun i => decide (val s.hi i < val r.lo i ∧ val r.hi i < val s.lo (i+1))) r.n

theorem checked_pair {r s : Data} (h : Passed r) (k : Passed s) (pos : 0 < r.n)
    (next : s.n = r.n+1) (cross : crossed r s = true) : Pair r.n := by
  cases r with | mk n a c l u =>
    cases s with | mk m b d j v =>
      change m = n+1 at next
      subst m
      apply certificate_pair pos (certificate _ h) (certificate _ k)
      intro i
      have e := decide_eq_true_eq.mp (of_check cross i i.isLt)
      dsimp only [certificate,Fin.val_castSucc,Fin.val_succ]
      dsimp only at e
      omega

#print axioms checked_pair
end
end BorosMoll.Fast
