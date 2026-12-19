import RowCheck
namespace BorosMoll.Fast
noncomputable section

theorem all_of_check {p : ℕ → Bool} {m : ℕ} (h : ∀ i < m, p i = true) :
    checkAll p m = true := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [checkAll, Bool.and_eq_true]
    exact ⟨h m (by omega), ih (fun i hi => h i (by omega))⟩

def slide (p : ℕ → List ℕ → List ℕ → Bool) : ℕ → ℕ → List ℕ → List ℕ → Bool
  | 0, _, _, _ => true
  | m+1, k, a, b => p k a b && slide p m (k+1) a.tail b.tail

theorem slide_sound {p : ℕ → List ℕ → List ℕ → Bool} {m k : ℕ} {a b : List ℕ}
    (h : slide p m k a b = true) :
    ∀ i < m, p (k+i) (a.drop i) (b.drop i) = true := by
  induction m generalizing a b k with
  | zero => intro i hi; omega
  | succ m ih =>
    rw [slide, Bool.and_eq_true] at h
    intro i hi
    cases i with
    | zero => simpa using h.1
    | succ i =>
      have e := ih h.2 i (by omega)
      simpa [List.drop_drop, Nat.add_assoc, Nat.add_comm 1 i] using e

theorem at_drop (a : List ℕ) (i j : ℕ) : val (a.drop i) j = val a (i+j) := by
  simp [val]

def recurrence (n k : ℕ) (a _ : List ℕ) : Bool :=
  decide ((n-k)*(n+k+1)*val a 0 + (k+1)*(k+2)*val a 2 = (2*n+1)*(k+1)*val a 1)

def rawSlide (n : ℕ) (a : List ℕ) : Bool :=
  decide (val a (n+1) = 0) &&
  decide (val a n * fact n * fact n = 2^n * fact (2*n)) &&
  slide (recurrence n) n 0 a []

theorem rawSlide_ok {n : ℕ} {a : List ℕ} (t : rawSlide n a = true) : rawCheck n a = true := by
  rw [rawSlide,Bool.and_eq_true] at t
  rw [rawCheck,Bool.and_eq_true]
  refine ⟨t.1,all_of_check ?_⟩
  intro i hi
  simpa only [recurrence, zero_add, at_drop, add_zero] using slide_sound t.2 i hi

def differences (_ : ℕ) (a c : List ℕ) : Bool :=
  decide (val c 0 + val a 0 * val a 2 = val a 1 * val a 1)

def deltaSlide (n : ℕ) (a c : List ℕ) : Bool :=
  decide (c.length = n+1) && slide differences (n+1) 0 (0::a) c

theorem deltaSlide_ok {n : ℕ} {a c : List ℕ} (t : deltaSlide n a c = true) :
    deltaCheck n a c = true := by
  rw [deltaSlide,Bool.and_eq_true] at t
  rw [deltaCheck,Bool.and_eq_true]
  refine ⟨t.1,all_of_check ?_⟩
  intro i hi
  have e := slide_sound t.2 i hi
  have v : val (0::a) i = if i = 0 then 0 else val a (i-1) := by
    cases i with
    | zero => rfl
    | succ j => rw [if_neg (Nat.succ_ne_zero _), Nat.succ_sub_one]; rfl
  simp only [differences,at_drop, add_zero,v] at e
  exact e

def box (n k : ℕ) (l u : List ℕ) : Bool :=
  decide (0 < val l 0 ∧ val l 0 < val u 0 ∧ val u 0 < 2^53 ∧
    (k+1 < n → val u 0 < val l 1))

theorem boundSlide_ok {r : Data} (t : slide (box r.n) r.n 0 r.lo r.hi = true) :
    bounds r = true := by
  apply all_of_check
  intro i hi
  simpa only [box, zero_add, at_drop, add_zero] using slide_sound t i hi

#print axioms boundSlide_ok
#print axioms deltaSlide_ok
#print axioms rawSlide_ok
end
end BorosMoll.Fast
