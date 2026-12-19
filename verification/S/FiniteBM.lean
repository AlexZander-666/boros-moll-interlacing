import Brackets

namespace BorosMoll
open Finset
noncomputable section

def raw (n i : ℕ) : ℤ :=
  ∑ k ∈ Icc i n, (2:ℤ)^k * Nat.choose (2*n-2*k) (n-k) *
    Nat.choose (n+k) k * Nat.choose k i

def delta (n i : ℕ) : ℤ :=
  raw n i ^ 2 - (if i = 0 then 0 else raw n (i-1)) * raw n (i+1)

theorem raw_eq (n i : ℕ) : (raw n i : ℝ) = 4^n * coeff n i := by
  unfold coeff raw
  push_cast
  rw [mul_div_cancel₀ _ (by positivity)]

theorem delta_eq (n i : ℕ) : (delta n i : ℝ) = (4^n:ℝ)^2 * turan n i := by
  unfold delta turan
  push_cast
  split <;> simp only [raw_eq] <;> ring

def Q : ℤ := 2^52
def atPoint (p : ℤ) : ℝ := ((p:ℝ)-Q)/((p:ℝ)+Q)
def homogeneous (n : ℕ) (p : ℤ) : ℤ :=
  ∑ i ∈ range (n+1), delta n i * (p-Q)^i * (p+Q)^(n-i)

theorem hom_eq (n : ℕ) (p : ℤ) (hp : -Q < p) :
    (homogeneous n p : ℝ) = (4^n:ℝ)^2 * ((p:ℝ)+Q)^n * row n (atPoint p) := by
  have h : 0 < (p:ℝ)+Q := by exact_mod_cast (show 0 < p+Q by omega)
  unfold homogeneous row atPoint
  rw [Int.cast_sum, mul_sum]
  apply sum_congr rfl
  intro i hi
  push_cast
  rw [delta_eq, div_pow, ← pow_sub_mul_pow ((p:ℝ)+Q) (Nat.le_of_lt_succ (mem_range.mp hi))]
  field_simp

theorem xmono {a b : ℤ} (ha : -Q < a) (hab : a < b) : atPoint a < atPoint b := by
  have qa : 0 < (a:ℝ)+Q := by exact_mod_cast (show 0 < a+Q by omega)
  have qb : 0 < (b:ℝ)+Q := by exact_mod_cast (show 0 < b+Q by omega)
  have q : (0:ℝ) < Q := by unfold Q; norm_num
  have ab : (a:ℝ) < b := by exact_mod_cast hab
  apply (div_lt_div_iff₀ qa qb).mpr
  nlinarith [mul_pos q (sub_pos.mpr ab)]

structure Certificate (n : ℕ) where
  lo : Fin n → ℤ
  hi : Fin n → ℤ
  low : ∀ i, -Q < lo i
  high : ∀ i, hi i < Q
  width : ∀ i, lo i < hi i
  order : ∀ i j, i < j → hi i < lo j
  signs : ∀ i, homogeneous n (lo i) * homogeneous n (hi i) < 0

def Certificate.brackets {n : ℕ} (C : Certificate n) : Brackets n where
  left i := atPoint (C.lo i)
  right i := atPoint (C.hi i)
  width i := xmono (C.low i) (C.width i)
  neg i := by
    have h := xmono ((C.low i).trans (C.width i)) (C.high i)
    have hq : atPoint Q = 0 := by simp [atPoint]
    exact h.le.trans_eq hq
  disjoint i j hij := (xmono ((C.low i).trans (C.width i)) (C.order i j hij)).le
  signs i := by
    have h : (homogeneous n (C.lo i):ℝ) * (homogeneous n (C.hi i):ℝ) < 0 := by
      exact_mod_cast C.signs i
    have hp := C.low i
    have hq := hp.trans (C.width i)
    rw [hom_eq n _ hp, hom_eq n _ hq, mul_mul_mul_comm] at h
    have a : 0 < (C.lo i:ℝ)+Q := by exact_mod_cast (show 0 < C.lo i+Q by omega)
    have b : 0 < (C.hi i:ℝ)+Q := by exact_mod_cast (show 0 < C.hi i+Q by omega)
    exact neg_of_mul_neg_right h (by positivity)

theorem certificate_pair {n : ℕ} (hn : 0 < n) (C : Certificate n) (D : Certificate (n+1))
    (h : ∀ i : Fin n, D.hi i.castSucc < C.lo i ∧ C.hi i < D.lo i.succ) :
    Pair n := by
  apply brackets_pair hn C.brackets D.brackets
  intro i
  exact ⟨(xmono ((D.low _).trans (D.width _)) (h i).1).le,
    (xmono ((C.low _).trans (C.width _)) (h i).2).le⟩

#print axioms hom_eq
#print axioms certificate_pair
end
end BorosMoll
