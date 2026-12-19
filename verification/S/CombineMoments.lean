import ZoneA0
import ZoneA1
import ZoneA2
import ZoneA3
import ZoneA4
import ZoneA5
import ZoneA6
import ZoneA7
import ZoneB0
import ZoneB1
import ZoneB2
import ZoneB3

namespace BorosMoll.Dual
open Real Set MeasureTheory
noncomputable section

variable {n : ℕ} {x r y t a b k : ℝ} (p : WaveParams n x r y t a b k)
include p

set_option maxHeartbeats 1400000 in
lemma certifyA (h : a = 1) :
    max 1 k/t*meanReal (mainError n x r y)+0.001 < mainA k := by
  have hk := p.kp
  unfold mainA
  split_ifs with h1 h2 h3 h4 h5 h6
  · rcases le_or_gt k 0.5 with hh|hh
    · have h₀ : Inside zoneA0 a b k := by
        refine ⟨?_,?_,?_⟩
        · simpa only [axisFixed,zoneA0,if_true,if_false,Bool.false_eq_true] using h
        · norm_num [val,D,zoneA0] <;> linarith
        · norm_num [val,D,zoneA0] <;> linarith
      have hm := verifiedA0 _ _ _ _ _ _ _ _ p h₀
      norm_num [val,D,zoneA0] at hm
      linarith only [hm]
    · have h₀ : Inside zoneA1 a b k := by
        refine ⟨?_,?_,?_⟩
        · simpa only [axisFixed,zoneA1,if_true,if_false,Bool.false_eq_true] using h
        · norm_num [val,D,zoneA1] <;> linarith
        · norm_num [val,D,zoneA1] <;> linarith
      have hm := verifiedA1 _ _ _ _ _ _ _ _ p h₀
      norm_num [val,D,zoneA1] at hm
      linarith only [hm]
  · have h₀ : Inside zoneA2 a b k := by
      refine ⟨?_,?_,?_⟩
      · simpa only [axisFixed,zoneA2,if_true,if_false,Bool.false_eq_true] using h
      · norm_num [val,D,zoneA2] <;> linarith
      · norm_num [val,D,zoneA2] <;> linarith
    have hm := verifiedA2 _ _ _ _ _ _ _ _ p h₀
    norm_num [val,D,zoneA2] at hm
    linarith only [hm]
  · have h₀ : Inside zoneA3 a b k := by
      refine ⟨?_,?_,?_⟩
      · simpa only [axisFixed,zoneA3,if_true,if_false,Bool.false_eq_true] using h
      · norm_num [val,D,zoneA3] <;> linarith
      · norm_num [val,D,zoneA3] <;> linarith
    have hm := verifiedA3 _ _ _ _ _ _ _ _ p h₀
    norm_num [val,D,zoneA3] at hm
    linarith only [hm]
  · have h₀ : Inside zoneA4 a b k := by
      refine ⟨?_,?_,?_⟩
      · simpa only [axisFixed,zoneA4,if_true,if_false,Bool.false_eq_true] using h
      · norm_num [val,D,zoneA4] <;> linarith
      · norm_num [val,D,zoneA4] <;> linarith
    have hm := verifiedA4 _ _ _ _ _ _ _ _ p h₀
    norm_num [val,D,zoneA4] at hm
    linarith only [hm]
  · have h₀ : Inside zoneA5 a b k := by
      refine ⟨?_,?_,?_⟩
      · simpa only [axisFixed,zoneA5,if_true,if_false,Bool.false_eq_true] using h
      · norm_num [val,D,zoneA5] <;> linarith
      · norm_num [val,D,zoneA5] <;> linarith
    have hm := verifiedA5 _ _ _ _ _ _ _ _ p h₀
    norm_num [val,D,zoneA5] at hm
    linarith only [hm]
  · have h₀ : Inside zoneA6 a b k := by
      refine ⟨?_,?_,?_⟩
      · simpa only [axisFixed,zoneA6,if_true,if_false,Bool.false_eq_true] using h
      · norm_num [val,D,zoneA6] <;> linarith
      · norm_num [val,D,zoneA6] <;> linarith
    have hm := verifiedA6 _ _ _ _ _ _ _ _ p h₀
    norm_num [val,D,zoneA6] at hm
    linarith only [hm]
  · have h₀ : Inside zoneA7 a b k := by
      refine ⟨?_,?_,?_⟩
      · simpa only [axisFixed,zoneA7,if_true,if_false,Bool.false_eq_true] using h
      · norm_num [val,D,zoneA7] <;> linarith
      · norm_num [val,D,zoneA7] <;> linarith
    have hm := verifiedA7 _ _ _ _ _ _ _ _ p h₀
    norm_num [val,D,zoneA7] at hm
    linarith only [hm]

set_option maxHeartbeats 1400000 in
lemma certifyB (h : b = 1) :
    max 1 k/t*meanReal (mainError n x r y)+0.001 < mainB k := by
  have hk := p.kp
  have hk₀ : 1.73 ≤ k := by nlinarith [(p.kSparse h).1]
  unfold mainB
  split_ifs with h1 h2 h3
  · have h₀ : Inside zoneB0 a b k := by
      refine ⟨?_,?_,?_⟩
      · simpa only [axisFixed,zoneB0,if_true,if_false,Bool.false_eq_true] using h
      · norm_num [val,D,zoneB0] <;> linarith
      · norm_num [val,D,zoneB0] <;> linarith
    have hm := verifiedB0 _ _ _ _ _ _ _ _ p h₀
    norm_num [val,D,zoneB0] at hm
    linarith only [hm]
  · have h₀ : Inside zoneB1 a b k := by
      refine ⟨?_,?_,?_⟩
      · simpa only [axisFixed,zoneB1,if_true,if_false,Bool.false_eq_true] using h
      · norm_num [val,D,zoneB1] <;> linarith
      · norm_num [val,D,zoneB1] <;> linarith
    have hm := verifiedB1 _ _ _ _ _ _ _ _ p h₀
    norm_num [val,D,zoneB1] at hm
    linarith only [hm]
  · have h₀ : Inside zoneB2 a b k := by
      refine ⟨?_,?_,?_⟩
      · simpa only [axisFixed,zoneB2,if_true,if_false,Bool.false_eq_true] using h
      · norm_num [val,D,zoneB2] <;> linarith
      · norm_num [val,D,zoneB2] <;> linarith
    have hm := verifiedB2 _ _ _ _ _ _ _ _ p h₀
    norm_num [val,D,zoneB2] at hm
    linarith only [hm]
  · have h₀ : Inside zoneB3 a b k := by
      refine ⟨?_,?_,?_⟩
      · simpa only [axisFixed,zoneB3,if_true,if_false,Bool.false_eq_true] using h
      · norm_num [val,D,zoneB3] <;> linarith
      · norm_num [val,D,zoneB3] <;> linarith
    have hm := verifiedB3 _ _ _ _ _ _ _ _ p h₀
    norm_num [val,D,zoneB3] at hm
    linarith only [hm]

end
end BorosMoll.Dual

namespace BorosMoll

theorem moments_checked : MomentCertificate := by
  intro n x r y t a b k p
  exact ⟨Dual.certifyA p,Dual.certifyB p⟩

theorem main_checked : MainCertificate := main_certificate moments_checked

theorem analytic_pair : AngularEstimate := angular_reduction beta_bridge main_checked

theorem complete_from_small (small : ∀ n, 1 ≤ n → n ≤ 512 → Pair n) : Problem :=
  from_moment_certificate small moments_checked

#print axioms moments_checked
#print axioms main_checked
#print axioms analytic_pair
#print axioms complete_from_small
end BorosMoll
