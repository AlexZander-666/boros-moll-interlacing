import Rows.R1
import Rows.R13
import Rows.R37
import Rows.R53
import Rows.R65
namespace BorosMoll.Fast
set_option maxRecDepth 30000
set_option maxHeartbeats 30000000
theorem pair12 : Pair 12 := checked_pair passed12 passed13 (by decide +kernel) rfl (by decide +kernel)
#print axioms pair12
theorem pair36 : Pair 36 := checked_pair passed36 passed37 (by decide +kernel) rfl (by decide +kernel)
#print axioms pair36
theorem pair52 : Pair 52 := checked_pair passed52 passed53 (by decide +kernel) rfl (by decide +kernel)
#print axioms pair52
theorem pair64 : Pair 64 := checked_pair passed64 passed65 (by decide +kernel) rfl (by decide +kernel)
#print axioms pair64
theorem Initial75 (n : ℕ) (low : 1 ≤ n) (high : n ≤ 75) : Pair n := by
  interval_cases n
  · exact pair1
  · exact pair2
  · exact pair3
  · exact pair4
  · exact pair5
  · exact pair6
  · exact pair7
  · exact pair8
  · exact pair9
  · exact pair10
  · exact pair11
  · exact pair12
  · exact pair13
  · exact pair14
  · exact pair15
  · exact pair16
  · exact pair17
  · exact pair18
  · exact pair19
  · exact pair20
  · exact pair21
  · exact pair22
  · exact pair23
  · exact pair24
  · exact pair25
  · exact pair26
  · exact pair27
  · exact pair28
  · exact pair29
  · exact pair30
  · exact pair31
  · exact pair32
  · exact pair33
  · exact pair34
  · exact pair35
  · exact pair36
  · exact pair37
  · exact pair38
  · exact pair39
  · exact pair40
  · exact pair41
  · exact pair42
  · exact pair43
  · exact pair44
  · exact pair45
  · exact pair46
  · exact pair47
  · exact pair48
  · exact pair49
  · exact pair50
  · exact pair51
  · exact pair52
  · exact pair53
  · exact pair54
  · exact pair55
  · exact pair56
  · exact pair57
  · exact pair58
  · exact pair59
  · exact pair60
  · exact pair61
  · exact pair62
  · exact pair63
  · exact pair64
  · exact pair65
  · exact pair66
  · exact pair67
  · exact pair68
  · exact pair69
  · exact pair70
  · exact pair71
  · exact pair72
  · exact pair73
  · exact pair74
  · exact pair75
#print axioms Initial75
end BorosMoll.Fast
