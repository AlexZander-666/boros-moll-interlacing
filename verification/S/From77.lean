import Rows.R77
import Rows.R87
import Rows.R97
import Rows.R106
namespace BorosMoll.Fast
set_option maxRecDepth 30000
set_option maxHeartbeats 30000000
theorem pair86 : Pair 86 := checked_pair passed86 passed87 (by decide +kernel) rfl (by decide +kernel)
#print axioms pair86
theorem pair96 : Pair 96 := checked_pair passed96 passed97 (by decide +kernel) rfl (by decide +kernel)
#print axioms pair96
theorem pair105 : Pair 105 := checked_pair passed105 passed106 (by decide +kernel) rfl (by decide +kernel)
#print axioms pair105
theorem From77 (n : ℕ) (low : 77 ≤ n) (high : n ≤ 112) : Pair n := by
  interval_cases n
  · exact pair77
  · exact pair78
  · exact pair79
  · exact pair80
  · exact pair81
  · exact pair82
  · exact pair83
  · exact pair84
  · exact pair85
  · exact pair86
  · exact pair87
  · exact pair88
  · exact pair89
  · exact pair90
  · exact pair91
  · exact pair92
  · exact pair93
  · exact pair94
  · exact pair95
  · exact pair96
  · exact pair97
  · exact pair98
  · exact pair99
  · exact pair100
  · exact pair101
  · exact pair102
  · exact pair103
  · exact pair104
  · exact pair105
  · exact pair106
  · exact pair107
  · exact pair108
  · exact pair109
  · exact pair110
  · exact pair111
  · exact pair112
#print axioms From77
end BorosMoll.Fast
