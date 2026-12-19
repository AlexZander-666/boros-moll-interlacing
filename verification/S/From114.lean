import CrossFast
import Rows.R114
import Rows.R118
import Rows.R122
import Rows.R126
import Rows.R130
import Rows.R134
import Rows.R138
import Rows.R142
import Rows.R146
import Rows.R150
namespace BorosMoll.Fast
set_option maxRecDepth 30000
set_option maxHeartbeats 30000000
theorem pair117 : Pair 117 := checked_pair passed117 passed118 (by decide +kernel) rfl (crossSlide_ok (by decide +kernel))
#print axioms pair117
theorem pair121 : Pair 121 := checked_pair passed121 passed122 (by decide +kernel) rfl (crossSlide_ok (by decide +kernel))
#print axioms pair121
theorem pair125 : Pair 125 := checked_pair passed125 passed126 (by decide +kernel) rfl (crossSlide_ok (by decide +kernel))
#print axioms pair125
theorem pair129 : Pair 129 := checked_pair passed129 passed130 (by decide +kernel) rfl (crossSlide_ok (by decide +kernel))
#print axioms pair129
theorem pair133 : Pair 133 := checked_pair passed133 passed134 (by decide +kernel) rfl (crossSlide_ok (by decide +kernel))
#print axioms pair133
theorem pair137 : Pair 137 := checked_pair passed137 passed138 (by decide +kernel) rfl (crossSlide_ok (by decide +kernel))
#print axioms pair137
theorem pair141 : Pair 141 := checked_pair passed141 passed142 (by decide +kernel) rfl (crossSlide_ok (by decide +kernel))
#print axioms pair141
theorem pair145 : Pair 145 := checked_pair passed145 passed146 (by decide +kernel) rfl (crossSlide_ok (by decide +kernel))
#print axioms pair145
theorem pair149 : Pair 149 := checked_pair passed149 passed150 (by decide +kernel) rfl (crossSlide_ok (by decide +kernel))
#print axioms pair149
theorem From114 (n : ℕ) (low : 114 ≤ n) (high : n ≤ 152) : Pair n := by
  interval_cases n
  · exact pair114
  · exact pair115
  · exact pair116
  · exact pair117
  · exact pair118
  · exact pair119
  · exact pair120
  · exact pair121
  · exact pair122
  · exact pair123
  · exact pair124
  · exact pair125
  · exact pair126
  · exact pair127
  · exact pair128
  · exact pair129
  · exact pair130
  · exact pair131
  · exact pair132
  · exact pair133
  · exact pair134
  · exact pair135
  · exact pair136
  · exact pair137
  · exact pair138
  · exact pair139
  · exact pair140
  · exact pair141
  · exact pair142
  · exact pair143
  · exact pair144
  · exact pair145
  · exact pair146
  · exact pair147
  · exact pair148
  · exact pair149
  · exact pair150
  · exact pair151
  · exact pair152
#print axioms From114
end BorosMoll.Fast
