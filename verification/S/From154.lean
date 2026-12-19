import CrossFast
import Rows.R154
import Rows.R158
import Rows.R162
import Rows.R166
import Rows.R170
import Rows.R174
import Rows.R178
import Rows.R182
import Rows.R186
import Rows.R190
namespace BorosMoll.Fast
set_option maxRecDepth 30000
set_option maxHeartbeats 30000000
theorem pair157 : Pair 157 := checked_pair passed157 passed158 (by decide +kernel) rfl (crossSlide_ok (by decide +kernel))
#print axioms pair157
theorem pair161 : Pair 161 := checked_pair passed161 passed162 (by decide +kernel) rfl (crossSlide_ok (by decide +kernel))
#print axioms pair161
theorem pair165 : Pair 165 := checked_pair passed165 passed166 (by decide +kernel) rfl (crossSlide_ok (by decide +kernel))
#print axioms pair165
theorem pair169 : Pair 169 := checked_pair passed169 passed170 (by decide +kernel) rfl (crossSlide_ok (by decide +kernel))
#print axioms pair169
theorem pair173 : Pair 173 := checked_pair passed173 passed174 (by decide +kernel) rfl (crossSlide_ok (by decide +kernel))
#print axioms pair173
theorem pair177 : Pair 177 := checked_pair passed177 passed178 (by decide +kernel) rfl (crossSlide_ok (by decide +kernel))
#print axioms pair177
theorem pair181 : Pair 181 := checked_pair passed181 passed182 (by decide +kernel) rfl (crossSlide_ok (by decide +kernel))
#print axioms pair181
theorem pair185 : Pair 185 := checked_pair passed185 passed186 (by decide +kernel) rfl (crossSlide_ok (by decide +kernel))
#print axioms pair185
theorem pair189 : Pair 189 := checked_pair passed189 passed190 (by decide +kernel) rfl (crossSlide_ok (by decide +kernel))
#print axioms pair189
theorem From154 (n : ℕ) (low : 154 ≤ n) (high : n ≤ 192) : Pair n := by
  interval_cases n
  · exact pair154
  · exact pair155
  · exact pair156
  · exact pair157
  · exact pair158
  · exact pair159
  · exact pair160
  · exact pair161
  · exact pair162
  · exact pair163
  · exact pair164
  · exact pair165
  · exact pair166
  · exact pair167
  · exact pair168
  · exact pair169
  · exact pair170
  · exact pair171
  · exact pair172
  · exact pair173
  · exact pair174
  · exact pair175
  · exact pair176
  · exact pair177
  · exact pair178
  · exact pair179
  · exact pair180
  · exact pair181
  · exact pair182
  · exact pair183
  · exact pair184
  · exact pair185
  · exact pair186
  · exact pair187
  · exact pair188
  · exact pair189
  · exact pair190
  · exact pair191
  · exact pair192
#print axioms From154
end BorosMoll.Fast
