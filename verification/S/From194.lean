import CrossFast
import Rows.R194
import Rows.R197
import Rows.R200
import Rows.R203
import Rows.R206
import Rows.R209
import Rows.R212
import Rows.R215
import Rows.R218
import Rows.R221
import Rows.R224
import Rows.R227
import Rows.R230
import Rows.R233
import Rows.R236
import Rows.R239
import Rows.R242
import Rows.R245
import Rows.R248
import Rows.R251
namespace BorosMoll.Fast
set_option maxRecDepth 30000
set_option maxHeartbeats 30000000
theorem pair196 : Pair 196 := checked_pair passed196 passed197 (by decide +kernel) rfl (crossSlide_ok (by decide +kernel))
#print axioms pair196
theorem pair199 : Pair 199 := checked_pair passed199 passed200 (by decide +kernel) rfl (crossSlide_ok (by decide +kernel))
#print axioms pair199
theorem pair202 : Pair 202 := checked_pair passed202 passed203 (by decide +kernel) rfl (crossSlide_ok (by decide +kernel))
#print axioms pair202
theorem pair205 : Pair 205 := checked_pair passed205 passed206 (by decide +kernel) rfl (crossSlide_ok (by decide +kernel))
#print axioms pair205
theorem pair208 : Pair 208 := checked_pair passed208 passed209 (by decide +kernel) rfl (crossSlide_ok (by decide +kernel))
#print axioms pair208
theorem pair211 : Pair 211 := checked_pair passed211 passed212 (by decide +kernel) rfl (crossSlide_ok (by decide +kernel))
#print axioms pair211
theorem pair214 : Pair 214 := checked_pair passed214 passed215 (by decide +kernel) rfl (crossSlide_ok (by decide +kernel))
#print axioms pair214
theorem pair217 : Pair 217 := checked_pair passed217 passed218 (by decide +kernel) rfl (crossSlide_ok (by decide +kernel))
#print axioms pair217
theorem pair220 : Pair 220 := checked_pair passed220 passed221 (by decide +kernel) rfl (crossSlide_ok (by decide +kernel))
#print axioms pair220
theorem pair223 : Pair 223 := checked_pair passed223 passed224 (by decide +kernel) rfl (crossSlide_ok (by decide +kernel))
#print axioms pair223
theorem pair226 : Pair 226 := checked_pair passed226 passed227 (by decide +kernel) rfl (crossSlide_ok (by decide +kernel))
#print axioms pair226
theorem pair229 : Pair 229 := checked_pair passed229 passed230 (by decide +kernel) rfl (crossSlide_ok (by decide +kernel))
#print axioms pair229
theorem pair232 : Pair 232 := checked_pair passed232 passed233 (by decide +kernel) rfl (crossSlide_ok (by decide +kernel))
#print axioms pair232
theorem pair235 : Pair 235 := checked_pair passed235 passed236 (by decide +kernel) rfl (crossSlide_ok (by decide +kernel))
#print axioms pair235
theorem pair238 : Pair 238 := checked_pair passed238 passed239 (by decide +kernel) rfl (crossSlide_ok (by decide +kernel))
#print axioms pair238
theorem pair241 : Pair 241 := checked_pair passed241 passed242 (by decide +kernel) rfl (crossSlide_ok (by decide +kernel))
#print axioms pair241
theorem pair244 : Pair 244 := checked_pair passed244 passed245 (by decide +kernel) rfl (crossSlide_ok (by decide +kernel))
#print axioms pair244
theorem pair247 : Pair 247 := checked_pair passed247 passed248 (by decide +kernel) rfl (crossSlide_ok (by decide +kernel))
#print axioms pair247
theorem pair250 : Pair 250 := checked_pair passed250 passed251 (by decide +kernel) rfl (crossSlide_ok (by decide +kernel))
#print axioms pair250
theorem From194 (n : ℕ) (low : 194 ≤ n) (high : n ≤ 252) : Pair n := by
  interval_cases n
  · exact pair194
  · exact pair195
  · exact pair196
  · exact pair197
  · exact pair198
  · exact pair199
  · exact pair200
  · exact pair201
  · exact pair202
  · exact pair203
  · exact pair204
  · exact pair205
  · exact pair206
  · exact pair207
  · exact pair208
  · exact pair209
  · exact pair210
  · exact pair211
  · exact pair212
  · exact pair213
  · exact pair214
  · exact pair215
  · exact pair216
  · exact pair217
  · exact pair218
  · exact pair219
  · exact pair220
  · exact pair221
  · exact pair222
  · exact pair223
  · exact pair224
  · exact pair225
  · exact pair226
  · exact pair227
  · exact pair228
  · exact pair229
  · exact pair230
  · exact pair231
  · exact pair232
  · exact pair233
  · exact pair234
  · exact pair235
  · exact pair236
  · exact pair237
  · exact pair238
  · exact pair239
  · exact pair240
  · exact pair241
  · exact pair242
  · exact pair243
  · exact pair244
  · exact pair245
  · exact pair246
  · exact pair247
  · exact pair248
  · exact pair249
  · exact pair250
  · exact pair251
  · exact pair252
#print axioms From194
end BorosMoll.Fast
