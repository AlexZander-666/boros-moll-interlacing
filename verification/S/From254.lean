import CrossFast
import Rows.R254
import Rows.R256
import Rows.R258
import Rows.R260
import Rows.R262
import Rows.R264
import Rows.R266
import Rows.R268
import Rows.R270
import Rows.R272
import Rows.R274
import Rows.R276
import Rows.R278
import Rows.R280
import Rows.R282
import Rows.R284
import Rows.R286
import Rows.R288
import Rows.R290
import Rows.R292
namespace BorosMoll.Fast
set_option maxRecDepth 30000
set_option maxHeartbeats 30000000
theorem pair255 : Pair 255 := checked_pair passed255 passed256 (by decide +kernel) rfl (crossSlide_ok (by decide +kernel))
#print axioms pair255
theorem pair257 : Pair 257 := checked_pair passed257 passed258 (by decide +kernel) rfl (crossSlide_ok (by decide +kernel))
#print axioms pair257
theorem pair259 : Pair 259 := checked_pair passed259 passed260 (by decide +kernel) rfl (crossSlide_ok (by decide +kernel))
#print axioms pair259
theorem pair261 : Pair 261 := checked_pair passed261 passed262 (by decide +kernel) rfl (crossSlide_ok (by decide +kernel))
#print axioms pair261
theorem pair263 : Pair 263 := checked_pair passed263 passed264 (by decide +kernel) rfl (crossSlide_ok (by decide +kernel))
#print axioms pair263
theorem pair265 : Pair 265 := checked_pair passed265 passed266 (by decide +kernel) rfl (crossSlide_ok (by decide +kernel))
#print axioms pair265
theorem pair267 : Pair 267 := checked_pair passed267 passed268 (by decide +kernel) rfl (crossSlide_ok (by decide +kernel))
#print axioms pair267
theorem pair269 : Pair 269 := checked_pair passed269 passed270 (by decide +kernel) rfl (crossSlide_ok (by decide +kernel))
#print axioms pair269
theorem pair271 : Pair 271 := checked_pair passed271 passed272 (by decide +kernel) rfl (crossSlide_ok (by decide +kernel))
#print axioms pair271
theorem pair273 : Pair 273 := checked_pair passed273 passed274 (by decide +kernel) rfl (crossSlide_ok (by decide +kernel))
#print axioms pair273
theorem pair275 : Pair 275 := checked_pair passed275 passed276 (by decide +kernel) rfl (crossSlide_ok (by decide +kernel))
#print axioms pair275
theorem pair277 : Pair 277 := checked_pair passed277 passed278 (by decide +kernel) rfl (crossSlide_ok (by decide +kernel))
#print axioms pair277
theorem pair279 : Pair 279 := checked_pair passed279 passed280 (by decide +kernel) rfl (crossSlide_ok (by decide +kernel))
#print axioms pair279
theorem pair281 : Pair 281 := checked_pair passed281 passed282 (by decide +kernel) rfl (crossSlide_ok (by decide +kernel))
#print axioms pair281
theorem pair283 : Pair 283 := checked_pair passed283 passed284 (by decide +kernel) rfl (crossSlide_ok (by decide +kernel))
#print axioms pair283
theorem pair285 : Pair 285 := checked_pair passed285 passed286 (by decide +kernel) rfl (crossSlide_ok (by decide +kernel))
#print axioms pair285
theorem pair287 : Pair 287 := checked_pair passed287 passed288 (by decide +kernel) rfl (crossSlide_ok (by decide +kernel))
#print axioms pair287
theorem pair289 : Pair 289 := checked_pair passed289 passed290 (by decide +kernel) rfl (crossSlide_ok (by decide +kernel))
#print axioms pair289
theorem pair291 : Pair 291 := checked_pair passed291 passed292 (by decide +kernel) rfl (crossSlide_ok (by decide +kernel))
#print axioms pair291
theorem From254 (n : ℕ) (low : 254 ≤ n) (high : n ≤ 292) : Pair n := by
  interval_cases n
  · exact pair254
  · exact pair255
  · exact pair256
  · exact pair257
  · exact pair258
  · exact pair259
  · exact pair260
  · exact pair261
  · exact pair262
  · exact pair263
  · exact pair264
  · exact pair265
  · exact pair266
  · exact pair267
  · exact pair268
  · exact pair269
  · exact pair270
  · exact pair271
  · exact pair272
  · exact pair273
  · exact pair274
  · exact pair275
  · exact pair276
  · exact pair277
  · exact pair278
  · exact pair279
  · exact pair280
  · exact pair281
  · exact pair282
  · exact pair283
  · exact pair284
  · exact pair285
  · exact pair286
  · exact pair287
  · exact pair288
  · exact pair289
  · exact pair290
  · exact pair291
  · exact pair292
#print axioms From254
end BorosMoll.Fast
