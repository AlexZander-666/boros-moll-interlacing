import CrossFast
import Rows.R488
import Rows.R489
import Rows.R490
import Rows.R491
import Rows.R492
import Rows.R493
import Rows.R494
import Rows.R495
import Rows.R496
import Rows.R497
import Rows.R498
import Rows.R499
import Rows.R500
import Rows.R501
import Rows.R502
import Rows.R503
import Rows.R504
import Rows.R505
import Rows.R506
import Rows.R507
import Rows.R508
import Rows.R509
import Rows.R510
import Rows.R511
namespace BorosMoll.Fast
set_option maxRecDepth 30000
set_option maxHeartbeats 30000000
theorem pair488 : Pair 488 := checked_pair passed488 passed489 (by decide +kernel) rfl (crossSlide_ok (by decide +kernel))
#print axioms pair488
theorem pair489 : Pair 489 := checked_pair passed489 passed490 (by decide +kernel) rfl (crossSlide_ok (by decide +kernel))
#print axioms pair489
theorem pair490 : Pair 490 := checked_pair passed490 passed491 (by decide +kernel) rfl (crossSlide_ok (by decide +kernel))
#print axioms pair490
theorem pair491 : Pair 491 := checked_pair passed491 passed492 (by decide +kernel) rfl (crossSlide_ok (by decide +kernel))
#print axioms pair491
theorem pair492 : Pair 492 := checked_pair passed492 passed493 (by decide +kernel) rfl (crossSlide_ok (by decide +kernel))
#print axioms pair492
theorem pair493 : Pair 493 := checked_pair passed493 passed494 (by decide +kernel) rfl (crossSlide_ok (by decide +kernel))
#print axioms pair493
theorem pair494 : Pair 494 := checked_pair passed494 passed495 (by decide +kernel) rfl (crossSlide_ok (by decide +kernel))
#print axioms pair494
theorem pair495 : Pair 495 := checked_pair passed495 passed496 (by decide +kernel) rfl (crossSlide_ok (by decide +kernel))
#print axioms pair495
theorem pair496 : Pair 496 := checked_pair passed496 passed497 (by decide +kernel) rfl (crossSlide_ok (by decide +kernel))
#print axioms pair496
theorem pair497 : Pair 497 := checked_pair passed497 passed498 (by decide +kernel) rfl (crossSlide_ok (by decide +kernel))
#print axioms pair497
theorem pair498 : Pair 498 := checked_pair passed498 passed499 (by decide +kernel) rfl (crossSlide_ok (by decide +kernel))
#print axioms pair498
theorem pair499 : Pair 499 := checked_pair passed499 passed500 (by decide +kernel) rfl (crossSlide_ok (by decide +kernel))
#print axioms pair499
theorem pair500 : Pair 500 := checked_pair passed500 passed501 (by decide +kernel) rfl (crossSlide_ok (by decide +kernel))
#print axioms pair500
theorem pair501 : Pair 501 := checked_pair passed501 passed502 (by decide +kernel) rfl (crossSlide_ok (by decide +kernel))
#print axioms pair501
theorem pair502 : Pair 502 := checked_pair passed502 passed503 (by decide +kernel) rfl (crossSlide_ok (by decide +kernel))
#print axioms pair502
theorem pair503 : Pair 503 := checked_pair passed503 passed504 (by decide +kernel) rfl (crossSlide_ok (by decide +kernel))
#print axioms pair503
theorem pair504 : Pair 504 := checked_pair passed504 passed505 (by decide +kernel) rfl (crossSlide_ok (by decide +kernel))
#print axioms pair504
theorem pair505 : Pair 505 := checked_pair passed505 passed506 (by decide +kernel) rfl (crossSlide_ok (by decide +kernel))
#print axioms pair505
theorem pair506 : Pair 506 := checked_pair passed506 passed507 (by decide +kernel) rfl (crossSlide_ok (by decide +kernel))
#print axioms pair506
theorem pair507 : Pair 507 := checked_pair passed507 passed508 (by decide +kernel) rfl (crossSlide_ok (by decide +kernel))
#print axioms pair507
theorem pair508 : Pair 508 := checked_pair passed508 passed509 (by decide +kernel) rfl (crossSlide_ok (by decide +kernel))
#print axioms pair508
theorem pair509 : Pair 509 := checked_pair passed509 passed510 (by decide +kernel) rfl (crossSlide_ok (by decide +kernel))
#print axioms pair509
theorem pair510 : Pair 510 := checked_pair passed510 passed511 (by decide +kernel) rfl (crossSlide_ok (by decide +kernel))
#print axioms pair510
theorem From488 (n : ℕ) (low : 488 ≤ n) (high : n ≤ 510) : Pair n := by
  interval_cases n
  · exact pair488
  · exact pair489
  · exact pair490
  · exact pair491
  · exact pair492
  · exact pair493
  · exact pair494
  · exact pair495
  · exact pair496
  · exact pair497
  · exact pair498
  · exact pair499
  · exact pair500
  · exact pair501
  · exact pair502
  · exact pair503
  · exact pair504
  · exact pair505
  · exact pair506
  · exact pair507
  · exact pair508
  · exact pair509
  · exact pair510
#print axioms From488
end BorosMoll.Fast
