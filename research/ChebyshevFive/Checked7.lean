import FiveSmall

namespace ChebyshevFive

set_option maxRecDepth 50000 in
set_option maxHeartbeats 1000000 in
theorem checked_7 : checkFive 7 := by decide +kernel

end ChebyshevFive
