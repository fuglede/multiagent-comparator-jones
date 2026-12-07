import Proofs.EKTClaspGridTapePrefix
import Proofs.EKTClaspGridTapeTail
import Proofs.EKTClaspGridTapeMiddle.Chunk00
import Proofs.EKTClaspGridTapeMiddle.Chunk01
import Proofs.EKTClaspGridTapeMiddle.Chunk02
import Proofs.EKTClaspGridTapeMiddle.Chunk03
import Proofs.EKTClaspGridTapeMiddle.Chunk04
import Proofs.EKTClaspGridTapeMiddle.Chunk05
import Proofs.EKTClaspGridTapeMiddle.Chunk06
import Proofs.EKTClaspGridTapeMiddle.Chunk07
import Proofs.EKTClaspGridTapeMiddle.Chunk08
import Proofs.EKTClaspGridTapeMiddle.Chunk09
import Proofs.EKTClaspGridTapeMiddle.Chunk10
import Proofs.EKTClaspGridTapeMiddle.Chunk11
import Proofs.EKTClaspGridTapeMiddle.Chunk12
import Proofs.EKTClaspGridTapeMiddle.Chunk13
import Proofs.EKTClaspGridTapeMiddle.Chunk14
import Proofs.EKTClaspGridTapeMiddle.Chunk15
import Proofs.EKTClaspGridTapeMiddle.Chunk16
import Proofs.EKTClaspGridTapeMiddle.Chunk17
import Proofs.EKTClaspGridTapeMiddle.Chunk18
import Proofs.EKTClaspGridTapeMiddle.Chunk19
import Proofs.EKTClaspGridTapeMiddle.Chunk20
import Proofs.EKTClaspGridTapeMiddle.Chunk21
import Proofs.EKTClaspGridTapeMiddle.Chunk22
import Proofs.EKTClaspGridTapeMiddle.Chunk23

/-! A complete Markov certificate for the 249-crossing EKT clasp braid.
The middle modules are independent segments of the checked tape. -/

namespace Jones.EKT

set_option maxRecDepth 8192 in
/-- The certified unit-Jones EKT braid has unknotted closure. -/
theorem unitCandidateBraid_isUnknot : IsUnknot unitCandidateBraid :=
  unitCandidateBraid_markov_after_first_outer_exchange
    |>.trans Chunk00.replay
    |>.trans Chunk01.replay
    |>.trans Chunk02.replay
    |>.trans Chunk03.replay
    |>.trans Chunk04.replay
    |>.trans Chunk05.replay
    |>.trans Chunk06.replay
    |>.trans Chunk07.replay
    |>.trans Chunk08.replay
    |>.trans Chunk09.replay
    |>.trans Chunk10.replay
    |>.trans Chunk11.replay
    |>.trans Chunk12.replay
    |>.trans Chunk13.replay
    |>.trans Chunk14.replay
    |>.trans Chunk15.replay
    |>.trans Chunk16.replay
    |>.trans Chunk17.replay
    |>.trans Chunk18.replay
    |>.trans Chunk19.replay
    |>.trans Chunk20.replay
    |>.trans Chunk21.replay
    |>.trans Chunk22.replay
    |>.trans Chunk23.replay
    |>.trans gridNineStrandBraid_isUnknot

end Jones.EKT
