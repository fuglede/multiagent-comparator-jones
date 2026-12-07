import Proofs.EKTClaspGridTapeMiddle.Chunk08Part0
import Proofs.EKTClaspGridTapeMiddle.Chunk08Part1
import Proofs.EKTClaspGridTapeMiddle.Chunk08Part2
import Proofs.EKTClaspGridTapeMiddle.Chunk08Part3

namespace Jones.EKT.Chunk08

def start : Braid := Chunk08Part0.start

def finish : Braid := Chunk08Part3.finish

set_option maxRecDepth 8192 in
theorem replay : MarkovEquivalent start finish :=
  Chunk08Part0.replay
    |>.trans Chunk08Part1.replay
    |>.trans Chunk08Part2.replay
    |>.trans Chunk08Part3.replay

end Jones.EKT.Chunk08
