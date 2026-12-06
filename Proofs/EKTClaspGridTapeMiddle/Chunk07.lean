import Proofs.EKTClaspGridTapeMiddle.Chunk07Part0
import Proofs.EKTClaspGridTapeMiddle.Chunk07Part1
import Proofs.EKTClaspGridTapeMiddle.Chunk07Part2
import Proofs.EKTClaspGridTapeMiddle.Chunk07Part3

namespace Jones.EKT.Chunk07

def start : Braid := Chunk07Part0.start

def finish : Braid := Chunk07Part3.finish

set_option maxRecDepth 8192 in
theorem replay : MarkovEquivalent start finish :=
  Chunk07Part0.replay
    |>.trans Chunk07Part1.replay
    |>.trans Chunk07Part2.replay
    |>.trans Chunk07Part3.replay

end Jones.EKT.Chunk07
