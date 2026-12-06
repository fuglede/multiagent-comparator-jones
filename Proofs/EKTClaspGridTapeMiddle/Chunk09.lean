import Proofs.EKTClaspGridTapeMiddle.Chunk09Part0
import Proofs.EKTClaspGridTapeMiddle.Chunk09Part1
import Proofs.EKTClaspGridTapeMiddle.Chunk09Part2
import Proofs.EKTClaspGridTapeMiddle.Chunk09Part3

namespace Jones.EKT.Chunk09

def start : Braid := Chunk09Part0.start

def finish : Braid := Chunk09Part3.finish

set_option maxRecDepth 8192 in
theorem replay : MarkovEquivalent start finish :=
  Chunk09Part0.replay
    |>.trans Chunk09Part1.replay
    |>.trans Chunk09Part2.replay
    |>.trans Chunk09Part3.replay

end Jones.EKT.Chunk09
