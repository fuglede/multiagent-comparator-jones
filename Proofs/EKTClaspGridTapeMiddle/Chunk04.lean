import Proofs.EKTClaspGridTapeMiddle.Chunk04Part0
import Proofs.EKTClaspGridTapeMiddle.Chunk04Part1
import Proofs.EKTClaspGridTapeMiddle.Chunk04Part2
import Proofs.EKTClaspGridTapeMiddle.Chunk04Part3
import Proofs.EKTClaspGridTapeMiddle.Chunk04Part4
import Proofs.EKTClaspGridTapeMiddle.Chunk04Part5
import Proofs.EKTClaspGridTapeMiddle.Chunk04Part6
import Proofs.EKTClaspGridTapeMiddle.Chunk04Part7

namespace Jones.EKT.Chunk04

def start : Braid := Chunk04Part0.start

def finish : Braid := Chunk04Part7.finish

set_option maxRecDepth 8192 in
theorem replay : MarkovEquivalent start finish :=
  Chunk04Part0.replay
    |>.trans Chunk04Part1.replay
    |>.trans Chunk04Part2.replay
    |>.trans Chunk04Part3.replay
    |>.trans Chunk04Part4.replay
    |>.trans Chunk04Part5.replay
    |>.trans Chunk04Part6.replay
    |>.trans Chunk04Part7.replay

end Jones.EKT.Chunk04
