import Proofs.SixExcessMarkovCompletion

open Jones.SixExcessMarkov

-- This diagnostic runs compiled Lean. The corresponding kernel coverage
-- proofs are separate from the checked Markov replays.
def main : IO Unit := do
  IO.println s!"Five-strand trace candidates covered: {coversFour}"
  IO.println s!"Six-strand trace candidates covered: {coversFive}"
