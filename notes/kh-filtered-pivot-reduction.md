# Filtered cancellation on the ordinary homology basis

The pivot source and target have equal quantum degree. On a vector
supported in quantum degrees at least `q`, the pivot correction is
its differential's coefficient at the pivot target times the pivot
source column. If the pivot degree is below `q`, the coefficient is
zero. If the pivot degree is at least `q + 2`, the column vanishes in
both of the lowest two filtration layers. In the remaining case,
both factors agree in those layers for the ordinary and deformed
complexes. Therefore the difference still raises the filtration by
two after each canceled pair.

The recursive proof reuses the ordinary reducer's selected pivot at
each step and its exact terminal basis. At termination the ordinary
differential is zero, so the transferred differential raises quantum
filtration by two. Homological degree increases by one throughout.
The pivot homology maps transport the canonical Bar–Natan coefficient.

If no pair of ordinary reduced homology bidegrees admits that shift,
every transferred matrix column is zero, so the transferred differential
vanishes. Its homology is then the Boolean vectors on the surviving
basis. For a knot this has exactly one Boolean coordinate by the
Bar–Natan calculation. A larger ordinary homology therefore needs two
classes one homological degree apart with a quantum increase of at
least two.

## Verification

- Lean 4.36.0 targeted build of the reduced model and challenge modules.
- Kernel replay of the filtered pivot, ordinary reducer, and reduced model modules.
- Axiom audit of the transferred model, the canonical inverse, and the two
  ordinary rank criteria. The declarations use only standard Lean axioms.
- Task registry lint and Git whitespace check.
