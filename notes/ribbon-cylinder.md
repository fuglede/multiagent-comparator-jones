# The cylindrical ribbon grid

The row indices are cyclic and the columns run between two rims.
Every grid point has four darts in east, south, west, north order.
The vertical bands pair south and north darts and wrap the final row
to the first. The horizontal bands pair east and west darts across
each column gap. Darts pointing outside either rim stay free.

For a cell with east-facing dart at row `r` and column `c < n`,
the boundary permutation visits the north dart one column to the
right, the west dart one row back, and the south dart one column to
the left. It then returns to the starting east dart. At the two rims
the boundary alternates the outgoing free dart and the vertical
dart, advancing around the rows in opposite directions. The Lean
count assigns each dart its cell or rim, proves that boundary steps
preserve the assignment, and connects every dart to a representative
of its assigned circuit.

The vertex and band counts cancel against the cell count in the
Euler formula. The two rims account for twice the single graph
component. This certifies the full grid, and the band deletion
theorem gives Euler equality for every subgraph.

For a braid application, subdivide row `r` into three steps
from `3*r` to `3*r+3`. In a vertical smoothing, draw the strands
vertically and place the selected bridge across the active columns
at row `3*r+1`. In a cap-cup smoothing, draw the cap horizontally
at row `3*r+1`, draw the cup horizontally at row `3*r+2`, and
put the selected bridge vertically between their left endpoints.
Unaffected columns run vertically through the tile. The ambient
wraparound edge closes the braid at its last row.

That placement is a design for the next Lean comparison. Each
unbridged smoothing circle should give two boundary copies. One
selected bridge changes the boundary successor along the same
directed side of each incident circle. Euler equality should force
all bridges in the parallel selection to use the sides chosen by
the first bridge. The switched smoothing can then be read from
the affected boundary copies.
