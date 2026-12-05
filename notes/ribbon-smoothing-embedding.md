# Smoothing paths and saddles in the ribbon grid

The subdivision of row `r` uses grid rows `3*r` to `3*r+3`.
All columns run vertically through the tile except the two active
columns of a cap-cup smoothing. In that case the horizontal cap lies
at `3*r+1` and the cup at `3*r+2`, with neither active vertical
edge between those levels. The final row wraps directly to row zero.

Project a dart to its grid point and send row `j` to `(j+1)/3`.
The first and last steps of each tile project to vertices. The
middle vertical edges and horizontal cap or cup edges project
to the corresponding original smoothing edges. Every original
edge lifts to a path, and every dart connects to the east dart
of its projected original vertex. These maps prove that the
subdivision preserves connectivity and component counts.

A saddle band is horizontal at `3*r+1` for a vertical smoothing
and vertical between the left cap and cup endpoints for a cap-cup
smoothing. Both bands are available in the ambient grid. Neither
is used by the original smoothing, and different tiles use distinct
bands. The two endpoints connect to the diagonal corners of the
crossing in the original closure. Thus parallelism transfers through
the embedding and the cylindrical Euler certificate applies.

The checked boundary count is the original ribbon boundary count
plus the number of selected parallel bands minus two. A way to
compare it with smoothing circles is to take the first return of
the boundary permutation to north and south darts on the row
interfaces. Between returns, each path follows one tile. Tag each
interface dart by whether its direction agrees with the alternating
column orientation. The expected local comparison gives two
directed smoothing graphs, with each selected band switching just
one of them. A local check must also exclude boundary circuits
confined to a tile.

If both tags switched at least one crossing, the two existing
adequate switch bounds would force a boundary count at most the
original count plus the number of selected crossings minus four.
The checked ribbon count exceeds that bound by two. Thus the
proposed comparison would put all parallel switches in one copy
of the smoothing and give the desired circle count in that copy.
The local comparison and the first-return identification remain
to be verified in Lean.
