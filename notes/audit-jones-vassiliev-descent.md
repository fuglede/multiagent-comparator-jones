# Audit of Carmi–Cohen's clasped-twist descent

The exceptional-collapse argument in §5.6 changes the incidence of the two
clasps. For the length-three picture, closing with the exterior of a seed
crossing of the positive trefoil distinguishes the original exceptional state
from the claimed length-one state. The coefficient of `A⁻³⁶` changes from
`−1` to `0`. [Lean check](../Proofs/ClaspCollapseAudit.lean)

## Dependencies in the archived version

The identifiers below are TeX labels in the repository's copy of
[arXiv:2606.22410v1](../background/papers/carmi-cohen-jones-vassiliev/source/main_machines_21_06_26_final.tex).
Here `G_q(Q)` means both JVP coefficients at degree `q` vanish at every
signed vertex of `Q`.

| Location | Scope and dependencies | Conclusion used downstream |
| --- | --- | --- |
| §5.1, `sec:clasping-hypo` | Fix an exterior state in a host family on one oriented shadow. (C1c) bounds the twelve directly controlled clasp states for every residual assignment. (C1d) and (C2) also assume two higher vanishing levels. (C3) sets both anti-parallel clasp relations at every level. (C4) identifies the doubly smoothed face with the ordinary anti-parallel twist. | Supplies the hypotheses of compression and residual initialization. |
| §5.2, `lem:locked-state-escape`, `thm:signed-cube-compression` | For each fixed exterior, (C1)–(C3), `q > B̂`, and `G_(q+1), G_(q+2)` imply `G_q` on the full signed cube. The degree cap `cor:p-degree-cap` starts the descent for each fixed residual length. | `G_q` for every `q > B̂`, uniformly over the host family and with threshold independent of the twist length. |
| §5.3, `lem:four-clasp-residual-initialization` | For every exterior and every residual assignment, keep the primed clasp signs fixed at `−,+`. Use the two-crossing identity `eq:paired-skein` and (C4). Multiplication by `x^±4` uses input degrees `q` through `q−4`. | Compression above `B̂` gives `G_r` on the residual cube for `r > B̂+2`. |
| §5.4, `def:residual-sign-face`, `thm:four-clasp-descent` | One machine satisfying (C1)–(C4) and (H1), with odd `L > B̂+2` and host JVP vanishing in degrees `1,…,B̂+2`. Fixed opposite-sign pairs give a nonextreme anchor. The graph 3₁-law and support propagation use the two higher vanishing levels. A delta supported at an antipode cannot have degree `q < L`. | `G_q` on the entire residual cube for all `q ≥ 2`. |
| §5.5, `thm:joint-descent2` | Two distinct crossings of a crossing-minimal knot diagram, disjoint planting disks, both odd lengths `> B̂+2`, and the same vanishing and machine hypotheses. Fix the anchored first machine to run the single-machine descent on the second. Restrict the second to its two effective signs to recover the original host crossing count for the first. | `G_q` for all `q ≥ 2` on the product of the two effective sign faces. |
| §5.6, `prop:clasping-twist-machines`, especially (G2) | The construction claims relative-boundary moves for any host crossing and odd `L > 1`. (G0)–(G4) supply (C1)–(C4). (G5)–(G7) give the anchor, effective sign face, and smoothing proxy. (G8) supplies compatibility in disjoint disks. | (G2) needs an exceptional state reduced to a nonextreme state of the **original** signed cube. The displayed shortening fails to preserve the original clasp incidence. |
| §6.1, `lem:shadow-connectivity`, `lem:admissible`, `lem:merge`, `lem:smooth-proxy` | Every non-nugatory crossing of an oriented knot diagram admits a second crossing between its two components after smoothing. Smoothing that second crossing joins them. For the planted pair the proposed proxy is relative to each planting disk, including simultaneous smoothing. | An admissible pair has double smoothing with one component, with the same count required of its effective pair. |
| §6.2, `thm:JN-triviality-barrier` | A nontrivial `J_N`-trivial knot with `N > 3c(K)`. The degree cap and `J_N`-triviality give host vanishing through `B̂+2`. A crossing-minimal diagram has a non-nugatory crossing, so plant at an admissible pair. Apply joint descent, then `lem:BLsymskein`, `JVPfreec` and `lem:f1-vanishing` on the knot face. | Vanishing of the mixed derivative of `c₂` forces the double-smoothed `c₀` to be 4 and its component count to be 3. This contradicts the proxy and admissibility if the vanishing premise holds. |
| §6.3, `thm:detection` | JVP is the image of the Jones polynomial under the change of variables, so Jones polynomial 1 gives `J_N`-triviality for every `N`. | Invokes the barrier to rule out a nontrivial knot. |

The subsection titles and TeX labels identify the steps even when numbering varies.
In the archived source, the geometric proposition follows the joint-descent
theorem. The component-count algebra itself uses knot values `c₀=1` and
`c₁=0`. The one-smoothing symbol is `−2`. At two crossings the symbol is
`4 − 4 − 4 + c₀(D₀₀)`, which is `−3` for an admissible pair with
`c₀(D₀₀)=1`. Thus the vanishing premise is essential.

## Transcription and coefficient check

Use the illustrated all-same-sign state of length three. Label the left clasp
crossings `0,1` from top to bottom, the residual crossings `2,3,4` from left
to right, and the right clasp crossings `5,6` from top to bottom. Put the two
crossings of a positive two-strand braid above the rectangle with labels `7,8`
in traversal order. Close the exterior arcs by matching columns. With the
original seed crossing restored in the rectangle, this exterior gives the
three-crossing trefoil shadow. With the machine in place there are two exterior
circles and one closed twist circle. Choose the positive exceptional state and
positive exterior crossings. [Original picture](../background/papers/carmi-cohen-jones-vassiliev/source/omega_1.png)

Read the following cyclic orders in the arrow direction. A repeated label
denotes visits on the two branches of the same crossing.

| Oriented component | Original traversal |
| --- | --- |
| Left exterior | `1,0,7,8` |
| Right exterior | `6,5,7,8` |
| Closed twist | `0,1,2,3,4,5,6,4,3,2` |

A Reidemeister III move exchanges the order of the two visits on each of its
three strands. At the left triangle this exchanges `1,0` on the exterior
strand and puts both visits to crossing `2` in the loop interval from `0`
to `1`. At the right triangle it exchanges `6,5` and puts both visits to
crossing `4` in the interval from `5` to `6`. Removing the two kinks deletes
those visits and leaves the exterior clasp orders exchanged relative to the
twist traversal. This is visible in the order of the breaks at the exterior
strands in the two pictures. Lean checks the deletion and relabeling in
`triangle_output_has_reversed_clasps`.
[After the triangle moves](../background/papers/carmi-cohen-jones-vassiliev/source/omega_3.png)
[After kink removal](../background/papers/carmi-cohen-jones-vassiliev/source/omega_4.png)

The three diagrams use the same exterior. Their coefficient at the single
exponent `A⁻³⁶ = t⁹` is as follows.

| Diagram | Coefficient |
| --- | ---: |
| Original length-three exceptional clasp state | −1 |
| Length-one state with the original clasp incidence, as asserted in (G2) | 0 |
| Length-one state with the two exterior clasp orders exchanged | −1 |

Each visit in Lean gives an incoming and outgoing port. The arc edges join
each outgoing port to the next incoming port in its traversal. Each state
joins opposite branches by the oriented (incoming–outgoing) smoothing or
the other smoothing. The coefficient uses the normalized bracket weights
of `Statement.lean` and its `joinComponents` fold. The diagram transcription
and reading of the Reidemeister moves are supplied by the table above. The
port calculation and coefficient inequality are kernel-checked.

## Effect on the descent

The asserted relative-boundary identification of the shortened exceptional
tangle fails, since that identification would preserve every closure Jones
polynomial. Restoring the twist length by adding an inverse pair in the
twist block does not exchange the clasp incidences back. Consequently the
output of the displayed moves is outside the family to which (C1d) is applied
in the proof of (C2). The missing input is a proof of (C2) on the original
exceptional four-clasp diagrams at every `r > B̂` under the two higher-level
hypotheses, or a new compression argument that also covers the modified
clasp incidence. The witness concerns the claimed diagram identity. It leaves
the high-degree vanishing conclusion of (C2) and the general detection question
open.
