# Quantum support of the signed pairing

`Proofs.BarNatanPairingParity` applies the circle-count parity to each
enhanced state of a knot. The marked circle gives a positive component
count and the parity of the label degree is the parity of the component
count minus one. Ordinary cancellation only removes basis elements, so
the quantum degrees in the ordinary reduced basis remain even. The two
endpoints of each recorded pair and the single Bar–Natan survivor occur in
this basis. Consequently the canonical filtration degree is even and
each recorded strictly positive quantum gap is an even integer.

`Proofs.BarNatanPairingDecomposition` uses the signed Euler identity with
weights on the quantum degrees. Every even-source pair points toward
higher quantum degree and every odd-source pair points toward lower
quantum degree. A weighted balance of the form `w a - w b` implies
reachability from `a` to `b` by testing with the indicator of the reachable
degrees. Reachability gives an ordered walk with no repeated pair values
by truncating the walk when an already used pair recurs. We can then
remove one occurrence of each of those pairs. The trail contributes exactly
`w a - w b`, so the remainder has zero balance for every weight.

Given a nonempty balanced remainder, remove its first pair. The resulting
balance yields a return trail from that pair's end to its start. The
pair and return trail form a nonempty closed walk. Repeating this step
consumes the remainder. The final permutation in
`unitJones_pairing_decomposition` accounts for every recorded occurrence.

`Proofs.BarNatanPairingSupport` uses the fact that each closed walk needs
at least two pairs. Ordinary reduced rank five gives exactly two pairs.
If the canonical degree is nonzero, at least one pair is needed for the
trail, so both pairs must lie on it. The canonical degree is the sum of
the two signed gaps. If it is two or minus two, each gap is at least two,
so the two signs are opposite and the gaps differ by two. The zero case
is covered by `same_interval_of_unitJones_rank_five_at_zero` in
`Proofs.BarNatanPairingEuler`.

These are Lean-checked restrictions. The hypotheses do not currently
exclude all of the rank-five configurations for braid closures.
