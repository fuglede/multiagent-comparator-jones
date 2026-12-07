# First moment of a Bar–Natan degree pairing

For each pair with source in bidegree \((i,a)\) and target in bidegree
\((i+1,b)\), its Laurent polynomial contribution is
\((-1)^i(q^a-q^b)\). Taking the first moment of the unit Jones Euler
balance shows that the surviving quantum degree is the sum of
\((-1)^i(b-a)\) over all pairs. Any common divisor of the increases
therefore divides the survivor. An actual filtered degree pairing
identifies that survivor with the canonical level.

If each increase is an odd multiple of a positive integer \(d\), its
signed contribution is congruent to \(d\) modulo \(2d\). For \(m\)
pairs and survivor \(s\), Lean proves \(2d\mid s-dm\). Hence at level
zero the ordinary rank \(1+2m\) is one modulo four. If the rank is
three modulo four, then \(s\) is an odd multiple of \(d\) and its
magnitude is at least \(d\). This gives an unknot obstruction using
ordinary bidegrees alone when every eligible adjacent pair has a
quantum increase in that congruence class. A common positive increase
is a special case.

At rank seven and canonical level zero, two pairs have one source
parity and the third has the other. The full Euler balance forces the
two shorter quantum intervals to be consecutive and the longer one
to span their union. In particular its increase is the sum of the
other two increases.

The module compiled with Lean 4.36.0 using checked main-branch
dependencies and replayed with `leanchecker`. The moment, divisor and congruence results, rank
consequences, nontriviality theorem, and rank-seven conclusions use
only `propext`, `Classical.choice`, and `Quot.sound`.

```sh
lake build +Proofs.BarNatanPairingMoment:olean
lake env leanchecker Proofs.BarNatanPairingMoment
```
