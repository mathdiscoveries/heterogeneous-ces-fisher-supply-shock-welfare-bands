# Proof design

All six compared results are unconditional under their mathematical hypotheses. The library uses no additional axioms or external theorem hypotheses. The standalone statement file has placeholder proofs.

Two changes of argument reduce the machinery required. Weighted scalar inequalities in `Coupling` control the Schur correction. In `Compact` and `Chain`, all entries of each approximating spending matrix are positive powers of a common positive parameter. Dominant terms in the row and column equations determine the focal buyer's limit, including in rectangular markets. The construction gives existence of approximating sequences without a convergence rate.

The numerical examples accompanying the mathematical argument are illustrations. The proofs use no numerical search or floating-point assumptions.
