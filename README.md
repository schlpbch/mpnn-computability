# What Can MPNNs Compute?

Reading notes, in the form of a Beamer slide deck, on:

> Wittig, Vasileiou, Nerem et al., *What Can MPNNs Compute? A Computability
> Hierarchy for Message-Passing Neural Networks*, ICML 2026
> ([arXiv:2602.13106](https://arxiv.org/abs/2602.13106))

This talk asks a training-independent question: given the fixed-depth,
loop-free, recursion-free structure of a **message-passing neural network
(MPNN), what class of functions can it represent** at all? It places the answer
on the classical recursive-function hierarchy, distinct from learning-theoretic
questions about whether an MPNN can be *trained* to approximate a target
algorithm.

The paper hints that a depth-$L$ MPNN's representable functions form a **strict
class, "MPNN-$L$-computable," nested inside the $L$-local functions**, which
are in turn **nested inside primitive recursive, total recursive, and partial
recursive functions**, each containment strict. Because depth is fixed and
there are no loops or recursion, every MPNN is total by construction — it
always halts — but that same fixed-depth structure caps its expressivity
strictly below what unbounded-loop primitive recursive computation can reach. 

The talk walks through this containment hierarchy, what separates each ring
from the next, and what the result implies about tasks (e.g.\ certain graph
algorithms requiring unbounded rounds) that no fixed-depth MPNN can represent
regardless of width, parameter count, or training.


## Author

Andreas Schlapbach (schlpbch@gmail.com)
