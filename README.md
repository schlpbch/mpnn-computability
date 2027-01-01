# MPNN Computability

This repository contains three things:

1. a paper draft, *From Message Passing to Process Calculi: A Formal
   Characterisation of Fixed-Depth Graph Neural Networks* (`paper/`);
2. a Lean 4 mechanisation of the paper's correctness and protocol theorems
   (`lean/`);
3. a Beamer slide deck of reading notes on the computability of
   message-passing neural networks (`mpnn-talk.tex`).

## The paper

The paper gives fixed-depth message-passing neural networks (MPNNs) an
operational reading as networks of communicating processes. For a finite graph
`G`, an MPNN `M` and a depth `L`, it generates a finite process network in a
restricted value-passing CCS:

- one **vertex process** per vertex, which holds the hidden state, sends one
  message per neighbour, receives one message per neighbour, aggregates and
  updates;
- one **relay** per directed edge and round, which forwards a single message;
- one **controller**, which collects an acknowledgement from every vertex at
  the end of a round and then releases all vertices into the next round.

Messages depend on the sender's state and the edge attribute. The graph is
static, and each channel is used for exactly one communication.

The main results, for every finite simple graph with at least one vertex and
every `L ≥ 1`, and for every schedule of the network:

- **Termination and deadlock-freedom.** There is no infinite execution, and an
  execution can stop only when no internal communication is pending.
- **Correctness.** The final configuration offers exactly the MPNN's final
  state `h_v^(L)` on the output channel of each vertex `v`.
- **Delivery, phases and barrier.** Every message is delivered exactly once
  with the value the MPNN prescribes; each vertex completes its sends, then
  its receives, then its acknowledgement; no communication of round `t+1`
  happens before all acknowledgements of round `t`.
- **Round boundaries.** Every execution passes through a configuration in
  which each vertex process is exactly the round-`t+1` vertex process applied
  to the MPNN state `h_v^(t)`.

The paper also discusses radius-`L` locality and how the known 1-WL bound on
MPNN expressive power carries over to the encoding. It does not derive a
computability classification.

### Building the paper

```bash
cd paper
pdflatex mpnn_process_calculi_full_draft
bibtex   mpnn_process_calculi_full_draft
pdflatex mpnn_process_calculi_full_draft
pdflatex mpnn_process_calculi_full_draft
```

`worked_example.tex` is included by the main file and contains the appendix
with a three-vertex example.

## The Lean development

The development uses Lean 4.37.1 (pinned in `lean/lean-toolchain`) and no
external libraries. The version described in the paper is the tag `paper-v2`. It contains no `sorry`. The theorems hold for arbitrary types of
attributes, hidden states, messages and aggregates, and arbitrary local
functions.

```bash
cd lean
lake build
```

| File (`lean/Mpnn/`) | Content |
| --- | --- |
| `Semantics` | graphs and their well-formedness predicates, the sender-state MPNN, the reference states `hid` |
| `Process` | channels, processes, the translation `network`, an executable scheduler |
| `Step` | the step relation over all schedules |
| `Chans`, `Matched` | each channel has at most one sender and one receiver, and every send has a receiver |
| `Invariant` | preservation of channel use under steps; termination |
| `Rank`, `Progress` | rank order on channels; deadlock-freedom |
| `Value` | value soundness; correctness of the final outputs |
| `Boundary` | thread invariant; pending channels at round boundaries |
| `Trace` | traces: exactly-once delivery, phase order, barrier, communication count |
| `Forms` | the syntactic form of vertex processes at round boundaries |
| `Lts` | labelled transition system; its internal transitions coincide with steps; observable output |
| `Locality` | radius-`L` locality of the MPNN states (`hid_local`) |
| `Deep` | the paper's calculus with its syntax (expressions, `let`, definitions, restriction), its transition system, and a bisimulation with the processes above |
| `DeepNet` | the translation as a term of that calculus; termination and observable output for the term |
| `Wl` | locality up to renaming, the 1-WL upper bound |
| `Example` | a three-vertex example checked by computation |

The headline theorems are `network_terminates`, `network_deadlock_free`,
`network_correct`, `trace_perm`, `trace_values`, `round_order`, `trace_length`,
`network_boundary_syntactic` and `network_yields`, and, for the network as a
term of the paper's calculus, `dnet_den`, `dnet_terminates` and `dnet_yields`.

### What is not mechanised

- The protocol theorems (deadlock-freedom as a shape of terminal
  configurations, traces, round boundaries) are proved for configurations,
  where values and continuations are computed by Lean functions. The network
  term of the paper's calculus is proved strongly bisimilar to that process
  (`den_fwd`, `den_bwd`, `dnet_den`), and termination and the observable
  output are also proved directly for the term. The other theorems are not
  restated for terms.
- Multisets are not used. Aggregation is a function on lists, applied to the
  received messages in neighbour-list order; `hid_perm` and
  `network_yields_enum` show that for permutation-invariant aggregation the
  result does not depend on that order.
- Of the 1-WL theorem, the upper bound is mechanised (`wl_hid`, `wl_graph`);
  the converse for injective functions is cited from the literature.
- Bound variables are concrete names without renaming; only closed values are
  substituted, so no capture can occur.

## The reading notes

`mpnn-talk.tex` is a Beamer deck, *What Can MPNNs Compute?*, with reading notes
on the computability of fixed-depth MPNNs. It is based on:

> Wittig, Vasileiou, Nerem, Stoll, Geerts, Wang, Morris, *Which Algorithms Can
> Graph Neural Networks Learn?*, 2026
> ([arXiv:2602.13106](https://arxiv.org/abs/2602.13106))

The deck asks which functions a fixed-depth MPNN can represent
at all, independently of training. It needs LuaLaTeX and uses the theme
`asc-theme.sty` and the fonts in `fonts/`:

```bash
make
```

## Author

Andreas Schlapbach (<schlpbch@gmail.com>)
