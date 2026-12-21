# Optimal fixed tests for reflected queue populations

**How many measurements tell us what a population of queues will score after every possible future?** For histories of length $n \ge 2$, a single extra measurement covers the case where the population size is unknown.

| Information provided to the decoder | Minimum fixed tests | Events to append, one per test |
|---|---:|---|
| Population size known | $n+1$ | $0,-1,\ldots,-n$ |
| Population size unknown | $n+2$ | $1,0,-1,\ldots,-n$ |

A test may append **any finite sequence of integers**. Even with that freedom, no smaller fixed family works for all populations. One-event tests attain both minima.

[Read the statements](Challenge.lean) · [Inspect the proofs](Solution.lean) · [See sources and attribution](formalization.yaml)

## What a test measures

Each history is a list of $n$ events chosen from $\{-1,0,1\}$. At each event $x$, start a new queue at zero, update every active load $q$ to $\max(0,q+x)$, then add the square of each updated load to the running score. A population is a finite collection of histories. Repeated histories count separately, with no bound on multiplicities.

Each test starts with a fresh copy of the same population. It appends the chosen sequence to every history and returns **one integer**, the sum of the full scores, including earlier charges. Tests are chosen as a function of $n$ alone. A test family is complete if any two allowed populations agreeing on all its readings agree after every common continuation, including the empty one. When the decoder knows population size, the comparison is between populations of equal size.

## Why one more test matters

At length two, compare one copy of the all-zero history with two copies of it. They agree after every single nonpositive event. A single $+1$ gives scores **3 and 6**, because each copy now contributes three loads of one. This example explains the extra positive test. The lower bound proves that even redesigning the entire family cannot reduce its size.

## How the proof works

1. **Pool the loads.** Histories advance independently. Their accumulated total, the multiset of current loads and the number of histories determine all future totals. [Cohort.lean](Cohort.lean) proves the characterization and gives an example of different populations that agree forever.
2. **Read the multiplicities.** Appending $-n$ clears every old load and reveals the accumulated total. Appending $-(n-1)$ then reveals the count at height $n$. Continue downwards, subtracting the contributions from heights already recovered. If the population size is supplied it fixes the remaining zero count. Otherwise the extra positive event recovers the missing information. See [Invert.lean](Invert.lean) and [Solution.lean](Solution.lean).
3. **Rule out smaller families.** [Lower.lean](Lower.lean) uses an all-zero history, a history beginning with $1,-1$ followed by zeros, and $n$ histories ending in successively longer blocks of ones with zeros before them. A linear dependence between their test readings can be split into two populations of integer multiplicities. Completeness then forces agreement for every future. The chosen histories force all coefficients to vanish. A known population size supplies one additional scalar in this rank argument.

The result concerns exact aggregate scores under fixed tests. It leaves adaptive test selection and noisy observations open. It does not require identifying the original histories individually. The related [signed queues model](https://github.com/SalienceCassandra/palomar-signed-queues) lets negative balances carry forward and studies a different observation protocol.

## Reproduce the two checks

Use Lean and Mathlib 4.37.1 as pinned in this repository. The cache step is optional.

```sh
lake exe cache get
lake build Challenge Solution
```

[Challenge.lean](Challenge.lean) states the model independently and leaves the two theorem proofs as deliberate placeholders. [Solution.lean](Solution.lean) assembles complete proofs. The [Comparator configuration](comparator.json) selects only `Elastic.Fixed.optimalKnown` and `Elastic.Fixed.optimalUnknown`. Building the files alone does not compare their statements.

## Origin and license

This repository presents the two parts of Theorem 4 in Cassandra Gustafson's private research note *One-event reconstruction and collective cancellation in reflected queues*. All statements, definitions and proofs needed here are included. The workload update follows Lindley's recursion. The proof also uses sums of squared positive parts and linear independence. The [source list](formalization.yaml) records background and limitations. No historical priority claim is made.

Cassandra Gustafson directed the research in natural language and selected the questions. AI systems developed the mathematical arguments, generated the Lean proofs and prepared the exposition. The project has had no independent human peer review.

[Apache License 2.0](LICENSE)
