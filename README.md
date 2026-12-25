# Finite-Field Nullity Distributions of Cospectral Trees

Lean proofs for [Jin Xu, preprint v2](https://doi.org/10.5281/zenodo.25620036).
[The record identifiers](paper-release.json) refer to the paper and its
reproduction archive. This repository contains only the proof snapshot
and verification material, under the [MIT license](LICENSE).

Version 2 clarifies the exposition and retains all the mathematical results.
The Lean files, dependency pins and comparison targets are byte-for-byte
identical to the [original proof snapshot](https://github.com/XenoAmess/cospectral-tree-nullity-palomar/tree/e4c354e4e11e7c9a4fe2530188bca629916488c6).
The historical DOI in the comment in Challenge.lean identifies the source
of those statements. The [alignment table](formalization.yaml) identifies
the current preprint version.

## Reading the proofs

The two combined statements are in [Main](Nullity/Main.lean).

* `Nullity.Tree.subcubic_family` gives the family on 88m+22 vertices,
  the size of the image of the nullity-one count, multiplicities and the
  two common reference laws. The alternative of order 21(4m+1) appears
  in [Family](Nullity/Family.lean) and [Exponential](Nullity/Exponential.lean).
* `Nullity.Tree.typical_chain` gives the finite exceptional set, the
  field-independent sequence of trees with the sample at its centre and
  the pairwise comparisons. The sample is a uniform rooted plane tree.
  The index in `plane n` is one less than the vertex count. The probabilities
  for a fixed tree use uniform diagonal labels. The exponential rates for
  total variation in [Conclusions](Nullity/Conclusions.lean) are for fixed
  fields.

The [alignment table](formalization.yaml) maps 185 targets to the 24 groups
in the preprint archive. Among them are [the representation of arbitrary
finite rooted trees](Nullity/Representation.lean), [the labelled examples](Nullity/Figure.lean)
and [the zero-nullity specialization](Nullity/Zero.lean) credited to Bacher.
The comparison excludes the literature survey, the two open questions,
independent Python tests and seven earlier auxiliary results on bouquets.

## Verification

[Challenge.lean](Challenge.lean) imports only Mathlib. It gives the statement
of each target with a proof placeholder for the comparison. It was extracted
from the released development. [Solution.lean](Solution.lean) imports the
proof modules, which are independent of the challenge. Neither side imports
the other. The comparison checks formal statements and proofs. Relating those
statements to the English text requires reading the definitions and the paper.

The proof files use the Lean module system. The public definitions are
grouped in [Definitions](Nullity/Definitions.lean) to align the names of
generated matchers. Three helper lemmas used in those definitions have
public visibility. An internal polynomial weight in Aggregate has a distinct
name from the counting weight in Kernel. The real expectation uses the
explicit characteristic-zero instance selected in the v1 source.

Use Lean 4.37.1 with the [locked dependencies](lake-manifest.json). On Linux run

```sh
lake exe cache get
lake build Challenge Solution
lake comparator --json
```

The [workflow](.github/workflows/palomar-preflight.yml) calls the pinned
Palomar full mechanical preflight. It does not submit the paper for editorial
review or register the project.
