# The permuton limit of uniquely sorted permutations avoiding 231

Manuscript author: Davide Colleluori.

See [the paper](https://github.com/Concretizzare/uniquely-sorted-permuton-limits/releases/download/v1.0.0/paper.pdf) for the theorem and its scope. The release includes the manuscript source and its licence.

## Contributions and use of AI

Davide Colleluori and Luca Franchi chose the research approach; Davide Colleluori directed the project. OpenAI models developed the main argument and the Lean formalization, and drafted the manuscript. Claude (Anthropic) gave a separate derivation of the subquadratic bound for the mean number of inversions and reviewed the proof and the formalization.

## Reproduction

From this directory, with the toolchain in `lean-toolchain`, run:

```sh
lake exe cache get
lake build
```

`DefantLimit231.lean` proves the permuton limit and the subquadratic mean inversion bound. `Solution.lean` and its proof dependencies contain no `sorry`. `Challenge.lean` supplies the two target statements for Comparator with placeholder proofs.

Check the axioms of the two Comparator exports and the mean inversion bound.

```sh
printf 'import Solution\n#print axioms DefantProblem8.family_nonempty\n#print axioms DefantProblem8.uniform_231_diagonal\n#print axioms Unique231.Defant.mean_inversions_over_length_sq\n' | lake env lean --stdin
```

The manifest pins the dependencies. SHA256SUMS covers the Git files and the release attachments.

To build the manuscript, download `paper.tex` from the same release and run:

```sh
SOURCE_DATE_EPOCH=1795737600 TZ=UTC LC_ALL=C \
    tectonic --untrusted -Z deterministic-mode paper.tex
```
