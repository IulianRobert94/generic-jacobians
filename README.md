# Tate–Shafarevich classes on Jacobians with full symplectic monodromy


**Iulian Robert Andrei** · Independent researcher, Bucharest, Romania\
[GitHub](https://github.com/IulianRobert94) · [Email](mailto:andreiiulianrobert@gmail.com)


[Research paper, 19 pages](paper/generic-jacobians.pdf) · [LaTeX](paper/generic-jacobians.tex) · [Lean declarations and checks](Examples.lean) · [Verification transcript](verification/lean.txt)

## The question

For every prime $p$, can one find an abelian variety $A$ over the rationals with an element of order $p$ in its Tate–Shafarevich group **and** both of these properties?

- Its Mumford–Tate group is the full group of symplectic similitudes.
- Its $p$-torsion is irreducible under the absolute Galois group.

These are precisely the two genericity conditions in [Flynn and Shnidman, following Theorem 1.5, p. 483](https://people.maths.ox.ac.uk/flynn/arts/art42.pdf#page=3). **Corollary 2 gives an affirmative answer.** For odd $p$ take a plane curve of degree $p$. For $p=2$ use a quartic.

## Construction and scope

For every integer $n\ge 3$ the paper constructs smooth plane curves over $\mathbb Q$ of degree $n$ with points over every completion, but with every closed point of degree divisible by $n$. The period and index both equal $n$. In an arithmetic progression of sections of a diagonal surface, the Jacobians have a direct summand $(\mathbb Z/n)^2$ in their Tate–Shafarevich groups. The restricted Cassels–Tate pairing is perfect, and alternating precisely in odd degree.

Theorem 1 provides the required images at any prescribed finite set of odd primes, absolute irreducibility at two, and the full Mumford–Tate group. Theorem 19 gives the joint image on all odd Tate modules for a density-one set in the progression. In even degree the joint image on all Tate modules is full for that set. The dimension grows with $n$. No assertion of unbounded rank for fixed $p$ is required.

Remark 11 treats a distinction in the [proof of Corollary 6.2 of Bruin and Creutz](https://arxiv.org/pdf/2601.16975#page=18). For the quartics here the pairing is alternating on the two-torsion, yet a class of order four has self-pairing $1/2$. The numerical conclusion of the corollary still follows by a short group argument once indivisibility is known.

## Verification

This is a research manuscript for review. The proof of the main result is written. Its construction, local and global duality, Galois specialization and monodromy are outside the Lean formalization.

| File | What is checked in Lean |
| --- | --- |
| [Fibers](Examples/Fibers.lean) and [Slopes](Examples/Slopes.lean) | The finite certificates for the five pencils of degrees 3 to 7, including the separation of critical values |
| [Index](Examples/Index.lean) | The last orbit and the index deductions from character, local degree and reciprocity identities |
| [Cyclic](Examples/Cyclic.lean) | The cyclic carry formula, the cocycle identity and the order bound from a zero norm |
| [Splitting](Examples/Splitting.lean) | A split injection and a retraction from two pairing values and annihilation hypotheses, even in an infinite abelian group |
| [Parity](Examples/Parity.lean) | The consequences of the characteristic element formula for the diagonal |
| [Quartic](Examples/Quartic.lean) | The two-torsion bound in Remark 11 under the explicit group hypotheses |

With the pinned Lean and Mathlib versions run

```sh
lake exe cache get
lake --wfail build
lake env lean Examples.lean
```

All 41 theorem declarations have axiom reports in the transcript. Only the standard Lean principles `propext`, `Classical.choice` and `Quot.sound` occur. All finite decisions are kernel-checked.

For an independent check of the first table and the polynomial factors, run `gp -q -f paper/examples.gp` with PARI/GP and compare with [the reference output](verification/examples.txt). These examples specify the pencils before specialization. The general existence proof uses no enumeration.

[GitHub Actions](https://github.com/IulianRobert94/generic-jacobians/actions) · [Software Heritage origin](https://archive.softwareheritage.org/browse/origin/?origin_url=https://github.com/IulianRobert94/generic-jacobians) · [Bibliographic record](PRIORITY.md)

OpenAI Codex was used as a research, proof development, verification and writing tool.
