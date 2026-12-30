# Classification of distance-regular graphs with classical parameters (d, 2, 1, β), β ≤ 2^d − 1, and nonexistence for (d, 3, 2, 3^d − 2)

Version 1.0.1, 2026-12-30.

**Theorem 1.1.** Let d ≥ 3.

- **(a)** No distance-regular graph has classical parameters (d, 2, 1, β) with β ≤ 2^d − 2.
- **(b)** (Gavrilyuk and Koolen) Every distance-regular graph with classical parameters (d, 2, 1, 2^d − 1) is isomorphic to the bilinear forms graph Bil₂(d×d).

Consequently every distance-regular graph with classical parameters (d, 2, 1, β) with d ≥ 3 and β ≤ 2^d − 1 is isomorphic to Bil₂(d×d).

**Theorem 1.2.** No distance-regular graph has classical parameters (d, 3, 2, 3^d − 2) for any d ≥ 3.

## How each statement is supported

| Statement | Proof | Lean 4 | `verify.py` |
|---|---|---|---|
| Theorem 1.1(a), all d ≥ 3 and all β ≤ 2^d − 2 | written proof in Sections 2–5; second, formal proof described in Section 8 | **fully formalized** in `DRGClassicalAllBeta/Main.lean` | recomputes the computer-assisted steps of the written proof |
| Theorem 1.1(b), β = 2^d − 1 | cited: Gavrilyuk–Koolen (2019), Theorem 1.3 | not formalized | – |
| Theorem 1.2, all d ≥ 3 | written proof in Section 6; cites Fawcett (2016), Theorem 1.1 | not formalized | checks the identities of the proof |
| 2^d ≤ β < 2^(d+4) − 1 for (d, 2, 1, β) | open | – | – |

The proof of Theorem 1.1(a) starts from the intersection array. It uses no classification theorem, no local spectrum from the literature and no assumption of 1-thinness. The recognition of the triangular graphs T(n) in the proof of Theorem 1.2 is due to Seidel (1968); a direct argument for n > 8 is included.

Earlier results on the subranges of Theorem 1.1:

| β | d | graphs with parameters (d, 2, 1, β) | written proof here | earlier results |
|---|---|---|---|---|
| β < 2^(d−1) | d ≥ 3 | none | Lemma 2.1 | Jurišić–Vidali (2017), Proposition 1(iii) |
| β = 2^(d−1) | d ≥ 3 | none | Lemma 5.1 | Jurišić–Vidali (2017), Theorem 8 |
| 2^(d−1) < β ≤ 2^d − 2 | d ≥ 4 | none | Sections 5.2–5.4 | single values and families in Gavrilyuk–Vidali (2026), including β = 2^d − 2 for d ≥ 9; they also report an AI-generated proof for d ≥ 3 based on 1-thinness |
| β = 5 | d = 3 | none | Section 5.4 | Jurišić–Vidali (2012), Gavrilyuk–Koolen (2019) |
| β = 6 | d = 3 | none | Section 5.4 | nonexistence argument in Belousov–Makhnev (2018); see Section 1 of the paper |
| β = 2^d − 1 | d ≥ 3 | Bil₂(d×d) only | cited | Gavrilyuk–Koolen (2019), Theorem 1.3 |

## The Lean 4 theorem

```lean
theorem no_drg_classical_all_beta {V : Type*} [Finite V] (G : SimpleGraph V) {d β : ℕ} (hd : 3 ≤ d) (hβ : β ≤ 2 ^ d - 2) :
    ¬ HasClassicalParameters G d 2 1 β
```

`HasClassicalParameters G d b α β` is defined in the same file from the definition of a distance-regular graph (`IsDRG`: connected, diameter d, the numbers of neighbours one step farther and one step closer are b_i and c_i for all pairs of vertices) and the formulas for b_i and c_i. No theorem about distance-regular graphs is assumed. The module contains no `sorry` and no additional axiom; it depends on the three standard axioms `propext`, `Classical.choice` and `Quot.sound`.

| Theorem | Statement |
|---|---|
| `no_drg_classical_all_beta` | Theorem 1.1(a) for natural numbers β |
| `no_drg_classical_int` | the same for all integers β ≤ 2^d − 2 |
| `beta_ge` | classical parameters (d, 2, 1, β) with d ≥ 3 imply β ≥ 2^d − 1 |
| `no_drg_35_24_8`, `no_drg_165_140_96_32` | the arrays {35,24,8;1,6,28} and {165,140,96,32;1,6,28,120} |
| `control_bil33` | Bil₂(3×3), 512 vertices, has classical parameters (3, 2, 1, 2^3 − 1); the bound on β cannot be raised for d = 3 |
| `control_d2` | K₃,₃,₃ has classical parameters (2, 2, 1, 2^2 − 2); the hypothesis d ≥ 3 cannot be dropped |

The formal proof uses one explicit quadratic expression in one distance layer for each remaining β, that is, for 2^(d−1) < β ≤ 2^d − 2 (Section 8 of the manuscript).

## Files

| File | Content |
|---|---|
| `MANUSCRIPT.pdf`, `MANUSCRIPT.tex` | the paper (18 pages) and its LaTeX source |
| `DRGClassicalAllBeta/Main.lean` | the formal proof of Theorem 1.1(a) |
| `lean-toolchain`, `lakefile.toml`, `lake-manifest.json` | Lean 4.35.0, Mathlib v4.35.0 and all dependencies at fixed revisions |
| `verify.py` | exact verification program, Python standard library only |
| `CITATION.cff`, `.zenodo.json` | citation and archive metadata |
| `SHA256SUMS.txt` | SHA-256 values of the other files |
| `LICENSE`, `.gitattributes` | MIT License; line-ending rules |

## Checking the formal proof

[elan](https://github.com/leanprover/elan) selects the toolchain from `lean-toolchain`. In this folder:

```
lake exe cache get                                   # prebuilt Mathlib files
lake build                                           # compiles the module, warnings are errors, prints the axioms
lake env leanchecker DRGClassicalAllBeta.Main        # replays the module in the Lean kernel
```

The build of the module itself takes about one minute and 6 GB of memory. `lake build` prints `[propext, Classical.choice, Quot.sound]` for each listed theorem.

A check with the type checker `nanoda`, which permits exactly the three standard axioms (about 2 GB of memory; the export has about 280 MB):

```
lake env leanexport DRGClassicalAllBeta.Main -- DRGClassicalAllBeta.no_drg_classical_all_beta DRGClassicalAllBeta.no_drg_classical_int DRGClassicalAllBeta.beta_ge DRGClassicalAllBeta.control_bil33 DRGClassicalAllBeta.control_d2 > export.ndjson
echo '{"export_file_path": "export.ndjson", "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"], "unpermitted_axiom_hard_error": true, "nat_extension": true, "string_extension": true, "pp_to_stdout": true, "print_success_message": true}' > nanoda.json
lake env nanoda_bin nanoda.json
```

The last line is `Checked 35831 declarations with no errors` (35,831 declarations for these five theorems). If `Classical.choice` or `Quot.sound` is removed from the permitted list, the checker rejects the export.

## Checking the written proofs

Python 3.9 or later is required. The run was tested with Python 3.12 and takes about ten seconds.

```
python3 verify.py                # exit status 0 if every check passes
python3 verify.py --force-fail   # plants 9 errors, one in each of the 8 groups and a changed slope in Table 4; exit status 1 when all are detected
```

The last line of the first command is `CHECKS=12696 BAD=0 FLOATOPS=0 EXIT=0`. The program checks

1. the layer recursions and determinant identities as polynomial identities in b, [i−1], [d], β and h;
2. the averages and the polynomial P_e of Section 5;
3. all 5,208 Bernstein coefficients on the 11 boxes of Table 2;
4. all 80 integral multiplicity solutions for d = 3, …, 7 (35 of them, for d ≤ 6, are Table 3);
5. actual graphs: Bil₂(3×3), Bil₂(3×4), Bil₃(3×3) and the folded halved 8-cube;
6. the identities of Section 6 and direct values for d = 2, …, 15;
7. the quadratic expression of Section 8, expanded for all four rows of Table 4: the first row is compared with its endpoint polynomials, rows 2–4 are compared coefficient by coefficient with the numerators in the theorems `TT_reg20`, `TT_reg21`, `TT_reg22`, which are read from `DRGClassicalAllBeta/Main.lean`, and the numbers of terms are checked. For 3 ≤ d ≤ 10 and all integers 2^(d−1) < β ≤ 2^d − 2 (1,004 values) its sign is checked at the ends of the range of v; for the 8 values with y = 2^d − 1 − β = 1 only v = 1 is used;
8. its own source for floating-point operations, and the hashes in `SHA256SUMS.txt`.

To rebuild the PDF, run `pdflatex MANUSCRIPT.tex` three times.

## Contact and license

Kangsu Kim (KΛRMA Research) · ORCID [0009-0003-3133-8151](https://orcid.org/0009-0003-3133-8151) · KARMA082@proton.me

Repository: https://github.com/karma012382/drg-classical-classification-b2-b3-lean4

MIT License, see `LICENSE`.

If you build on these results, please cite this release and let us know: https://thebenchmarque.com/karma-research#krForm

## AI-Assistance Disclosure

Large language models (Claude Opus, Gemini, and GPT/Codex) were used in proof search, exact-integer verification, Lean 4 formalization, and drafting. I directed the research, set the verification standards, reviewed all results, and take full responsibility for the content.
