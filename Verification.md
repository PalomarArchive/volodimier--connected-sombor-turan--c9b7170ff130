# Local verification record

**19 December 2026** · Lean 4.37.0 · Mathlib 4.37.0 · Linux x86-64

The six selected theorems passed Comparator, including its type comparison, axiom checks and all six kernel checks. This is a local verification record. No hosted Palomar verification, editorial review or registration of this project is claimed.

## Results

| Check | Outcome |
|---|---|
| Pinned dependencies | All nine Git revisions matched the manifest, with clean dependency checkouts |
| Source audit | All 29 Lean module headers checked. All 1,681 external sources outside the Lean distribution in the specification import graph matched their pinned Git blobs |
| Build | All proof modules compiled with warnings treated as errors |
| Challenge | Six intentional statement placeholders in an independent Mathlib-only specification |
| Solution | Complete proofs, no placeholders, no dependency on Challenge |
| Axiom audit | 67 public proof results and 6 supplementary statements, only propext, Classical.choice and Quot.sound |
| Kernel replay | 357 project declarations across 25 modules replayed in a fresh dependency environment |
| Comparator | All six theorem statements matched, including a repeat from a fresh project build |
| Checkers | Lean default, Lean paranoid, lean4lean, NanoDa, con-leche and con-ron all accepted the solution |
| Full Lake check | All six checkers passed on the default project and its imported environment, with 285,292 declaration records reported by con-ron and con-leche |
| Score enumeration | 2,131,016 labelled graphs on 3–7 vertices, 60,515,692 eligible graph and parameter combinations |
| Structural enumeration | 10,109,098 eligible graph and clique-limit pairs, including 19 bipartite sharpness examples |
| Supplementary tests | Six-vertex ranking, algebraic identities, limits, and discrete bounds through order 100 passed |

[Build, audit, replay and test log](verification/Checks.txt) · [Comparator JSON](verification/Comparator.json) · [Control outcomes](verification/Controls.json) · [Dependency audit](verification/Dependencies.txt)

## Scope of the checks

The comparison targets are listed in [comparator.json](comparator.json). Comparator built and exported both sides, compared the statements and checked the proofs. For the repeat run the new directory contained no prebuilt project modules. The dependency checkouts and Mathlib cache were reused. The proof sources, specification, toolchain and configuration matched the delivered files byte for byte.

[StatementCheck.lean](StatementCheck.lean) separately proves the direct induced-set sum, the edge-set formula at size two and the exact triplet definition at size three. It derives the factor of four per unit of edge deficit and the example on 100 vertices. The statement of the earlier triplet index is copied from the linked revision for comparison. No earlier proof is needed as an assumption.

The formalization proves the claims for all the indicated integer parameters. The C++ programs check small instances independently. The score test uses outward-rounded integer bounds at scale $10^{12}$. The structural test enumerates partitions and compares integer counts of internal and differing edges. The supplementary Python checks are outside the Lean dependency graph.

## Checking the complete environment

The [full Lake check](verification/LakeCheck.json) also exported declarations provided by Lean itself. NanoDa reported skipping the unused built-in **sorryAx** declared in Init/Prelude.lean. Lake reported exactly the three standard axioms used. The separate export restricted to the 73 results and their dependencies contains no **sorryAx** record or reference. These checks are independent of the deliberate placeholders in the separate Challenge target.

## Sandbox and controls

The standard nested bubblewrap launch failed on this host during dependency resolution with “Can't create file /root: Read-only file system”. A separate network namespace test also failed when creating the loopback socket. The local run used an outer bubblewrap sandbox with a cleared environment, read-only project sources, writable Lake build area, isolated temporary files and a seccomp filter denying socket creation. A direct socket test returned EPERM. The inner Lake sandbox was disabled using its explicit command-line option. The JSON field **sandboxed** therefore reads **false**. The local isolation differs from the default hosted setup. Use the standard sandboxed commands in the README on a compatible machine.

The same outer setup passed a valid control and rejected a different statement and an extra axiom. An intentionally malformed proof term was rejected by all six kernel checks. NanoDa and lean4lean reported panics on that negative test. Both returned success on the valid control and the project. The scripts from [PalomarSubmission at revision 376657d](https://github.com/PalomarRegistry/PalomarSubmission/tree/376657d4d8127a301358b3f10bbcf535307ef954) were used locally for Comparator configuration, toolchain and dependency parsing, the seccomp filter and preparation of the malformed control. This did not submit the project.

The Lean release commit was 8ace68f13a4e75a6379035dc8cb6366221ca8c1d. Mathlib was pinned to b19a33db3379b26e9dd8e640ee93c4f0548fca0a. The finite tests used GCC 14.2.0 and SymPy 1.14.0.

## Repeating the extended proof check

The full project build and Comparator use the commands in the README. An additional check deliberately selects every one of the 67 public results and all six tests from StatementCheck.lean, together with the primitive constants required by Lean 4.37. The export can be reproduced after building the project. Run the following in the project directory on Linux.

~~~sh
lake env lean -DwarningAsError=true -o .lake/build/lib/lean/StatementCheck.olean StatementCheck.lean
lake env leanexport StatementCheck -- $(cat verification/targets.txt) > AllResults.ndjson
lake check --from-export AllResults.ndjson --paranoid
~~~

[All six checkers accepted the extended export](verification/AllResults.json). The export is generated locally and omitted from the source distribution. The recorded export contained 17,328 declaration records, including exactly the three standard axioms. The selection is listed in [targets.txt](verification/targets.txt).

## Release checks

The paper and submission metadata were added after the Lean proofs were checked. The Lean files, toolchain, Lake configuration, dependency manifest and Comparator configuration are unchanged from the full-environment run. A repeat of the build, axiom checks, kernel replay, finite and symbolic tests, transitive source audit and six-target Comparator run passed with those inputs.

The submission metadata passed [formalization.yaml v0.4](https://github.com/mathlib-initiative/formalization.yaml/blob/99c678e569c7c4c0772db297c5ddd5e4c9b6322e/schema/v0.4.schema.json) and the metadata parser in [PalomarSubmission](https://github.com/PalomarRegistry/PalomarSubmission/tree/376657d4d8127a301358b3f10bbcf535307ef954). Its source checks accepted all 29 Lean files. The theorem list agrees with the alignment table in [formalization.yaml](formalization.yaml) and the six declarations printed on page 6 of the [paper](paper/main.pdf). The root license is unchanged from the initial MIT-licensed commit.

For a fresh checkout, use the following command before rebuilding the paper or editing any tracked files. It verifies all tracked files except the checksum list itself.

~~~sh
sha256sum --check SHA256SUMS
~~~

Palomar runs its own checks, including licence detection, sandboxed verification, rendering of the Challenge and automated review. Local validation does not establish a hosted result.
