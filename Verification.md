# Local verification record

**19 December 2026** · Lean 4.37.0 · Mathlib 4.37.0 · Linux x86-64

The eight selected theorems passed Comparator, including its type comparison, axiom checks and all six kernel checks. This is a local verification record. No hosted Palomar verification, editorial review or registration of this project is claimed.

## Results

| Check | Outcome |
|---|---|
| Pinned dependencies | All nine Git revisions matched the manifest, with clean dependency checkouts |
| Source audit | All 38 Lean module headers checked. All 1,681 external sources outside the Lean distribution in the specification import graph matched their pinned Git blobs |
| Build | All proof modules compiled with warnings treated as errors |
| Challenge | Eight intentional statement placeholders in an independent Mathlib-only specification |
| Solution | Complete proofs, no placeholders, no dependency on Challenge |
| Axiom audit | 89 public proof results and 10 supplementary statements, only propext, Classical.choice and Quot.sound |
| Kernel replay | 470 project declarations across 33 modules replayed in a fresh dependency environment |
| Comparator | All eight theorem statements matched, including a repeat from a fresh project build |
| Checkers | Lean default, Lean paranoid, lean4lean, NanoDa, con-leche and con-ron all accepted the solution |
| Full Lake check | All six checkers passed on the default project and its imported environment, with 285,405 declaration records reported by con-ron and con-leche |
| Score enumeration | 2,131,016 labelled graphs on 3–7 vertices, 60,515,692 eligible graph and parameter combinations |
| Structural enumeration | 10,109,098 eligible graph and clique-limit pairs, including 19 bipartite sharpness examples |
| Supplementary tests | The 200-vertex example, six-vertex ranking, algebraic identities, limits, and discrete bounds through order 100 passed |

[Build, audit, replay and test log](verification/Checks.txt) · [Comparator JSON](verification/Comparator.json) · [Control outcomes](verification/Controls.json) · [Dependency audit](verification/Dependencies.txt)

## Scope of the checks

The comparison targets are listed in [comparator.json](comparator.json). Comparator built and exported both sides, compared the statements and checked the proofs. For the repeat run the new directory contained no prebuilt project modules. The dependency checkouts and Mathlib cache were reused. The proof sources, specification, toolchain and configuration matched the delivered files byte for byte.

[StatementCheck.lean](StatementCheck.lean) separately proves the direct induced-set sum, the edge-set formula at size two and the exact triplet definition at size three. It derives the factor of four per unit of edge deficit and the example on 100 vertices. The statement of the earlier triplet index is copied from the linked revision for comparison. No earlier proof is needed as an assumption.

[Profile200.lean](tests/Profile200.lean) checks the tolerance, the two numerical bounds and the 200-vertex example without invoking the new general stability theorem. It proves that the 99–101 split has one fewer edge than the 100–100 split and that the minimum edit distance is exactly 199. The earlier estimate based only on the relative score loss allows 412 whole edits at this tolerance.

The formalization proves the claims for all the indicated integer parameters. The C++ programs check small instances independently. The score test uses outward-rounded integer bounds at scale $10^{12}$. The structural test enumerates partitions and compares integer counts of internal and differing edges. The small graph enumerations test the earlier gap and structural bounds. Within the new tolerance range, a positive deficit requires at least 72 vertices. The supplementary Python checks are outside the Lean dependency graph.

## Checking the complete environment

The [full Lake check](verification/LakeCheck.json) also exported declarations provided by Lean itself. NanoDa reported skipping the unused built-in **sorryAx** declared in Init/Prelude.lean. Lake reported exactly the three standard axioms used. The separate export restricted to the 99 results and their dependencies contains no **sorryAx** record or reference. These checks are independent of the deliberate placeholders in the separate Challenge target.

## Sandbox and controls

The standard nested bubblewrap launch failed on this host during dependency resolution with “Can't create file /root: Read-only file system”. A separate network namespace test also failed when creating the loopback socket. The local run used an outer bubblewrap sandbox with a cleared environment, read-only project sources, writable Lake build area, isolated temporary files and a seccomp filter denying socket creation. A direct socket test returned EPERM. The inner Lake sandbox was disabled using its explicit command-line option. The JSON field **sandboxed** therefore reads **false**. The local isolation differs from the default hosted setup. Use the standard sandboxed commands in the README on a compatible machine.

The same outer setup passed a valid control and rejected a different statement and an extra axiom. An intentionally malformed proof term was rejected by all six kernel checks. NanoDa and lean4lean reported panics on that negative test. Both returned success on the valid control and the project. The scripts from [PalomarSubmission at revision 376657d](https://github.com/PalomarRegistry/PalomarSubmission/tree/376657d4d8127a301358b3f10bbcf535307ef954) were used locally for Comparator configuration, toolchain and dependency parsing, the seccomp filter and preparation of the malformed control. This did not submit the project.

The Lean release commit was 8ace68f13a4e75a6379035dc8cb6366221ca8c1d. Mathlib was pinned to b19a33db3379b26e9dd8e640ee93c4f0548fca0a. The finite tests used GCC 14.2.0 and SymPy 1.14.0.

## Repeating the extended proof check

The full project build and Comparator use the commands in the README. An additional check deliberately selects every one of the 89 public results, the six tests in StatementCheck.lean and the four in tests/Profile200.lean, together with four quotient primitives. The export can be reproduced after building the project. Run the following in the project directory on Linux.

~~~sh
mkdir -p .lake/build/lib/lean/tests
lake env lean -DwarningAsError=true -o .lake/build/lib/lean/StatementCheck.olean StatementCheck.lean
lake env lean -DwarningAsError=true -o .lake/build/lib/lean/tests/Profile200.olean tests/Profile200.lean
lake env leanexport StatementCheck tests.Profile200 -- $(cat verification/targets.txt) > AllResults.ndjson
lake check --from-export AllResults.ndjson --paranoid
~~~

[All six checkers accepted the extended export](verification/AllResults.json). The export is generated locally and omitted from the source distribution. The recorded export contained 17,544 declaration records, including exactly the three standard axioms. All 99 selected theorem names were found in that export. The selection is listed in [targets.txt](verification/targets.txt).

## Release checks

The proof files, specification, toolchain, Lake configuration, dependency manifest and Comparator configuration match the inputs to the fresh eight-target Comparator run. The extended export also includes the two supplementary test modules. The log uses a generic temporary directory and Python executable name for portability.

The [original eight-theorem snapshot](https://github.com/volodimier/connected-sombor-turan/tree/8349b1452eb1ec5937a816ece04d51d8c6617b73) passed the generic [v0.4 schema](https://github.com/mathlib-initiative/formalization.yaml/blob/99c678e569c7c4c0772db297c5ddd5e4c9b6322e/schema/v0.4.schema.json) and Palomar's source and metadata checks. The reports above refer to that snapshot.

The attribution update uses Palomar's structured person records for the project lead, maintainer and his own work in the bibliography. The generic schema expects plain names. The [Palomar metadata parser](https://github.com/PalomarRegistry/PalomarSubmission/tree/c18d9ea8e9c24a9e334bc0e6c0900b241162ea92) accepted the updated metadata, and the ORCID record resolved. The eight statements agree with the alignment table in [formalization.yaml](formalization.yaml) and the declarations listed on page 7 of the [paper](paper/main.pdf). All 38 Lean files, the build configuration and the dependency pins are byte-identical to the checked snapshot. Only the copyright name changed in the MIT licence.

For a fresh checkout, use the following command before rebuilding the paper or editing any tracked files. It verifies all tracked files except the checksum list itself.

~~~sh
sha256sum --check SHA256SUMS
~~~

Palomar runs its own checks, including licence detection, sandboxed verification, rendering of the Challenge and automated review. Local validation does not establish a hosted result.
