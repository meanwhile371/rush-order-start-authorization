# Timed study

This directory contains the C++17 and Python source for a fresh run of the six methods. To reproduce the published statistics from the archived costs, use the separate numeric package. A new search has new wall-clock cutoffs and can produce different schedules, packet counts, rankings and timings even with identical seeds.

## Build and check

Run the following from the reproduction directory in Windows PowerShell. Use 64-bit CPython 3.11.9 with OR-Tools 9.15.6755, Windows x64, a processor with AVX2, and Visual Studio 2022 C++ tools with the Windows SDK and MSVC 14.40. The build script uses an active x64 developer shell or locates Visual Studio with vswhere. The original flags are /O2 /fp:strict /arch:AVX2 /openmp /std:c++17 /EHsc /W3 /utf-8 /LD. No binaries are supplied. Use a short working path and leave Python assertions enabled.

In a fresh Python environment with the stated interpreter, the dependency can be installed using the first command. Skip it when the dependency is already present.

~~~powershell
python -m pip install -r timed/requirements.txt
.\timed\build.cmd
python -I -B timed/run.py --smoke
~~~

The self-contained smoke test uses four identical ten-unit regular jobs on one machine, with nine other machines idle. It exercises both DLLs, all six arms, a CP-SAT solve, packet serialization, independent replay and the two scoring rules. The common insertion has cost 128. A schedule that pauses the last regular job can attain 103. A heavily loaded system can miss the smoke-test deadline. The smoke fixture requires no benchmark input or network connection.

## Fresh timing

Prepare the public inputs using the parent directory instructions. The runner uses the timed section of ../catalog.json and the corresponding ../instances/{key}.txt files. Each worker also needs the public 10-by-5 routing W00_000 from the exact section for one unrecorded warm-up. File digests are checked before the run. Input files use the catalogued zero-based route/class encoding, not unconverted upstream FJS files.

~~~powershell
python -I -B timed/run.py --key W02_000 --out new-one
python -I -B timed/run.py --verify new-one
python -I -B timed/run.py --all --out new-full
python -I -B timed/run.py --verify new-full
~~~

Choose a new output directory for each run. The one-key diagnostic uses a single unpinned process. It retains the original sequence index and seeds. The full study uses four workers, one search thread per run, below-normal process priority, and logical processors 4, 6, 8 and 10. A machine with a different processor layout can use, for example, --cores 0,2,4,6. Such a change affects timing. The full study retains all receipt packs and requires substantial free disk space. Its 400 instances generate 7,200 compressed packs and 43,200 method rows. Empty crossing sets share the N trajectory across A, K, E, U and N, leaving 38,592 distinct timed runs for the catalogued inputs.

### Inputs and order

The common incumbent uses earliest completion, processing time, start time, job index and machine index in that order. Regular due dates equal incumbent completion times. The copied rush job is selected by the two literal SHA-256 prefixes in engine.py. These strings are part of the input generator. The first digest specifies a reference index and the second a nonzero offset. The rush weight is eight and regular weights are one.

The full order starts with sorted timed keys shuffled by Python Random(2026123013). Workers take sequence indices modulo four. Within sequence index i, Random(2026123013+i) shuffles the Cartesian product of widths (1,4,8) and due codes (2,3). Production window multipliers equal width/4 and due factors equal code/2. The solver seed is 121577 + 59*i + 4*width + code. Random(529+seed) shuffles budgets (10000,50000,200000) in microseconds. Random(seed+budget) shuffles the initial arm order AKERUN. Preparation precedes timing. Garbage collection is disabled during each call and restored afterward.

### Implementation map

| Source | Role |
| --- | --- |
| src/wall.cpp | Common no-pause width-one insertion in wall.dll |
| src/live.cpp and src/stream.hpp | Native search in live.dll, timing guards and callbacks |
| src/book.hpp and src/fold.hpp | Head-duration encoding, decoding and the A evaluator |
| src/engine5.hpp and src/special5.hpp | Generic U evaluator and width-one chain repair |
| engine.py | Input generation, CP-SAT model R, native bindings, timed receiver, replay, randomization and checks |
| run.py | Standalone build checks, smoke fixture, worker orchestration, verification and CSV export |

A and U share the implicit representation and outer loop. K preselects and locks a mask. E additionally revisits single-bit flips. N keeps every incumbent start before deployment. R uses the reduced appointment formulation. The other headers and included multi.cpp are transitive dependencies of these two translation units. Compile only wall.cpp and live.cpp. The source manifest gives original file digests and the packaged file digests. Native includes have been flattened. The Python adapter combines selected routines, replaces local import and library paths and omits unrelated experiment drivers. The timed receiver and search parameters are retained.

## Inspect a run

The run.json file records keys, processor assignment, software versions and source, library and catalog digests. Each data/*.pack is a zlib-compressed JSON object with generation parameters, order, per-run metadata, solver-stage records and accepted packets. Read packs with engine.readzip and receipts with engine.decode_receipt. The latter verifies the stored digest. A receipt contains weighted costs, machine timers and a complete physical calendar.

Each run starts after input loading. It times the standing append reconstruction, common insertion, search, replay and receipt creation. The default append action has timestamp zero and requires no new packet. A common insertion may tie the current cost. Later accepted packets must strictly improve it. Only a fully stored receipt strictly before the deadline counts. Strict scoring reverts to the timely common insertion or standing default if the solver returns at or after the deadline.

The runner verifies the packs after timing and exports timed_values.csv in the archived column schema. The independent physical check validates assignments, processing times, precedence, machine capacity, commands and costs for every accepted packet. The --verify command regenerates the states and checks the packs and existing CSV without rerunning any search. It needs the same local environment, binaries and prepared inputs. It also writes the CSV if it is missing. A successful check establishes internal consistency of that new run. It does not establish equality to a historical timing trace.
