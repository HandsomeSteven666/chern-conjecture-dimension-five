# Lean central-cell geometry checkpoint — 31 December 2026

**Author:** Xiuzhi Yang  
**Status:** AI-assisted incomplete formalization. This is not a complete proof of the five-dimensional spherical Chern conjecture. The original mathematical manuscript is unchanged.

This source-only increment extends [the 30 December checkpoint](../../2026-12-30/central-geometry-stage/README.md) (commit [5771bc5](https://github.com/HandsomeSteven666/chern-conjecture-dimension-five/commit/5771bc5c966be38713c9bcfdc564fd760d4c5231)). It adds 80 verified Lean source modules to its 2,290-module dependency manifest (2,370 total). The named endpoints were checked in the development environment using Lean 4.19.0, `--trust=0`, Mathlib commit `c44e0c8ee63ca166450922a373c7409c5d26b00b`, and only the standard axioms `propext`, `Classical.choice`, and `Quot.sound`. This independently assembled source package has not undergone a fresh end-to-end Lean build.

## Verified scope

- The original rank-two source certificate bank remains at **2,172 of 2,415** selected rows, with 243 explicitly unprocessed. This is a count of certificate rows, not a percentage of the geometric conjecture.
- B01: the ten original normalized source rows are linked to the canonical reconstructed dictionary, then all 15 original literal coefficient columns are verified with the actual graph equality and actual manifold zero-mean theorem. Their 15 per-column global results glue to an arbitrary real weighted polynomial mean. The reconstructed key table has proved graph semantics; its byte identity with the historical output table is not asserted.
- B02: the original ten normalized source rows, original indexed/transpose table and original F00–F14 columns are linked to the original historical joint. The actual wrapper establishes the 15 merged zero-mean results and arbitrary real weighted polynomial mean using the original normalized manifold measure.
- The five blocks B00, B01, B02, B13 and B14 now give **75 distinct actual, merged zero-mean source columns** in the named conditional central-cell theorem `ChernFive.actualCentralA60_exclusion_with_actual_B00_B01Merged_B02_B13_B14`. This is the original a60 cell under its explicit smooth compact immersed hypersurface assumptions, original principal chart, normalized probability measure, and the verified central sign certificate for 37/800 ≤ b ≤ 237/5000. It is conditional: the theorem still requires supplied factor / graph data, the actual local source/Gram/residual coefficient identity, the remaining source mean-zero hypothesis and residual coefficient bounds. Specifically, B03–B12 and the four prefix source rows (IDs 3, 31, 32, 103) still need to be bound to the actual cell expression. The full geometric exclusion, residual estimates and global classification are not established.

The public package contains only verified dependency sources, their SHA-256 records and replay instructions, with no compiled caches, development logs, credentials or unverified draft sources.

## Reproduction

Collect the 27 preceding source ZIPs specified in `SOURCE_PROVENANCE.json` from the 24–30 December checkpoint directories; the preceding [30 December checkpoint](../../2026-12-30/central-geometry-stage/README.md) identifies the earlier 14 baseline volumes and its own 13 volumes. Save this increment and script together.

```sh
python3 replay.py /path/to/preceding-source-zips --prepare-only
python3 replay.py /path/to/preceding-source-zips
```

The first command verifies archive and source SHA-256 hashes and constructs the source tree without invoking Lean. The second command fetches the pinned Mathlib version and replays the dependency order with `--trust=0`. Review the emitted axiom reports and `verified-entrypoints.txt`.

Source volume: [chern5-lean-increment-20261231.zip](chern5-lean-increment-20261231.zip), 80 modules, 360741 bytes, SHA-256 `4d9d9e04bb30ceaa7505bb8b081005f1e0bd17fec4907e9a96d4b19e0bdc6497`.
