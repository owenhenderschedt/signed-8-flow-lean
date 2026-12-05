<!-- BEGIN Lean Constellation: project-summary -->
<h1><img src="docs/lean-constellation/assets/lean-constellation-mark.svg" alt="Lean Constellation mark" width="42" align="absmiddle"> Seymour&#x27;s 6-Flow Theorem in Lean</h1>

![status: proved](https://img.shields.io/static/v1?label=status&message=proved&color=0f8f88&style=flat-square) ![Lean: 4.32.0](https://img.shields.io/static/v1?label=Lean&message=4.32.0&color=6b4fbb&style=flat-square) [![LC: Lean Constellation](https://img.shields.io/static/v1?label=LC&message=Lean+Constellation&color=092745&style=flat-square)](https://github.com/iiis-lean/lean-constellation) [![MCP: Lean Toolkit](https://img.shields.io/static/v1?label=MCP&message=Lean+Toolkit&color=e45132&style=flat-square)](https://github.com/iiis-lean/lean-mcp-toolkit)

A Lean 4 formalization of the group-valued form of Seymour's 6-flow theorem and its vertex-rooted strengthening.

## Project status

| Property | Value |
| --- | --- |
| Completion | `graph_proved` |
| Proof availability | `proved` |
| Repository format | `native` |

## Build

```sh
lake build
```

## Public API

This repository exports **13 public declarations** across **4 nodes**.

Browse the [Public API index](docs/lean-constellation/PUBLIC_API.md) for the dependency graph, declaration index, final Lean code, dependencies, and sources. The [public boundary catalog](docs/lean-constellation/PUBLIC_BOUNDARIES.md) documents internal Content-public declarations and Scope propagation.

## About this formalization

This repository formalizes Matt DeVos and Kathryn Nurse, [*A short proof of Seymour's 6-flow theorem*](https://arxiv.org/abs/2307.04768v1), fixed version 1 (6 July 2023).

The development models finite directed multigraphs, cuts, abelian-group flows, nowhere-zero flows and support. Its public theorem `main` formalizes the paper's stronger vertex-rooted statement: in every two-edge-connected directed multigraph, for a chosen vertex, there is a nowhere-zero `ZMod 2 × ZMod 3` flow whose `ZMod 2` support avoids all edges incident with that vertex. The public theorem `Seymour` gives the corresponding group-valued 6-flow result.

The source paper explains the standard Tutte bridge from group-valued flows to integer flows but does not reprove it. This Lean release therefore formalizes the complete group-valued theorem proved in the paper; it does not silently add an external integer-flow equivalence.

The original mathematics is due to Matt DeVos and Kathryn Nurse. IIIS Lean produced this formalization with AI assistance through Lean Constellation. No endorsement by the original authors or independent expert semantic audit is claimed. See [verification and release provenance](VERIFICATION.md).

## Citation

Matt DeVos and Kathryn Nurse, *A short proof of Seymour's 6-flow theorem*, arXiv:2307.04768v1 (2023).

For the Lean implementation, additionally cite this repository; see [CITATION.cff](CITATION.cff).

## Licensing

Lean code and original IIIS Lean documentation are licensed under Apache-2.0; see [LICENSE](LICENSE). The included paper source is licensed under CC-BY-4.0 and retains its original authorship; see [NOTICE](NOTICE) and [source availability](SOURCE_AVAILABILITY.md).

<p align="center">
  <img src="docs/lean-constellation/assets/lean-constellation-mark.svg" alt="Lean Constellation" width="72">
  <br>
  <sub>Generated with <strong>Lean Constellation</strong></sub>
</p>
<!-- END Lean Constellation: project-summary -->

## Publication package

- [Source texts and attribution](SOURCE_AVAILABILITY.md)
- [Publication provenance and export semantics](PUBLICATION_PROVENANCE.md)
- [Published file checksums](publication-files.json)
- [Immutable LC export receipt](lc-export.json)
