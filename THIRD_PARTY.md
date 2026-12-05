# Third-party credits and notices

The root license covers original Flow8 code. Retain the following notices when redistributing the corresponding files.

| Included source | Origin and scope | Notice |
| --- | --- | --- |
| [FactorKit](Flow8/FactorKit/) | Juan Pablo Traverso Gianini's formalization of Tutte's factor theorem, adapted in Flow8. [Upstream revision](https://github.com/jtraverso/tutte-f-factor/tree/dc3bbce463c80c499d3e9fa072d13f9145d907d0) | [Apache-2.0 license](Flow8/FactorKit/LICENSE) and individual file headers |
| [LinkageMenger.lean](Flow8/DevosSeed/LinkageMenger.lean) | Meta Platforms, Inc. and affiliates. Port of the [ATLAS Menger source](https://github.com/deicyde/atlas-lean/blob/bbef716f89863df0205ca6a4cbb8512e5c894d09/MathlibExt/Combinatorics/Graph/MengerVertex.lean) | [Full ATLAS notice](Flow8/DevosSeed/ATLAS-LICENSE), including its statement concerning use for machine learning |
| [SeymourSixFlow](SeymourSixFlow/) | Vendored Lean sources from [IIIS Lean](https://github.com/iiis-lean/SeymourSixFlow), whose development follows Matt DeVos and Kathryn Nurse. The nested publication documentation describes the upstream release. | [NOTICE](SeymourSixFlow/NOTICE), [licenses](SeymourSixFlow/LICENSES/), [code license](SeymourSixFlow/LICENSE), and [citation](SeymourSixFlow/CITATION.cff) |

Lake fetches [mathlib](https://github.com/leanprover-community/mathlib4) and [GraphMinor](https://github.com/mahdi-jfri/GraphMinor) at the revisions in [lake-manifest.json](lake-manifest.json). The [proof map](ProofMap.md) gives the mathematical references for the results used by the formalization.
