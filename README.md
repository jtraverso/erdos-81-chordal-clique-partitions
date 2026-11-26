# Clique partitions and chordal structure — Papers I–VI and series notes

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.21273143.svg)](https://doi.org/10.5281/zenodo.21273143)

Juan Pablo Traverso Gianini's series studies how fractional packing bounds become exact graph decompositions, what prevents their realization, and what near equality reveals about a graph and its partitions. Erdős Problem #81 motivates the first part of the series; the later papers develop questions of realizability, local optimality and stability.

La serie estudia cómo transformar cotas fraccionales de empaquetamiento en descomposiciones de grafos, qué obstruye esa realización y qué revela la casi igualdad sobre un grafo y sus particiones. El problema 81 de Erdős motiva la primera parte; los trabajos posteriores desarrollan cuestiones de realizabilidad, optimalidad local y estabilidad.

## The mathematical route / Recorrido matemático

| Work | Main question and contribution | Current edition |
|---|---|---|
| [I — Fractional profiles](preprints/PAPER_I/README.md) | Reduce mixed neighborhood profiles in split graphs to a fixed finite linear program. | v1.4, editorial revision |
| [II — Fractional extremizers](preprints/PAPER_II/README.md) | Identify the exact fractional chordal extremum by admissible copies and complete-split terminal graphs. | v1.3, editorial revision |
| [III — Integral split partitions](preprints/PAPER_III/README.md) | Construct clique partitions with sharp quadratic coefficient and linear error for split graphs. | v1.6, editorial revision |
| [IV — Quantitative stability](preprints/PAPER_IV/README.md) | Obtain chordal and rooted-defect bounds, and control graphs and near-optimal partitions with a common root. | v1.24.1, navigation correction |
| [V — Colorability and realizability](preprints/PAPER_V/README.md) | Separate conflict colouring from realization in resource-dominated packing relaxations. | Preprint 1.0 |
| [VI — Exact local partitions](preprints/PAPER_VI/README.md) | Determine optimal clique-partition counts under local perturbations, with prescriptions and structural consequences. | Preprint 1.0 |

The connections are mathematical, not a requirement to read every earlier result first. Papers I–II explain fractional profiles and extremal structure; III–IV add integral constructions and stability. Paper V abstracts transfer mechanisms, while VI gives exact local constructions. Each manuscript states its actual inputs and attribution.

Las conexiones no obligan a leer toda la serie antes de abordar un resultado. I–II estudian perfiles fraccionales y estructura extremal; III–IV añaden construcciones integrales y estabilidad. V formula mecanismos de transferencia y VI ofrece construcciones locales exactas. Cada artículo identifica sus dependencias y atribuciones.

## Two connecting notes / Dos notas de conexión

- [Note I — From realizability certificates to the Erdős 81 bound](series_notes/NOTE_I_ERDOS81_TRANSFER/README.md) organizes part of the route of IV through V's transfer framework. It retains the inputs and their attribution, without claiming a new priority result for Erdős #81.
- [Note II — Exact stability for nearly extremal chordal clique partitions](series_notes/NOTE_II_CHORDAL_STABILITY/README.md) combines the structural input of IV with the local formula of VI.

## Read the series / Leer la serie

- [Bilingual HTML guide](index.html) · [Browser preview](https://htmlpreview.github.io/?https://github.com/jtraverso/erdos-81-chordal-clique-partitions/blob/main/index.html).
- Each paper page links its English and Spanish PDF, LaTeX and Markdown. All six papers and the two notes have separate formalization companions. Papers I–III now follow the editorial layout of IV; their Lean freezes remain unchanged.
- [Publication index](PUBLICATION_INDEX.json) · [Citation guide](CITATION.md).
- [Current editions on aiXiv / Ediciones actuales en aiXiv](publication/aixiv/README.md).

## Palomar registry / Registro Palomar

The Lean formalizations of Papers I–VI and of Notes I–II are registered in [Palomar](https://palomar-registry.org), a registry of Lean-verified results that rebuilds the sources, checks the stated theorems against a Mathlib-only challenge file and replays the proofs in independent kernels.

| Work | Palomar | Lean source |
|---|---|---|
| Paper I | **Registered** as [PALOMAR-2026-10-28-000028](https://palomar-registry.org/entry.html?id=PALOMAR-2026-10-28-000028&version=2) (version 2, 29 October 2026) · [archived copy](https://github.com/PalomarArchive/jtraverso--erdos81-fractional-split-profiles--2f8b880d7704/tree/palomar/PALOMAR-2026-10-28-000028-v2/f8690bcba57bddc5deefd8626f5b07e0d63e6086) | [jtraverso/erdos81-fractional-split-profiles @ f8690bc](https://github.com/jtraverso/erdos81-fractional-split-profiles/tree/f8690bcba57bddc5deefd8626f5b07e0d63e6086) |
| Paper II | **Registered** as [PALOMAR-2026-10-29-000004](https://palomar-registry.org/entry.html?id=PALOMAR-2026-10-29-000004&version=1) (version 1, 29 October 2026) · [archived copy](https://github.com/PalomarArchive/jtraverso--erdos81-complete-split-extremizers--398c83aea952/tree/palomar/PALOMAR-2026-10-29-000004-v1/7961c3aba6062b03de3df28f42d339c1aec145d8) | [jtraverso/erdos81-complete-split-extremizers @ 7961c3a](https://github.com/jtraverso/erdos81-complete-split-extremizers/tree/7961c3aba6062b03de3df28f42d339c1aec145d8) |
| Paper III | **Registered** as [PALOMAR-2026-10-29-000006](https://palomar-registry.org/entry.html?id=PALOMAR-2026-10-29-000006&version=1) (version 1, 29 October 2026) · [archived copy](https://github.com/PalomarArchive/jtraverso--erdos81-split-clique-partitions--91b4db9f18d8/tree/palomar/PALOMAR-2026-10-29-000006-v1/a98dfa413428b3c532174575a39f89eb32b268b8) | [jtraverso/erdos81-split-clique-partitions @ a98dfa4](https://github.com/jtraverso/erdos81-split-clique-partitions/tree/a98dfa413428b3c532174575a39f89eb32b268b8) |
| Paper IV | **Registered** as [PALOMAR-2026-11-01-000021](https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-01-000021&version=2) (version 2, 3 November 2026) · [archived copy](https://github.com/PalomarArchive/jtraverso--erdos81-chordal-quantitative-stability--77dfe98a72ff/tree/palomar/PALOMAR-2026-11-01-000021-v2/39104cffdbc26ee96eeb9091d9f75bfecf6d540e) | [jtraverso/erdos81-chordal-quantitative-stability @ 39104cf](https://github.com/jtraverso/erdos81-chordal-quantitative-stability/tree/39104cffdbc26ee96eeb9091d9f75bfecf6d540e) |
| Paper V | **Registered** as [PALOMAR-2026-11-01-000020](https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-01-000020&version=1) (version 1, 1 November 2026) · [archived copy](https://github.com/PalomarArchive/jtraverso--erdos81-colorability-realizability-defects--59ae4ccb591d/tree/palomar/PALOMAR-2026-11-01-000020-v1/0c2f7dff52e5c578f39191c4905dd12248e7bb9a) | [jtraverso/erdos81-colorability-realizability-defects @ 0c2f7df](https://github.com/jtraverso/erdos81-colorability-realizability-defects/tree/0c2f7dff52e5c578f39191c4905dd12248e7bb9a) |
| Paper VI | **Registered** as [PALOMAR-2026-11-01-000006](https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-01-000006&version=1) (version 1, 1 November 2026) · [archived copy](https://github.com/PalomarArchive/jtraverso--erdos81-optimal-clique-partitions--2ba058ab4ee3/tree/palomar/PALOMAR-2026-11-01-000006-v1/719e39baf9d0e356a13f6bfe36b60b4ad5e910d6) | [jtraverso/erdos81-optimal-clique-partitions @ 719e39b](https://github.com/jtraverso/erdos81-optimal-clique-partitions/tree/719e39baf9d0e356a13f6bfe36b60b4ad5e910d6) |
| Notes I and II | **Registered** as [PALOMAR-2026-11-01-000022](https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-01-000022&version=1) (version 1, 1 November 2026) · [archived copy](https://github.com/PalomarArchive/jtraverso--erdos81-series-notes--4dbca61df10f/tree/palomar/PALOMAR-2026-11-01-000022-v1/01be11e33fc4f416d5ef5df4d71aec936bc48023) | [jtraverso/erdos81-series-notes @ 01be11e](https://github.com/jtraverso/erdos81-series-notes/tree/01be11e33fc4f416d5ef5df4d71aec936bc48023) |

*En español:* las formalizaciones en Lean de los seis artículos y de las dos notas están registradas en Palomar (Artículo I: PALOMAR-2026-10-28-000028; Artículo II: PALOMAR-2026-10-29-000004; Artículo III: PALOMAR-2026-10-29-000006; Artículo IV: PALOMAR-2026-11-01-000021; Artículo V: PALOMAR-2026-11-01-000020; Artículo VI: PALOMAR-2026-11-01-000006; Notas I y II: PALOMAR-2026-11-01-000022).

## Formal sources and audit evidence / Fuentes formales y evidencias

Papers I v1.4, II v1.3 and III v1.6 are editorial revisions released together. Their individual changelogs, formal companions and internal editorial audits are linked from each paper page. No Lean/Lake rebuild was performed.

The papers have distinct frozen source packages and recorded audit scopes. Paper IV v1.24 reorganized exposition and document organization; its Lean freeze remains `piv-v12-fb459343d234`. The [editorial changelog](preprints/PAPER_IV/CHANGELOG_v1.24.md), [new internal editorial audit](preprints/PAPER_IV/02_validation/01_INTERNAL_AUDITS/run_v1.24_editorial_release/10_REPORT/FINAL_INTERNAL_AUDIT_REPORT.md) and [unchanged formal sources](https://github.com/jtraverso/erdos-81-chordal-clique-partitions/tree/ef31294ad67dfe3f44bc47cec4791c836f55e8aa/preprints/PAPER_IV/05_formalization) distinguish the new documents from the existing kernel evidence.

The preprints and documented AI-assisted reviews are not human peer review. Formal checking, written-proof review and bibliographic comparison have different scopes. Each package records those limits; a successful compilation does not establish historical priority.

Los preprints y sus revisiones asistidas por IA no equivalen a revisión humana por pares. La comprobación formal, la revisión de pruebas escritas y la comparación bibliográfica tienen alcances distintos, documentados por cada trabajo.

## Editions, citation and licenses / Ediciones, citas y licencias

The [current 32-PDF collection](https://doi.org/10.5281/zenodo.23479507) includes Paper IV v1.24.1 and all current articles and companions. The [preceding version 8](https://doi.org/10.5281/zenodo.23478825) preserves the earlier IV PDFs. [Coordinated GitHub release](https://github.com/jtraverso/erdos-81-chordal-clique-partitions/releases/tag/series-editorial-2026-10-19). The [preceding 26-PDF collection](https://doi.org/10.5281/zenodo.23476768) includes Paper IV v1.24 and its formal companion. The [series concept DOI](https://doi.org/10.5281/zenodo.21273143) follows the collection. The preceding [24-PDF collection](https://doi.org/10.5281/zenodo.23459196) and the [I–IV snapshot](https://doi.org/10.5281/zenodo.23089131) remain available. Historical manuscripts, source freezes and their audit evidence are retained; identify the paper and version when citing a result. See [CITATION.bib](CITATION.bib) and [CITATION.cff](CITATION.cff).

Zenodo contains individual PDFs; GitHub carries source and evidence packages. [Deposit procedure and receipts](publication/zenodo/README.md). The [publication index](PUBLICATION_INDEX.json) identifies the deposited collection.

Documents are CC BY-NC 4.0. Software retains its applicable licenses, including the author-owned Apache-2.0 releases of V–VI and the notes and the [specific Paper III source-code grant](LEAN_SOURCE_APACHE_2_0_GRANT.md). See [LICENSE.md](LICENSE.md).

## arXiv endorsement


I am preparing to submit this preprint series to arXiv (math.CO) and, as a first-time submitter, I
need an endorsement. If you are an arXiv author eligible to endorse in math.CO, have looked at
these papers, and found that they add value and are appropriate for the category, you can endorse
me at https://arxiv.org/auth/endorse?x=N8V4R6 (endorsement code `N8V4R6`). An endorsement only confirms that the work is suitable for
the subject area; it is not a review or an approval of its results. Thank you.

*En español:* preparo el envío de esta serie de preprints a arXiv (math.CO) y, como es mi primer
envío, necesito un endorsement. Si eres autor de arXiv habilitado para dar endorsement en math.CO,
revisaste estos trabajos y te parece que aportan y son adecuados para la categoría, puedes dármelo
en https://arxiv.org/auth/endorse?x=N8V4R6 (código `N8V4R6`). El endorsement solo confirma que el trabajo es adecuado para el área;
no es una revisión ni una aprobación de sus resultados. ¡Gracias!
