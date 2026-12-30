# Edition, sources and reproducibility

**Comparison edition 1.0 · HR-11 reading tables · HR-P02 proof corpus**

## The text on the left

G. W. F. Hegel, *Grundlinien der Philosophie des Rechts oder Naturrecht und Staatswissenschaft im Grundrisse*, Berlin, Nicolaische Buchhandlung, title page dated 1821. The preface is signed in Berlin on 25 June 1820. Compare [PDF page 2](https://hegel.net/hegelwerke/Hegel1821-Grundlinien_der_Philosophie_des_Rechts.pdf#page=2), [page 26](https://hegel.net/hegelwerke/Hegel1821-Grundlinien_der_Philosophie_des_Rechts.pdf#page=26) and the [printed corrections on page 380](https://hegel.net/hegelwerke/Hegel1821-Grundlinien_der_Philosophie_des_Rechts.pdf#page=380).

- [Hegel.net facsimile](https://hegel.net/hegelwerke/Hegel1821-Grundlinien_der_Philosophie_des_Rechts.pdf) · [local copy](Hegel-1821.pdf) · 380 PDF pages · 14,932,159 bytes
- SHA-256 `510332256dc68dd5dfc134d43ceddde4362b8bf5518432edb8888c2e770725ef`
- [Locations.tsv](Locations.tsv) gives printed page, PDF position and the starting point in PDF points for each entry. Page counts start at one. The guide uses a margin indicator for the approximate vertical position. A passage, remark or footnote can continue past the next heading.
- [Notes.tsv](Notes.tsv) preserves the Chinese apparatus and [Apparatus.csv](Apparatus.csv) gives English notes. FN01–FN10 address ten footnotes. ER01–ER12 point from the printed errata to their affected pages. The displayed facsimile retains the printed words.

Read the page images when the embedded OCR misreads Fraktur. The displayed images are reduced, high-contrast copies of the scan. Consult the PDF for fine detail. The two copies of the number 380 arise independently. The guide has 20 editorial units for the preface and 360 numbered sections. Multiple sections can begin on one scanned page.

## The text on the right

The English guide, working titles, examples and Chinese editorial notes are commentary. The English questions often press an objection that Hegel does not raise himself. They should be cited as interpretations. The original German work is in the public domain. This edition includes no full modern translation.

[Grundlinien.de](https://grundlinien.de/) supplies a convenient second way to locate the German. Read the editors’ [note on their text](https://grundlinien.de/hinweise/) before treating a spelling or a correction as evidence from 1821. [Concordance.csv](Concordance.csv) retains the earlier project’s block counts and hashes. T marks running text, R the remark blocks and N smaller notes. The extraction categories do not settle authorship. The linked modern transcription stays on its host.

The optional [read_de.py](read_de.py) accepts local compressed snapshots that a reader already holds and requires lxml. Run `python3 read_de.py WEB_FOLDER NEW_OUTPUT.csv` to extract a separate set of fingerprints. The historical snapshots are outside this distribution. Live edits and changes in page markup can change a digest. The proof audit checks the recorded crosswalk without fetching external pages.

## Reconstructing the argument

A formal model needs a bridge between the words and the objects in its definitions. For §67 the bridge treats the union of sold slots as a test of aggregate time. For §279 a single binary result is a deliberately narrow reading of unity of decision. Both bridges invite criticism. A successful proof settles the implication conditional on the stipulated definitions.

The nine Lean files are byte-for-byte copies of the original study’s proof sources. Their original header comments refer to the wider study. This release presents the crosswalk, cases in the annotations, proofs and verification materials. The nine companion Python checkers have distinct filenames so they can run in one directory. The table [Original-index.csv](Original-index.csv) preserves the earlier Chinese index and its historical relative paths. Use [Proofs.csv](Proofs.csv) for the filenames in this distribution.

- Original index SHA-256 `180aa6a7ca6282084b2d2cee6c46d3d23b0dfc3470e3f6e22e6688941435df19`
- [Primary-zh.csv](Primary-zh.csv) records the original table for T001–T144. The supplementary 87 results keep their own series. The public proof graph includes all nine files.
- [Verification.txt](Verification.txt) is the output of the full run using Lean 3.42.1, commit `68455b087d87`, on Linux, without the optional manifest line. The [release archive](https://github.com/leanprover-community/lean/releases/download/v3.42.1/lean-3.42.1-linux.tar.gz) used here had SHA-256 `a07ba9d459204ae21f3d873e950318f84e5aec4e4ac69b1d86ff7c93e9941e7d`. Machine-specific log details may vary.
- [verify.py](verify.py) uses Python’s standard library. The run includes finite enumerations, proofs, dependency inspection and negative controls. Expected rejections of deliberately changed statements have their own labels. No result is credited for the number of enumerated cases.
- [SHA256SUMS](SHA256SUMS) checks the distributed payload. It detects byte changes relative to this copy of the manifest. For a trusted reference, pin the revision from which you obtained the manifest.

## Reading behind the models

- **Allocation.** P. Hall, [“On Representatives of Subsets”](https://doi.org/10.1112/jlms/s1-10.37.26), 1935. For earlier formal work see Alena Gusakov, Bhavik Mehta and Kyle A. Miller, [“Formalizing Hall’s Marriage Theorem in Lean”](https://arxiv.org/abs/2101.00127), 2021. The present shortage-witness formulation is developed in [Right.lean](Right.lean#L832).
- **Social choice.** Amartya Sen, [“The Impossibility of a Paretian Liberal”](https://doi.org/10.1086/259614), 1970. [T091](Proofs.md#t091) examines an explicit preference profile. The next three results vary its constraints.
- **The working day.** [3 & 4 Will. IV, c. 103](https://www.legislation.gov.uk/ukpga/Will4/3-4/103/pdfs/ukpga_18330103_en.pdf#page=3), sections VIII and X, and [UK Parliament’s historical overview](https://www.parliament.uk/about/living-heritage/transformingsociety/livinglearning/19thcentury/overview/factoryact/). The six-day arithmetic deliberately omits age thresholds, silk mills, stoppages, breaks, enforcement and other statutory conditions.
- **Galileo.** For FN09 compare [Museo Galileo, Villa Il Gioiello](https://catalogue.museogalileo.it/indepth/VillaGioiello.html) and [Rice University, Galileo Timeline](https://galileo.library.rice.edu/chron/galileo.html), especially the restrictions after December 1633.
- **Related work on law and formal checking.** [OdeenChang, cn-law-lean](https://github.com/OdeenChang/cn-law-lean) is a separate project. The proof files here use Lean 3 core without external imports.
- **Further reading.** [Bibliography.tsv](Bibliography.tsv) lists 223 records from the broader study, including primary materials, scholarship and historical cases. These are bibliographic records, with some alternate access points for the same work. The list makes no claim that every URL remains live.

## Rebuilding the reader

For normal reading use the included files unchanged. For development, use a copy. Run `python3 build_reader.py` to regenerate `Comparison.md`, `Proofs.md` and `Reader-data.js` from the tables and nine sources. The script needs only Python 3.10 or later. The reader loads local scripts and has no analytics or network dependency.

The optional `python3 render_pages.py` regenerates the two page bundles from the unchanged PDF. This conversion used PyMuPDF 1.26.6 and Pillow 13.0.0. Differences between renderers or compression libraries can change output bytes. Neither conversion is needed to run Lean.

For the optional offline browser test, install Playwright for Python and its Chromium runtime, then run `python3 test_reader.py`. The test opens the local edition with network access disabled. See [Reader-test.txt](Reader-test.txt) for the recorded result.
