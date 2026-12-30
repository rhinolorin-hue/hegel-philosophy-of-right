# I Studied Hegel’s *Philosophy of Right* and, to My Surprise, Found Not a Single Error

**AI assistance.** I used ChatGPT and Codex to help draft the commentary, develop the Lean formalizations, and prepare the verification materials.

**In the final proof files, Lean 3.42.1 accepted 231 named theorems with zero errors and zero warnings in the combined run.** The number tells you what the proof checker accepted. Whether I have understood Hegel is a question you can press on every page.

[Read the comparison](Comparison.md) · [Browse all 231 proofs](Proofs.md) · [Inspect the run](Verification.txt) · [Check the sources](Sources.md)

## Can I sell an hour without selling my life?

In [§67](Comparison.md#67), Hegel distinguishes giving someone limited use of my abilities from surrendering the whole of my productive activity. The distinction seems easy to honor in a single contract. What happens when I sign two?

Imagine that the entire period under discussion consists of two shifts.

| Agreement | Morning | Evening |
| --- | :---: | :---: |
| A | Sold | Free |
| B | Free | Sold |
| Both together | Sold | Sold |

Ask each employer whether the worker still has time of their own. Each can point to a free shift. Now ask the worker to point to one.

The difference is the order of two words, **each** and **some**. If `sell i t` means agreement *i* takes slot *t*, compare the two claims.

```lean
def Limited (sell : I → T → Prop) := ∀ i, ∃ t, ¬ sell i t
def Left    (sell : I → T → Prop) := ∃ t, ∀ i, ¬ sell i t
```

- [T022](Right.lean#L213) proves that a shared free slot gives each agreement a free slot.
- [T024](Right.lean#L223) constructs the two shifts above. Every agreement leaves a slot, yet together they cover all time.
- [T026](Right.lean#L236) shows that even complete coverage need not give any one holder control of every slot.

Look at the [original page, printed p. 69](https://hegel.net/hegelwerke/Hegel1821-Grundlinien_der_Philosophie_des_Rechts.pdf#page=94) and continue onto p. 70. Hegel also talks about the products of one’s activity. The schedule has no variable for those products, for coercion or for legal status. It exposes a gap in one tempting inference. A judgment about slavery needs more than this table.

## Read the book beside the code

Use **Code → Download ZIP**, extract the whole folder and open **[Reader.html](Reader.html)** in a browser. It works offline. GitHub’s file view shows HTML source, so open the extracted file to use the interactive reader.

The reader starts at §67. The margin arrow points to the beginning of the passage in the [complete 1821 German facsimile](Hegel-1821.pdf). Turn the PDF pages independently, expand the original Chinese commentary, or follow a proof to its full Lean source. Press **/** to find a section, a theorem ID or a phrase in English or Chinese.

| A place to start | What to look for |
| --- | --- |
| [Preface, V13](Comparison.md#v13) | What counts as actual in the famous double claim about reason and actuality? |
| [§166](Comparison.md#166) · [T051](Proofs.md#t051) and [T052](Proofs.md#t052) | A division of work can be realized both by fixed roles and by rotation. What picks the people? |
| [§279](Comparison.md#279) · [T135](Proofs.md#t135) | A vote can yield a single decision even when no person always decides. How far does this reach into the argument for monarchy? |
| [§360](Comparison.md#360) · [T112](Proofs.md#t112) | Two histories can end alike and differ on who was protected along the way. What would reconciliation have to preserve? |
| [SD04](Proofs.md#sd04) · [1833 statute, sections VIII and X](https://www.legislation.gov.uk/ukpga/Will4/3-4/103/pdfs/ukpga_18330103_en.pdf#page=3) | Six days can total 48 hours and include a nine-hour day. Check the simplified model against the statutory text. |
| [RY07](Proofs.md#ry07) and [RY15](Proofs.md#ry15) | When can a person choose one successful supplementary filing before learning the decision rule? |

The [English comparison](Comparison.md) gives each preface passage and each numbered section an editorial question or short interpretation. It is a guide to the German text. The [Chinese notes](Reading-zh.csv) preserve the longer reconstructions, cases and objections. The first edition even prints its own [errata on the last page](https://hegel.net/hegelwerke/Hegel1821-Grundlinien_der_Philosophie_des_Rechts.pdf#page=380). The claim in my title is confined to the final formal proofs.

## What exactly was counted?

| Reading method | Numbered sections | Preface passages |
| --- | ---: | ---: |
| Local reconstruction of a particular inference | 30 | 0 |
| Comparison with a related model | 216 | 5 |
| Textual argument | 114 | 15 |
| **Total** | **360** | **20** |

A section can invoke several results. One result can illuminate many sections. Some results are lemmas and some establish counterexamples. **There is no percentage score for Hegel.**

| Source | Subject | Named theorems |
| --- | --- | ---: |
| [Right.lean](Right.lean) | Will, recognition, property, agency, allocation, public decisions and history | 144 |
| [SixDays.lean](SixDays.lean) | Daily and weekly limits in a simplified 1833 case | 7 |
| [Threshold.lean](Threshold.lean) | Reporting hours and comparing scales | 13 |
| [Ledger.lean](Ledger.lean) | What recorded issues and returns conceal | 8 |
| [Rooms.lean](Rooms.lean) | Assignment and renewal | 5 |
| [Routes.lean](Routes.lean) | What must be known before departure | 13 |
| [Gate.lean](Gate.lean) | Cash, travel and closing times | 10 |
| [Window.lean](Window.lean) | When everyone can still reply | 13 |
| [Relay.lean](Relay.lean) | Supplements, decisions and deadlines | 18 |
| **Total** | **Nine independent files** | **231** |

## Run the checks

Use Python 3.10 or later and the community release of [Lean 3.42.1](https://github.com/leanprover-community/lean/releases/tag/v3.42.1). The files use the Lean 3 core and have no explicit imports. Once the tools are installed, the audit runs locally without a package download. If you use elan, the included `lean-toolchain` selects the release. Run the commands in the extracted directory.

```sh
lean --version
lean -j1 -t0 Right.lean
python3 verify.py --release
```

On Windows, use `py -3 verify.py --release`. If Lean is outside your search path, run `python3 verify.py --lean /path/to/lean --release`. To run only the finite examples and index checks, use `python3 verify.py --finite`. That last command does not run Lean.

The full audit checks the nine files individually, reruns the finite tests, tests deliberately broken examples, then checks a combined temporary file. It asks Lean for the axioms of every theorem and extracts **144 direct references** between named results from proof terms. The [recorded run](Verification.txt) includes expected diagnostics from 24 negative controls. The rejected controls are excluded from the 231.

| Axioms reported by Lean for a theorem | Count |
| --- | ---: |
| `no axioms` | 158 |
| `classical.choice` alone | 3 |
| `propext` alone | 16 |
| `classical.choice`, `propext` and `quot.sound` together | 54 |

A result with no axioms can still depend on hypotheses in its statement. [Proofs.csv](Proofs.csv) identifies the declaration, file, starting line, source digest, axiom profile, direct dependencies and section links for every result.

## How to challenge this reading

Pick a passage, identify the inference at issue and read the definitions immediately above the cited theorem. A useful objection might show that an important German term has changed meaning in the model, supply a counterexample to an interpretive bridge, or report a proof that fails to check. For the last kind, include the theorem ID, Lean version and diagnostic.

[Edition notes and sources](Sources.md) · [Passage data](Passages.csv) · [Print locations](Locations.tsv) · [Bibliography](Bibliography.tsv) · [Release checksums](SHA256SUMS)
