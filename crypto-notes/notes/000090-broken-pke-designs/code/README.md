# The data

`python3 counts.py` prints the counts of the paper, which are stored in `counts.txt`, and `python3 counts.py --tables` writes the two tables of Appendix B into `../tex`. It needs only the standard library. Appendix A of the paper says how the data were collected.

`python3 figures.py` draws the submissions for the README as `../figures/submissions.svg` and for the paper as TikZ in `../tex/fig-submissions.tex`. It needs matplotlib (`python3 -m venv .venv && . .venv/bin/activate && pip install -r requirements.txt`). The stored SVG is lettered in Inter 4.1 (TrueType); with another font only the lettering and its spacing change.

## designs.csv: what happened to each design

| Column | Meaning |
|:-|:-|
| `id`, `sample`, `year`, `name`, `title` | The design. For a proposal, `id` is its ePrint number and `title` is the title of the paper. |
| `grade` | From 1 to 5. Grades 1 to 3 are generic, and 4 and 5 are special. |
| `outcome` | `broken`, `weakened` or `none`. One parameter set is enough for the first two, and the scheme may since have been repaired. `none` means only that we found no such attack reported on ePrint. |
| `attack` | What the source says of the attack: that it is `polynomial` or `quasi-polynomial`, that it was `run` on proposed parameters, or otherwise that it is `practical`. For a broken design it is empty if the source reports a break without a cost. |
| `attack_year` | The year of the first attack that reached the outcome. |
| `source`, `what_happened` | An ePrint paper that gives or reports the attack, and a summary. The paper need not name the design, if it solves exactly the problem that the design says it needs. |
| `flaw`, `flaw_source` | A repairable flaw in the protocol, which does not affect `outcome`. |
| `remark` | A note on a close call. |
| `analyzed` | Whether we found an analysis of the design, or of its exact problem, by anyone but its authors. |
| `family` | One of 29 families, for proposals only. |

## grades.csv: what the graders saw and said

`description` is the text that the two graders were given. It was written by a language model and is left as they saw it, so it is no substitute for the design's own paper. The other columns are their answers, ending in `_1` and `_2`, to the questions in `instructions.txt`. `STRUCT` is the grade. `OTHER_STRUCT` is the grade from another run, for the designs that were graded twice.
