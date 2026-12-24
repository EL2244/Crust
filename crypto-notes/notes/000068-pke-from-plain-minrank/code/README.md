# The map of MinRank

`figures.py` draws `../figures/map.svg`, the map of MinRank by number of matrices and rank. The regions come from the lines *K* = *n*/*r* and *K* = (*n*/*r*)², and the program checks that the two arrows run from a case with few matrices to cases with many.

    python3 figures.py

It needs Matplotlib, at the version in `requirements.txt` (`python3 -m venv .venv && . .venv/bin/activate && pip install -r requirements.txt`). The stored figures are lettered in Inter 4.1 (TrueType); with another font only the lettering and its spacing change.
