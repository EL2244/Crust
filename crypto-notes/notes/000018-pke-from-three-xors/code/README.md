# Small cases

Two scripts run the identities and examples of Part I of [the paper](../pke-from-three-xors.pdf). They are there to be read and played with, and no proof depends on them.

- `python3 garbling.py` runs the low-rank scheme of Section 2 and its reduction, and the labels of Section 3. The reduction is a function that never sees a hidden bit, and the script checks that what it writes down is *T*(*s*) + *E* + τ*K*. Its sizes are arbitrary, since the identities hold for any, except that decryption needs *N* > 8 because the noise has rank up to 4. Both scripts need Python 3, and this one also needs the packages in `requirements.txt`, which `python3 -m venv .venv && . .venv/bin/activate && pip install -r requirements.txt` installs.
- `python3 tables.py` works with tables of 64 entries. It checks the product rule and merging, recovers a product as the majority of its encodings, and shows the leak that the noise has to close.
