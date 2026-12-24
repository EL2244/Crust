"""Builds main.c in three ways, runs each benchmark five times, and prints the median of the five medians."""
import os, re, subprocess
os.chdir(os.path.dirname(os.path.abspath(__file__))); os.makedirs("build", exist_ok=True)
def bench(flags, parts="", lines=""):
    subprocess.run(f"gcc -O2 {flags} main.c -o build/bench".split(), check=True)
    runs = [subprocess.run(["build/bench", "bench"], check=True, capture_output=True, text=True).stdout.splitlines()[1:] for _ in range(5)]
    for rows in zip(*runs):
        if rows[0][0] != " ":
            if shown := re.match(parts, rows[0]): print(rows[0])
        elif shown and re.match(lines, rows[0][2:]):
            t = sorted(float(r[48:].split()[0]) for r in rows); print(f"{rows[0][:48]} {t[2]:9.3g}  ({t[0]:.3g} to {t[4]:.3g})")
print("Milliseconds on 32-byte messages: the median of five runs' medians (lowest to highest run).")
print("One core, gcc -O2 -march=native. A cold prover starts from its seed.\n")
bench("-march=native")
print("\n== With -DNO_SHORTCUT, so that the verifier computes every gap in 256 bits")
bench("-march=native -DNO_SHORTCUT", "lottery, one beacon", "verify")
print("\n== With -march=haswell, so without AVX-512")
bench("-march=haswell", "Merkle table|chain tree|lottery, one beacon")
