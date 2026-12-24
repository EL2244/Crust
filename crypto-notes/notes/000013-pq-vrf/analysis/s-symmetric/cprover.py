"Runs d-symmetric's C prover on Ascon's 128-bit and 136-bit forms, and at the commitment lengths of Theorem B, with its built-in cheats. Times are in ms."
import os, sys; sys.dont_write_bytecode = True; HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.append(HERE+"/../../designs/d-symmetric")
import bench; bench.TMP = HERE+"/build"
def show(label, t):
    print(f"{label}: {t['bytes']} B, {t['proofs']} proofs, {t['flips_accepted']} of {t['flips']} one-bit changes accepted"); assert not t["flips_accepted"]
    print("  times:", {k: t[k] for k in ("keygen", "eval", "work", "trial_ns", "prove", "raw_mean", "verify")}, flush=True)
if __name__ == "__main__":
    ROWS = [("ascon", 832, 9, 112, 17), ("ascon", 840, 9, 112, 17)]*2 + [("ascon", 832, 14, 117, 17), ("ascon", 840, 14, 117, 19), ("ascon", 840, 7, 109, 17)]
    for name, bits, tau, b, com in ROWS:
        show(f"{name} {bits} {tau, b, com}", bench.run(name, bits, 9, [b//tau + (i < b % tau) for i in range(tau)], com, 5 if tau == 7 else 40, -1 if com == 19 else 1))
