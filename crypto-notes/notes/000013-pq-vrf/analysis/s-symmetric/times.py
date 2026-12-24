"Builds the design's C code and times five parameter sets, without touching bench.json. Times are in ms."
import sys; sys.dont_write_bytecode = True
from cprover import bench, show
for name, l, d, tau, b, reps in [("ascon",832,9,9,112,150), ("ascon",832,9,14,117,600), ("ascon",832,9,7,109,20), ("aes-sum",1856,15,7,110,12), ("aes-mode",1152,15,7,110,12)]:
    show(f"{name} {tau} {b}", bench.run(name, l, d, [b//tau+(i < b % tau) for i in range(tau)], 17, reps, 1))
