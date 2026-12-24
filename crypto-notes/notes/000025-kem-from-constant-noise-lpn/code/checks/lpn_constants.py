"""Constants of the reduction from LPN, in 50-digit decimal floating point.

The letters are those of the paper, and its numerical inequalities are the assertions.
"""
from decimal import Decimal as D, getcontext
getcontext().prec = 50
two = lambda x: D(2) ** D(str(x))
lg = lambda x: D(x).ln() / D(2).ln()
rows, k, dim = 85 * 2**14, 4032, 4352

# The sequential search.
t, theta, eta, Phi, pi = (D(15) / 16)**144, D('0.9'), D('0.95'), 17 * 277, D('0.903')
nu, Lam = D('0.0000667'), 9962
assert two('25.6') * (D(-277) / 12).exp() < D('0.0049')
assert 1 - (-14 * D('0.288')).exp() > D('0.982') and D('0.9951')**17 * D('0.982') > pi
F = 12 - 2 * t.ln(); C = F + Phi + 1
theta1, delta = theta * eta - D('1e-9'), (-F / 2).exp() / theta.sqrt()
beta = 2 * nu * (1 - nu); Gamma = (beta * C).exp(); a = 1 - (1 - pi) * Gamma
left = max((1 - t * a * (1 - z)) * z**-nu for z in (theta1, theta)) + delta * Gamma
miss = (-beta * (Lam - C)).exp()
rho = (delta / t + (1 - theta1 + delta) * (1 - pi)) / ((1 - theta) * pi)
print(f"1/t {1/t:.1f}  a {a:.4f}  slack {1-left:.3e}  no success {miss:.5f}  rho {rho:.4f}")
assert 1 / t < 10868 and a > 0 and left <= 1 and miss < D('0.4985') and rho < D('0.19')
assert (D('0.19') / D('1.19'))**8 < D('1e-6') and 2**25 * t * (1 - theta) * pi > 270

# The two sequences of thresholds, divided by the square root of alpha.
for up, c0, c1, kappa, end in [(1, '0.236', '0.2501', 38, '0.25008'), (0, '1.001', '1.016', 38, '1.0154')]:
    c0, c1 = D(c0), D(c1)
    root = (Lam / (D('0.98') * 2**kappa)).sqrt()
    d, c = root * (D(8) / 7 if up else D(7) / 6), c0
    for _ in range(64): c = d + (c * c + d * d).sqrt()
    print(f"from {c0}  root of I/alpha {root:.7f}  c_64 {c:.6f}")
    assert c < D(end) < c1 and root < D('0.000193') and c1**2 * (1 if up else D('0.5')) < D('0.63')
r = D('0.000193')
assert 2 * r * 7 / 6 < D('0.004') and (D(7) / 8 * 7 / 6)**2 / D('1.004') > 1
assert 2 * r / D('0.236') < D('0.04') and 2 * r / D('0.37') < D('0.01')

# Rare events.
m = rows + 1
print(f"a bucket is not full: exp(-{(D('0.02')*m)**2/(D('2.04')*m):.0f})")
assert (D('0.02') * m)**2 / (D('2.04') * m) > 270 and 144 * 2**25 < 2**33
trials = 14 * (D(16) / 15)**2032 + 1
assert trials < two('193.01')
wrong, right = (D(-2) * 500**2 / 2000).exp(), (D(-2) * 375**2 / 2000).exp()
assert wrong < two(-360) and right < two(-200)

# Cost and memory.
bucket = D('1.02') * 2**66 * m * 4600
per_run = bucket + 2**42
assert 2 * m * 1000 + rows * (144 * (dim + 200) + 20 * dim + 64 * (2 * k + 200)) < 2**42
round_cost = 2**110 * per_run
batches = 2**211 * (dim + 1 + 352 + 300) + 2**36 * 288 * (dim + 200)
trial = 2032**2 * (2033 + 200) + 2032 * (144 * (dim + 200) + 4 * dim) + 2000 * 4 * dim + 144 * 3 * k
assert trial < two('33.5')
finishing = 8 * two('193.01') * two('33.5')
transforms = 8 * 17 * 128 * 2**128 * 2000
memory = 2**110 * (m * (dim - 176 + 1) + 21) + 2**128 * 150 + 2**25 * 144 * (dim + 1) + 2**40
print(f"lg: bucket {lg(bucket):.4f}  round {lg(round_cost):.2f}  batches {lg(batches):.2f}  trial {lg(trial):.2f}"
      f"  finishing {lg(finishing):.2f}  transforms {lg(transforms):.2f}  memory {lg(memory):.3f}")
assert per_run < two('98.62') and round_cost < two(209) and batches < two(224) and transforms < two(154)
assert finishing < two('229.6') and two(209) + two(224) + two(154) + two('229.6') < two('230.1')
assert 2**110 * (m * 4177 + 21) < two('142.44') and memory < two('142.5')
assert two(146) * D(-270).exp() < two(-201)
print("all assertions hold")
