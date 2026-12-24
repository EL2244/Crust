import Theorems.Rfc9380.Field
import Theorems.Curve.Primality

/-! Sections 2.1 and 8.8: the primes of BLS12-381. The text gives `p` and the BLS parameter `x`. The order `r` and the
two cofactors are polynomials in `x`. -/
namespace Standards.Rfc9380

/-- G.3: the BLS parameter. -/
def BLS12381.x : ℤ := -0xd201000000010000

/-- 2.1: the order of the groups G1 and G2, and their cofactors. -/
def BLS12381.r : ℕ := (x ^ 4 - x ^ 2 + 1).toNat
def BLS12381G1.h : ℕ := open BLS12381 in ((x - 1) ^ 2 / 3).toNat
def BLS12381G2.h : ℕ := open BLS12381 in
  ((x ^ 8 - 4 * x ^ 7 + 5 * x ^ 6 - 4 * x ^ 4 + 6 * x ^ 3 - 4 * x ^ 2 - 4 * x + 13) / 9).toNat

namespace BLS12381

private def certificate : List (ℕ × ℕ × List ℕ) :=
  [(r, 7, List.replicate 32 2 ++
    [3, 11, 19, 10177, 125527, 859267, 906349, 906349, 2508409, 2529403, 52437899, 254760293, 254760293]),
  (254760293, 2, [2, 2, 63690073]), (63690073, 7, [2, 2, 2, 3, 2653753]), (52437899, 2, [2, 43, 609743]),
  (2653753, 5, [2, 2, 2, 3, 110573]), (2529403, 2, [2, 3, 23, 18329]), (2508409, 11, [2, 2, 2, 3, 3, 3, 3, 7, 7, 79]),
  (906349, 2, [2, 2, 3, 47, 1607]), (859267, 2, [2, 3, 3, 47737]), (609743, 5, [2, 7, 97, 449]),
  (262069, 6, [2, 2, 3, 21839]), (125527, 5, [2, 3, 20921]), (110573, 3, [2, 2, 7, 11, 359]),
  (47737, 5, [2, 2, 2, 3, 3, 3, 13, 17]), (21839, 11, [2, 61, 179]), (20921, 3, [2, 2, 2, 5, 523]),
  (18329, 3, [2, 2, 2, 29, 79]), (11953, 5, [2, 2, 2, 2, 3, 3, 83]), (10177, 7, [2, 2, 2, 2, 2, 2, 3, 53]),
  (2713, 5, [2, 2, 2, 3, 113]), (1607, 5, [2, 11, 73]), (523, 2, [2, 3, 3, 29]), (449, 3, [2, 2, 2, 2, 2, 2, 7]),
  (359, 7, [2, 179]), (179, 2, [2, 89]), (113, 3, [2, 2, 2, 2, 7]), (97, 5, [2, 2, 2, 2, 2, 3]),
  (89, 3, [2, 2, 2, 11]), (83, 2, [2, 41]), (79, 3, [2, 3, 13]), (73, 5, [2, 2, 2, 3, 3]), (61, 2, [2, 2, 3, 5]),
  (53, 2, [2, 2, 13]), (47, 5, [2, 23]), (43, 3, [2, 3, 7]), (41, 6, [2, 2, 2, 5]), (29, 2, [2, 2, 7]),
  (23, 5, [2, 11]), (19, 2, [2, 3, 3]), (17, 3, [2, 2, 2, 2]), (13, 2, [2, 2, 3]), (11, 2, [2, 5]), (7, 3, [2, 3]),
  (5, 2, [2, 2]), (3, 2, [2]), (2, 1, [])]

private theorem prime {n : ℕ} (h : n ∈ certificate.map (·.1)) : n.Prime := pratt_sound (by decide +kernel) n h

/-- 2.1. -/
theorem prime_r : r.Prime := prime (by decide +kernel)

/-- 8.8.1. -/
theorem prime_p : p.Prime :=
  ecppStep_sound (a := 0) (by decide +kernel) prime_r
    (x := 0x980f9cf243655c6ca509ca57b20c178beceef30d6f0ce38e59fb67363d08129332a94064cb70424c656db8654ef01ee)
    (y := 0x142bd633ca218f1d5da8baa0aa6e8d61e7b84e231b06f3cb858825c8c6511dd82c23f5da1222ddd7dbce37d2c5c5bbb2)

instance : GF.OddPrime p := ⟨prime_p, by decide +kernel⟩
instance : Fact (3 < p) := ⟨by decide +kernel⟩
instance : Fact ¬IsSquare (-1 : GF p) := ⟨GF.not_isSquare (by decide +kernel)⟩

/-- The largest prime factor of the cofactor of G2. -/
def c : ℕ := BLS12381G2.h / (13 ^ 2 * 23 ^ 2 * 2713 * 11953 * 262069)

private theorem prime_c : c.Prime :=
  ecpp_sound (r := 88) (by decide +kernel) (l := [
    (0x4be1f12b8be2edfcc4e48ff7cef23b23209c10057f0d9aa5c99066c5dac30bcc7ea33b1e39add4a080b3aee7f0a8ec25cf2206f2e023b147,
     0x7f490e861e87cee8474b0d4355b8ce0fc28dfccc55ea3dfec655e3782ba7a8f30d86cf45e13a374a1618565a44450509c6dd632e8f751a4a,
     0x46cdd2a73ee307c905ba4de5176bdd7ffa5f21466f5cb9cccbc4bfb3e6d5c1b5acafc16f7933e5688371537b0e0d8c9d024941e8d0ab1763,
     0x471e2a3d594561900435c315a29ba55b7fcf5903820b25eb836e4bb50e72d2eb5161be30662e69ffb27094640176ffc26d),
    (0x5,
     0x2a8ea3629e04863b69ab2313ee0e819cb840195bbd9d218efd6ff8fd7fd24e1c28126cc5951da72cf710b64cd92c3bf398,
     0x5055e2e7806dd1567337b81e62ff12955e50d24ee0cae980257ee18cbf0bf677ecab8a062ae27b6290c8f8b2447f9b9c2,
     0x1501c64e70824809a9b1b75b1d3cf61eb7f5b545c0126f02fa4569f685ddd893f800d96456ea48de1881),
    (0xc0ae5fc06b2000c63608312f82c4c6ec4c06ae6ad37ff97251e8f4f8772e5f1425c0f1c313389fcc4be,
     0xac372ed345bce9faf290d65c6faf70f0d5bc317e3d593b06972aed5796e9e0d6afa5c149a65912b838f,
     0x908d82146f7aeeb9a1c0c6a86f421d54a4b3ecf0c28a932ec2efcbb93ca96a6fb1e648427d01705e42f,
     0x69528197fdc48b8aeb85aced085fb32fec46e5947161428486020c3c0889e7af3659),
    (0x45a91ca15ceab35099380cd74ccfdf125cb3e35bec0fc0542579cfbc86162f7fb118,
     0x3e5e023839588bd9d4762ce3584320f7504117ab06d31a8af060125fcbc3a6cdbbf3,
     0x110c8d188ea76176a00bd7d44af555e2c5dcd0a0e1b865f2e7743199b9e53980906b,
     0x9bffb8bd5d98bea43053a260130013ae413130ff0797f99705),
    (0x1841ecc2ce461b3f7c93e11159aa19d47407a4a3aff1748cce,
     0x850736195035bdd1d3125ad8af9922ab19593d748cddc7997c,
     0x37d201c018bcb81d6e4175edc148e635e4565ff4a6133c19cf,
     0x52497ee3e211735455b1c7b2c530ebcf9cf),
    (0x52497ee3e211735455b1c7b2c437784909f,
     0x3ed6f703e8207cf191aaaeef4dfd134af73,
     0x23756240e55bb5f4e75504c826dede3c3a6,
     0x521350d866acc7d2408209),
    (0x1552cab3585a8fc3fd2f1f, 0x39b8112ce67cf072bda2c4, 0x514e7c29858d8831ee5cff, 0x1a295463d515),
    (0x9e47a38f2da, 0xe14a80dd18a, 0x165175c95b5f, 0xad2a83),
    (0x2634ff, 0x7e7857, 0x6074ea, 0x1ead)])

/-- 2.1: the prime factors of the cofactors. -/
theorem cofactors :
    BLS12381G1.h = 3 * 11 ^ 2 * 10177 ^ 2 * 859267 ^ 2 * 52437899 ^ 2 ∧
    BLS12381G2.h = 13 ^ 2 * 23 ^ 2 * 2713 * 11953 * 262069 * c ∧
    ∀ l ∈ [3, 11, 10177, 859267, 52437899, 13, 23, 2713, 11953, 262069, c], l.Prime := by
  refine ⟨by decide +kernel, by decide +kernel, fun l hl => ?_⟩
  by_cases e : l = c
  · exact e ▸ prime_c
  · exact prime (by revert l; decide +kernel)

end BLS12381
end Standards.Rfc9380
