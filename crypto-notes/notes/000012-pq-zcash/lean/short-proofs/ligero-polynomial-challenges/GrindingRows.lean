import ErrorTermCertificates
set_option maxRecDepth 1000000
set_option Elab.async false
namespace LigeroProximity
/-- Every round error after grinding is at most 2^-(lam+1/2). g10 = ten times the last-round grinding bits;
g2, g3, g4 = grinding bits of the rounds with errors w/|K|, 2/|K|, 1/|K|; 707/1000 < 2^-(1/2). -/
def RowGround (lam g10 g2 g3 g4 w h L eta D k e s r q : ℕ) : Prop :=
  (h ≤ L ∧ 2 ≤ D ∧ D ∣ k ∧ e + 1 ≤ k ∧ q + 1 ≤ k ∧ 2 ^ w ≤ r * k * L) ∧
  (w ^ 2 * 2 ^ (2 * lam + 1) ≤ 2 ^ (2 * (D * L + g2)) ∧ 4 * 2 ^ (2 * lam + 1) ≤ 2 ^ (2 * (D * L + g3)) ∧
    2 ^ (2 * lam + 1) ≤ 2 ^ (2 * (D * L + g4))) ∧ 1 ≤ e ∧
  pinError (2^h) r k e s (2 ^ (eta * L)) ≤ 707 / 1000 / 2 ^ lam ∧
  (((2 * k - 2 + s).choose q : ℚ) / (2^h).choose q) ^ 10 / 2 ^ g10 ≤ 1 / 2 ^ (10 * lam + 5)
theorem rowGround_of {lam g10 g2 g3 g4 w h L eta D k e s r q : ℕ} (H :
  (h ≤ L ∧ 2 ≤ D ∧ D ∣ k ∧ e + 1 ≤ k ∧ q + 1 ≤ k ∧ 2 ^ w ≤ r * k * L) ∧
  (w ^ 2 * 2 ^ (2 * lam + 1) ≤ 2 ^ (2 * (D * L + g2)) ∧ 4 * 2 ^ (2 * lam + 1) ≤ 2 ^ (2 * (D * L + g3)) ∧
    2 ^ (2 * lam + 1) ≤ 2 ^ (2 * (D * L + g4))) ∧ 1 ≤ e ∧
  pinErrorC (2^h) r k e s (2 ^ (eta * L)) ≤ 707 / 1000 / 2 ^ lam ∧
  ((ch (2 * k - 2 + s) q : ℚ) / ch (2^h) q) ^ 10 / 2 ^ g10 ≤ 1 / 2 ^ (10 * lam + 5)) :
    RowGround lam g10 g2 g3 g4 w h L eta D k e s r q := by
  obtain ⟨a, b, c, h1, h2⟩ := H
  refine ⟨a, b, c, (pinError_le_C _ _ _ _ _ c _ (by positivity)).trans h1, ?_⟩
  simpa only [ch, ← Nat.choose_eq_descFactorial_div_factorial] using h2
-- r_<bits of soundness per round>_<log2 of the prover's budget>_<log2 of the witness size>.
-- The grid includes sizes and budgets that the page does not tabulate.
theorem r_128_26_16 : RowGround 128 217 7 4 3 16 21 21 2 6 72 32 62 44 8 := rowGround_of (by decide +kernel)
theorem r_128_26_17 : RowGround 128 228 13 10 9 17 21 24 2 5 85 32 56 65 8 := rowGround_of (by decide +kernel)
theorem r_128_26_18 : RowGround 128 223 13 10 9 18 20 20 2 6 108 44 82 122 9 := rowGround_of (by decide +kernel)
theorem r_128_26_19 : RowGround 128 207 13 10 9 19 20 20 2 6 228 81 146 115 10 := rowGround_of (by decide +kernel)
theorem r_128_26_20 : RowGround 128 171 13 10 9 20 20 20 2 6 366 122 212 144 11 := rowGround_of (by decide +kernel)
theorem r_128_26_22 : RowGround 128 224 7 4 3 22 19 21 1 6 834 539 1076 240 14 := rowGround_of (by decide +kernel)
theorem r_128_26_24 : RowGround 128 222 8 4 3 24 18 18 1 7 1785 931 1856 523 19 := rowGround_of (by decide +kernel)
theorem r_128_26_25 : RowGround 128 222 8 4 3 25 18 18 1 7 3815 1608 3003 489 23 := rowGround_of (by decide +kernel)
theorem r_128_26_26 : RowGround 128 224 15 11 10 26 17 17 1 7 4284 1615 2731 922 30 := rowGround_of (by decide +kernel)
theorem r_128_32_16 : RowGround 128 282 25 22 21 16 27 27 2 4 40 24 46 61 5 := rowGround_of (by decide +kernel)
theorem r_128_32_17 : RowGround 128 288 13 10 9 17 27 30 3 4 56 16 24 79 5 := rowGround_of (by decide +kernel)
theorem r_128_32_18 : RowGround 128 279 8 5 4 18 25 25 2 5 105 47 92 100 6 := rowGround_of (by decide +kernel)
theorem r_128_32_19 : RowGround 128 286 8 5 4 19 25 25 2 5 115 51 99 183 6 := rowGround_of (by decide +kernel)
theorem r_128_32_20 : RowGround 128 262 13 10 9 20 24 24 2 5 245 93 179 179 7 := rowGround_of (by decide +kernel)
theorem r_128_32_21 : RowGround 128 285 13 10 9 21 24 24 2 5 310 114 217 282 7 := rowGround_of (by decide +kernel)
theorem r_128_32_22 : RowGround 128 285 18 15 14 22 23 23 2 5 555 188 340 329 8 := rowGround_of (by decide +kernel)
theorem r_128_32_23 : RowGround 128 246 14 10 9 23 24 24 2 5 790 264 476 443 8 := rowGround_of (by decide +kernel)
theorem r_128_32_24 : RowGround 128 287 22 18 17 24 23 28 1 4 1120 796 1590 535 9 := rowGround_of (by decide +kernel)
theorem r_128_32_25 : RowGround 128 285 19 15 14 25 23 23 2 5 1500 456 776 973 9 := rowGround_of (by decide +kernel)
theorem r_128_32_26 : RowGround 128 288 0 0 0 26 23 28 1 5 2690 1491 2980 891 10 := rowGround_of (by decide +kernel)
theorem r_128_32_27 : RowGround 128 285 24 20 19 27 22 22 1 5 3815 2663 5324 1600 12 := rowGround_of (by decide +kernel)
theorem r_128_38_16 : RowGround 128 348 5 2 1 16 30 32 2 4 32 18 34 64 4 := rowGround_of (by decide +kernel)
theorem r_128_38_17 : RowGround 128 341 5 2 1 17 31 32 2 4 56 30 58 74 4 := rowGround_of (by decide +kernel)
theorem r_128_38_18 : RowGround 128 348 5 2 1 18 31 32 2 4 64 34 65 128 4 := rowGround_of (by decide +kernel)
theorem r_128_38_19 : RowGround 128 345 5 2 1 19 32 32 2 4 120 61 120 137 4 := rowGround_of (by decide +kernel)
theorem r_128_38_20 : RowGround 128 344 21 18 17 20 28 28 2 4 204 87 172 184 5 := rowGround_of (by decide +kernel)
theorem r_128_38_22 : RowGround 128 339 13 10 9 22 29 30 2 4 392 146 287 357 5 := rowGround_of (by decide +kernel)
theorem r_128_38_24 : RowGround 128 338 26 22 21 24 27 27 2 4 888 310 584 700 6 := rowGround_of (by decide +kernel)
theorem r_128_38_25 : RowGround 128 308 22 18 17 25 28 28 2 4 1260 434 815 952 6 := rowGround_of (by decide +kernel)
theorem r_128_38_26 : RowGround 128 337 22 18 17 26 28 28 2 4 1788 598 1103 1341 6 := rowGround_of (by decide +kernel)
theorem r_256_26_18 : RowGround 256 214 18 15 14 18 21 27 2 9 162 51 82 60 19 := rowGround_of (by decide +kernel)
theorem r_256_26_20 : RowGround 256 225 9 6 5 20 20 21 2 12 360 118 200 139 23 := rowGround_of (by decide +kernel)
theorem r_256_26_22 : RowGround 256 227 1 0 0 22 19 20 1 13 1183 757 1511 178 33 := rowGround_of (by decide +kernel)
theorem r_256_32_18 : RowGround 256 284 18 15 14 18 26 27 2 9 126 54 106 78 13 := rowGround_of (by decide +kernel)
theorem r_256_32_20 : RowGround 256 281 18 15 14 20 26 27 2 9 306 114 218 127 14 := rowGround_of (by decide +kernel)
theorem r_256_32_22 : RowGround 256 288 11 8 7 22 25 25 2 10 660 231 429 255 16 := rowGround_of (by decide +kernel)
theorem r_256_32_24 : RowGround 256 281 22 18 17 24 24 24 2 10 1590 496 858 440 19 := rowGround_of (by decide +kernel)
theorem r_256_32_25 : RowGround 256 284 10 6 5 25 24 28 1 9 2691 1812 3622 446 21 := rowGround_of (by decide +kernel)
theorem r_256_32_26 : RowGround 256 270 22 18 17 26 23 24 1 10 4280 2949 5895 654 25 := rowGround_of (by decide +kernel)
theorem r_256_38_18 : RowGround 256 331 21 18 17 18 33 40 2 6 108 41 78 61 9 := rowGround_of (by decide +kernel)
theorem r_256_38_20 : RowGround 256 318 5 2 1 20 32 32 2 8 256 117 232 128 10 := rowGround_of (by decide +kernel)
theorem r_256_38_22 : RowGround 256 317 5 2 1 22 31 32 2 8 552 207 410 238 11 := rowGround_of (by decide +kernel)
end LigeroProximity
#print axioms LigeroProximity.r_128_26_16
#print axioms LigeroProximity.r_128_26_17
#print axioms LigeroProximity.r_128_26_18
#print axioms LigeroProximity.r_128_26_19
#print axioms LigeroProximity.r_128_26_20
#print axioms LigeroProximity.r_128_26_22
#print axioms LigeroProximity.r_128_26_24
#print axioms LigeroProximity.r_128_26_25
#print axioms LigeroProximity.r_128_26_26
#print axioms LigeroProximity.r_128_32_16
#print axioms LigeroProximity.r_128_32_17
#print axioms LigeroProximity.r_128_32_18
#print axioms LigeroProximity.r_128_32_19
#print axioms LigeroProximity.r_128_32_20
#print axioms LigeroProximity.r_128_32_21
#print axioms LigeroProximity.r_128_32_22
#print axioms LigeroProximity.r_128_32_23
#print axioms LigeroProximity.r_128_32_24
#print axioms LigeroProximity.r_128_32_25
#print axioms LigeroProximity.r_128_32_26
#print axioms LigeroProximity.r_128_32_27
#print axioms LigeroProximity.r_128_38_16
#print axioms LigeroProximity.r_128_38_17
#print axioms LigeroProximity.r_128_38_18
#print axioms LigeroProximity.r_128_38_19
#print axioms LigeroProximity.r_128_38_20
#print axioms LigeroProximity.r_128_38_22
#print axioms LigeroProximity.r_128_38_24
#print axioms LigeroProximity.r_128_38_25
#print axioms LigeroProximity.r_128_38_26
#print axioms LigeroProximity.r_256_26_18
#print axioms LigeroProximity.r_256_26_20
#print axioms LigeroProximity.r_256_26_22
#print axioms LigeroProximity.r_256_32_18
#print axioms LigeroProximity.r_256_32_20
#print axioms LigeroProximity.r_256_32_22
#print axioms LigeroProximity.r_256_32_24
#print axioms LigeroProximity.r_256_32_25
#print axioms LigeroProximity.r_256_32_26
#print axioms LigeroProximity.r_256_38_18
#print axioms LigeroProximity.r_256_38_20
#print axioms LigeroProximity.r_256_38_22
