import StatelessSigner.SeedNumerics
/-! Numerical figures for the bounds, on their formulas and hypotheses.
The wider hypotheses take the PRF terms, and in win_bound also UD and DSPR, at 165 bits. This is a hypothesis of the
calculation: a term that is multiplied by 2^30 keys needs at least 30 bits more than 128. The PRF's key has 256 bits. -/
set_option exponentiation.threshold 600
namespace HashSigs.NumericFigures
/-- win_bound with hit_chance_std, all terms at 128. -/
theorem win_128 : Reach (1 / 2 ^ 257)
    (3 * (1 / 2 ^ 128 + 2 ^ 30 / 2 ^ 128) + 2 ^ 30 * (18 / 2 ^ 128)) (936 / 10) :=
  reach (1 / 2 ^ 257) (3 * (1 / 2 ^ 128 + 2 ^ 30 / 2 ^ 128) + 2 ^ 30 * (18 / 2 ^ 128)) 936 10
    (1515718 / 1000000 * 2 ^ 93) (by dig) (by dig) (by decide +kernel)
/-- win_bound with hit_chance_std, wider hypotheses. -/
theorem win_wide : Reach (1 / 2 ^ 257)
    (3 * (1 / 2 ^ 128 + 2 ^ 30 / 2 ^ 165) + 2 ^ 30 * (17 / 2 ^ 165 + X30)) (1262 / 10) :=
  reach (1 / 2 ^ 257) (3 * (1 / 2 ^ 128 + 2 ^ 30 / 2 ^ 165) + 2 ^ 30 * (17 / 2 ^ 165 + (7578 / 10000 / 2 ^ 161))) 1262 10
    (1148700 / 1000000 * 2 ^ 126) (by dig) (by dig) (by decide +kernel)
/-- win_bound without the setup value, wider hypotheses. -/
theorem win_plain : Reach (1 / 2 ^ 257)
    (3 * 2 ^ 30 * (1 / 2 ^ 128 + 1 / 2 ^ 165) + 2 ^ 30 * (17 / 2 ^ 165 + X30)) (964 / 10) :=
  reach (1 / 2 ^ 257) (3 * 2 ^ 30 * (1 / 2 ^ 128 + 1 / 2 ^ 165) + 2 ^ 30 * (17 / 2 ^ 165 + (7578 / 10000 / 2 ^ 161))) 964 10
    (1319509 / 1000000 * 2 ^ 96) (by dig) (by dig) (by decide +kernel)
/-- The forgery bound for 2^30 keys, wider hypotheses. -/
theorem forge_wide : Reach (1 / 2 ^ 257)
    (2 ^ 30 * (8 / 2 ^ 128 + 3 / 2 ^ 165 + X23)) (949 / 10) :=
  reach (1 / 2 ^ 257) (2 ^ 30 * (8 / 2 ^ 128 + 3 / 2 ^ 165 + (4087 / 10000 / 2 ^ 128))) 949 10
    (1866067 / 1000000 * 2 ^ 94) (by dig) (by dig) (by decide +kernel)
end HashSigs.NumericFigures
