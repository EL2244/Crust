import Words.Rounding
/-! Boundary cases of Decompose and UseHint (Algorithms 36 and 40 of FIPS 204), through the adapters on integers. -/
namespace Words.Rounding
example : [0, 1, 261888, 261889, 8118528, 8118529, 8380416, 8380417].map decompose =
    [(0, 0), (0, 1), (0, 261888), (1, -261887), (15, 261888), (0, -261888), (0, -1), (0, 0)] := by decide +kernel
example : [0, 1, 8118528, 8118529, 8380416].map (useHint true) = [15, 1, 0, 15, 15] := by decide +kernel
end Words.Rounding
