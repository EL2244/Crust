import Params
namespace Walk
/-- wallet set: a=4, h=4, w=4, L=96 (91 instance digits), before the 12 grinding bits -/
theorem wallet_q12 (b y) : coverProb 4 256 4096 91 4 id 91 b y ≤ 1 / 2 ^ 147 :=
  certify _ _ _ _ _ _ _ 200 _ rfl monotone_id le_rfl (by decide +kernel) (by decide +kernel) b y
theorem wallet_q13 (b y) : coverProb 4 256 8192 91 4 id 91 b y ≤ 1 / 2 ^ 124 :=
  certify _ _ _ _ _ _ _ 220 _ rfl monotone_id le_rfl (by decide +kernel) (by decide +kernel) b y
#print axioms wallet_q12
#print axioms wallet_q13
end Walk
