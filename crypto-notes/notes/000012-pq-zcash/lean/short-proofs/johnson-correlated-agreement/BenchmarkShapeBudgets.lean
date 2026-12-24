import ExceptionalChallengeCount
/-! Kernel-checked round-by-round budget of the benchmark shapes, q = 2^192. -/
namespace CorrAgreeCount
/-- level (k,d,t,g) of a shape with agreement threshold A and certificate (m,B,H) -/
structure Lv where
  (k d t g A m B H : ℕ)
def q : ℕ := 2 ^ 192
def Lv.n (v : Lv) : ℕ := v.t * 2 ^ v.d
def ksum (r : List Lv) : ℕ := (r.map (·.k)).sum
/-- degree bound of a level followed by the levels r (partial cube) -/
def degD (nfin : ℕ) (r : List Lv) : ℕ := nfin * 2 ^ ksum r - 1
/-- list size of the first level of the list; 1 for the final vector -/
def listL (nfin : ℕ) : List Lv → ℕ
  | [] => 1
  | v :: r => v.n * (v.A - degD nfin r) / (v.A ^ 2 - v.n * degD nfin r)
/-- One level: certificate, side conditions, fold error N/(q-1)+2L/q, query error 2^-g(((A-1)/n)^t+(t+1)L'/q),
zeta error C(L',2) 2^mm / q of the next level (mm = log length of this level's message), each at most 2^-lam. -/
def LevelOK (lam : ℕ) (v : Lv) (D L L' mm : ℕ) : Prop :=
  Cert v.n D v.A v.m v.B v.H ∧ D < v.A ∧ 2 ≤ v.A ∧ v.A ≤ v.n ∧ v.n * D < v.A ^ 2 ∧
  (bound v.n D v.A v.B v.H * q + 2 * L * (q - 1)) * 2 ^ lam ≤ q * (q - 1) ∧
  ((v.A - 1) ^ v.t * q + (v.t + 1) * L' * v.n ^ v.t) * 2 ^ lam ≤ 2 ^ v.g * (v.n ^ v.t * q) ∧
  L' * (L' - 1) / 2 * 2 ^ mm * 2 ^ lam ≤ q
instance (lam v D L L' mm) : Decidable (LevelOK lam v D L L' mm) := by unfold LevelOK; infer_instance
def LevelsOK (lam nfin mfin : ℕ) : List Lv → Prop
  | [] => True
  | v :: r => LevelOK lam v (degD nfin r) (listL nfin (v :: r)) (listL nfin r) (mfin + ksum r) ∧ LevelsOK lam nfin mfin r
instance decLevels (lam nfin mfin) : ∀ l, Decidable (LevelsOK lam nfin mfin l)
  | [] => isTrue trivial
  | _ :: r => by unfold LevelsOK; exact @instDecidableAnd _ _ inferInstance (decLevels lam nfin mfin r)
/-- Whole shape: rho (ln+2 lanes), z, sumcheck rounds, alpha (3ln+5), sigma, and all levels. -/
def ShapeOK (lam nb ln nfin : ℕ) (l : List Lv) : Prop :=
  ksum l ≤ nb + 8 ∧ 1 ≤ nfin ∧ nfin ≤ 2 ^ (nb + 8 - ksum l) ∧
  listL nfin l * ((ln + 2) * 2 ^ (nb + 2)) * 2 ^ lam ≤ q ∧ listL nfin l * 126 * 2 ^ lam ≤ q ∧
  listL nfin l * (3 * ln + 5) * 2 ^ lam ≤ q ∧ listL nfin l * 2 ^ 31 * 2 ^ lam ≤ q ∧ 2 * 2 ^ lam ≤ q ∧
  LevelsOK lam nfin (nb + 8 - ksum l) l
instance (lam nb ln nfin l) : Decidable (ShapeOK lam nb ln nfin l) := by unfold ShapeOK; infer_instance

theorem shape0 : ShapeOK 128 10 1 192 [⟨6,11,45,18,16826,3868,21192,52567033⟩, ⟨4,12,25,15,4424,2072,47992,68959514⟩] := by decide +kernel
theorem shape1 : ShapeOK 128 10 1 192 [⟨6,13,34,18,29251,4450,42385,120915111⟩, ⟨4,12,24,20,4334,3641,82618,192974970⟩] := by decide +kernel
theorem shape2 : ShapeOK 128 10 1 224 [⟨6,13,35,18,32056,5149,46066,152074353⟩, ⟨4,12,25,18,4780,2442,52344,88688461⟩] := by decide +kernel
theorem shape3 : ShapeOK 128 10 1 224 [⟨6,14,30,22,41971,5456,63911,223676143⟩, ⟨4,15,20,13,12091,4640,251579,748114538⟩] := by decide +kernel
theorem shape4 : ShapeOK 128 10 1 256 [⟨6,10,57,19,15463,2976,11237,23211281⟩, ⟨4,10,32,16,2891,5674,64327,234020773⟩] := by decide +kernel
theorem shape5 : ShapeOK 128 10 1 256 [⟨6,11,48,18,20067,3757,18410,44370336⟩, ⟨4,12,25,20,5111,3654,73237,171570479⟩] := by decide +kernel
theorem shape6 : ShapeOK 128 10 1 256 [⟨6,14,32,17,46341,5625,63655,229537648⟩, ⟨4,12,25,20,5111,3654,73237,171570479⟩] := by decide +kernel
theorem shape7 : ShapeOK 128 11 1 384 [⟨6,12,44,21,33278,4436,24030,68397093⟩, ⟨4,12,27,18,6509,5858,99555,373800767⟩] := by decide +kernel
theorem shape8 : ShapeOK 128 11 1 512 [⟨6,11,58,17,31197,3720,14168,33828880⟩, ⟨4,10,36,17,4341,3728,31669,75687290⟩] := by decide +kernel
theorem shape9 : ShapeOK 128 11 1 512 [⟨6,12,48,18,40135,4845,23739,73756337⟩, ⟨4,12,28,19,7657,3453,51740,114505573⟩] := by decide +kernel
theorem shape10 : ShapeOK 148 11 1 512 [⟨6,12,55,18,43181,115,606,48117⟩, ⟨4,12,33,16,8376,91,1491,87539⟩] := by decide +kernel
theorem shape11 : ShapeOK 128 11 1 512 [⟨6,13,40,22,51814,5175,32735,108620577⟩, ⟨4,13,25,20,10232,3684,73766,174252389⟩] := by decide +kernel
theorem shape12 : ShapeOK 128 11 1 512 [⟨6,15,31,21,91228,5576,62103,221977058⟩, ⟨4,12,28,19,7657,3453,51740,114505573⟩] := by decide +kernel
theorem shape13 : ShapeOK 128 11 1 512 [⟨6,14,35,21,68544,5099,42669,139488178⟩, ⟨4,15,21,19,18755,4459,163656,467739166⟩] := by decide +kernel
theorem shape14 : ShapeOK 128 11 1 512 [⟨6,12,48,18,40135,4845,23739,73756337⟩, ⟨4,12,28,19,7657,3453,51740,114505573⟩] := by decide +kernel
theorem shape15 : ShapeOK 128 11 1 344 [⟨6,18,21,24,174109,2252,71250,102984935⟩, ⟨4,17,17,21,27653,2815,226948,409707502⟩] := by decide +kernel
theorem shape16 : ShapeOK 128 11 1 400 [⟨6,14,34,19,59712,5250,48990,164824518⟩, ⟨4,14,22,21,11994,5669,170410,619161457⟩] := by decide +kernel
theorem shape17 : ShapeOK 128 11 1 400 [⟨6,16,26,24,104446,2839,46338,84353335⟩, ⟨4,15,20,22,16173,5016,203317,653812088⟩] := by decide +kernel
theorem shape18 : ShapeOK 128 12 1 128 [⟨6,12,57,19,61854,4401,16615,50799305⟩, ⟨4,10,42,15,6634,4429,28721,81545242⟩, ⟨3,9,32,16,1443,1948,22133,27640230⟩] := by decide +kernel
theorem shape19 : ShapeOK 128 12 1 128 [⟨6,13,48,19,80273,4593,22504,66273805⟩, ⟨4,13,28,19,15321,4090,61254,160588119⟩, ⟨3,12,24,13,3534,4023,111947,288705715⟩] := by decide +kernel
theorem shape20 : ShapeOK 128 12 1 400 [⟨6,14,39,19,90445,5221,36894,123472324⟩, ⟨5,13,24,21,8859,3226,71626,148283878⟩] := by decide +kernel
theorem shape21 : ShapeOK 128 12 1 404 [⟨6,15,33,24,118246,5283,48324,163627934⟩, ⟨5,15,20,22,16254,4750,191579,583176684⟩] := by decide +kernel
theorem shape22 : ShapeOK 128 15 1 400 [⟨6,12,106,18,210880,3106,6396,12755683⟩, ⟨4,11,54,18,26606,4064,16897,44025936⟩, ⟨4,10,35,15,3783,1733,16430,19761735⟩] := by decide +kernel
theorem shape23 : ShapeOK 148 15 1 448 [⟨6,12,122,20,240332,99,207,14129⟩, ⟨4,11,63,18,30528,145,617,61944⟩, ⟨4,11,36,16,5764,173,2230,248758⟩] := by decide +kernel
theorem shape24 : ShapeOK 128 15 1 472 [⟨6,12,113,19,236517,2989,5850,11224154⟩, ⟨4,12,47,19,38132,4410,22270,68179014⟩, ⟨4,10,36,15,4168,2523,22326,36107445⟩] := by decide +kernel
theorem shape25 : ShapeOK 128 15 1 296 [⟨6,11,124,20,138737,2798,5122,9197814⟩, ⟨4,11,50,18,22023,3793,17641,46463712⟩, ⟨4,11,30,13,4258,4449,64216,183131360⟩] := by decide +kernel
/-- negative control: one more bit fails -/
example : ¬ ShapeOK 129 10 1 192 [⟨6,11,45,18,16826,3868,21192,52567033⟩, ⟨4,12,25,15,4424,2072,47992,68959514⟩] := by decide +kernel
#print axioms shape0
#print axioms shape1
#print axioms shape2
#print axioms shape3
#print axioms shape4
#print axioms shape5
#print axioms shape6
#print axioms shape7
#print axioms shape8
#print axioms shape9
#print axioms shape10
#print axioms shape11
#print axioms shape12
#print axioms shape13
#print axioms shape14
#print axioms shape15
#print axioms shape16
#print axioms shape17
#print axioms shape18
#print axioms shape19
#print axioms shape20
#print axioms shape21
#print axioms shape22
#print axioms shape23
#print axioms shape24
#print axioms shape25
end CorrAgreeCount
