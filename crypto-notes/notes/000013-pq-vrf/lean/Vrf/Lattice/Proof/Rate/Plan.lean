import Vrf.Lattice.Statement.Smooth
import Vrf.Lattice.Statement.Complete
import Vrf.Lattice.Proof.Walk.Plan
import Vrf.Lattice.Proof.Correct.Plan
import Vrf.Math.Expect
/-! # The rate of Theorem 3, part by part: definitions and statements -/
noncomputable section
namespace Vrf.Lattice.Rate
open Classical Common Vrf.Core Vrf.Streams Vrf.Leftover Vrf.Math Finset
open scoped ENNReal
variable (P : Params)

/-! ## Ends that meet the bounds -/
/-- A coefficient of c, one of z, and a mask, at an end that meets the bounds. -/
def cIn : PMF ℤ := given (Walk.damped P) (|·| ≤ 8)
def zIn : PMF ℤ := given (gauss √P.var) (|·| ≤ P.Z)
def maskLaw (M : Masked) : PMF ℤ := gauss √(P.var * M.Λ)
def inside : PMF (State P) := Draw.parts P (cIn P) (zIn P) (maskLaw P P.L1) (maskLaw P P.L2)
/-- The chances that c and that z meet their bounds. -/
def cMeets : ℝ := mass (Walk.damped P) {a | |a| ≤ 8} ^ P.T
def zMeets : ℝ := mass (gauss √P.var) {a | |a| ≤ P.Z} ^ (256 * P.n0)
/-- The number of odd coefficients. -/
def oddCount {T : ℕ} (c : Fin T → ℤ) : ℕ := #{j | Odd (c j)}
/-- What the proof uses of the parameters. -/
structure Shape : Prop where
  (sized : P.Sized) (μ : P.logμ ≤ 8) (two : 2 ≤ P.T) (half : 1 / 2 ≤ zMeets P)
  fours : P.L1.logB + 2 ≤ P.L1.logq ∧ P.L2.logB + 2 ≤ P.L2.logq ∧ 2 ≤ P.L1.logB * P.L1.ℓ ∧ 2 ≤ P.L2.logB * P.L2.ℓ
/-- `Blurred` for ends that meet the bounds. The law is joint with c as well. -/
def Inner {P : Params} {G W : Type} [AddCommGroup G] [Fintype G] (H : AddSubgroup G) (δ : ℝ≥0∞) (others : Drawn P → Drawn P)
    (side : State P → W) (f : Drawn P → State P → G) : Prop := ∀ r : Drawn P → State P → ℝ≥0∞, (∀ u y, r u y ≤ 1) →
  mean (drawnLaw P) (fun u => lumps H (inside P) (r (others u)) (fun y => (y.1, side y)) (f u)) ≤ δ
def Transfer : Prop := ∀ (P : Params) (G W : Type) [AddCommGroup G] [Fintype G] (H : AddSubgroup G) (e : ℕ) others (side : State P → W)
  (f : (Fin P.T → ℤ) → Drawn P → State P → G), 1 / 2 ≤ zMeets P → (∀ c, Blurred H e c others side (f c)) →
  Inner H (2 * 2⁻¹ ^ e) others side fun u y => f y.1 u y

/-! ## The length -/
/-- The calls of Cut in one layer, and all symbols of a body. -/
abbrev Calls (M : Masked) (n : ℕ) := Fin (M.ℓ + 1) × Fin n × Fin 256
abbrev Sym := Fin P.T ⊕ (Fin P.n0 × Fin 256) ⊕ Calls P.L1 P.n1 ⊕ Calls P.L2 P.n2
/-- The argument of a call modulo W, without its low two bits, and its mask. -/
def call (M : Masked) {n : ℕ} (m : Blocks (M.ℓ + 1) n) (φ : Blocks M.ℓ n) (j : Calls M n) : ℤ × ℤ :=
  (M.argument m φ j.1 j.2.1 j.2.2 % M.width j.1 / 4 * 4, m j.1 j.2.1 j.2.2)
/-- What the charge of a symbol reads. -/
def seen {P : Params} (K : Head P) (y : State P) : Sym P → ℤ × ℤ
  | .inl j => (0, y.1 j)
  | .inr (.inl j) => (0, y.2.1 j.1 j.2)
  | .inr (.inr (.inl j)) => call P.L1 y.2.2.1 (K.K1.phase (low y.1) y.2.1) j
  | .inr (.inr (.inr j)) => call P.L2 y.2.2.2 (K.K2.phase (low y.1) (y.first K)) j
/-- A uniform multiple of 4 below W with an independent mask. -/
def callLaw (M : Masked) (d : Fin (M.ℓ + 1)) : PMF (ℤ × ℤ) :=
  both ((interval 0 ((M.width d).toNat / 4 - 1)).map (4 * ·)) (maskLaw P M)
def ideal : Sym P → PMF (ℤ × ℤ)
  | .inl _ => (cIn P).map (0, ·)
  | .inr (.inl _) => (zIn P).map (0, ·)
  | .inr (.inr (.inl j)) => callLaw P P.L1 j.1
  | .inr (.inr (.inr j)) => callLaw P P.L2 j.1
/-- The greatest cost of a call over the low two bits of its argument, and the case that some value of them has no hint. -/
def charge (M : Masked) (d : Fin (M.ℓ + 1)) (x : ℤ × ℤ) : ℝ := ⨆ s : Fin 4, hintCost M.step (M.width d) (x.1 + s.val) x.2
def Lost (M : Masked) (d : Fin (M.ℓ + 1)) (x : ℤ × ℤ) : Prop := ∃ s : Fin 4, ¬ HintExists M.step (M.width d) (x.1 + s.val) x.2
def cCost (a : ℤ) : ℝ := P.tables.c.cost (a + 8).toNat
def zCost (a : ℤ) : ℝ := P.tables.z.cost (a + P.Z).toNat
def price : Sym P → ℤ × ℤ → ℝ
  | .inl _ => fun x => cCost P x.2
  | .inr (.inl _) => fun x => zCost P x.2
  | .inr (.inr (.inl j)) => charge P.L1 j.1
  | .inr (.inr (.inr j)) => charge P.L2 j.1
def Missed : Sym P → ℤ × ℤ → Prop
  | .inr (.inr (.inl j)) => Lost P.L1 j.1
  | .inr (.inr (.inr j)) => Lost P.L2 j.1
  | _ => fun _ => False
/-- The charges bound the cost. -/
def Charges : Prop := ∀ P, Shape P → (∀ j x, 0 ≤ price P j x ∧ price P j x ≤ 16) ∧ ∀ (K : Head P) (y : State P),
  y.cost K ≤ ∑ j, price P j (seen K y j) ∧ ((∀ j, ¬ Missed P j (seen K y j)) → y.Hints K)
/-- What two symbols read is nearly independent, with the ideal laws. -/
def Pairs : Prop := ∀ (P : Params) [NeZero P.q] (e : ℕ), Shape P → Smooth P e → ∀ (S : Secrets P) (j j' : Sym P), j ≠ j' →
  ∀ f f' : ℤ × ℤ → ℝ, (∀ x, 0 ≤ f x ∧ f x ≤ 1) → (∀ x, 0 ≤ f' x ∧ f' x ≤ 1) →
  mean (drawnLaw P) (fun u => .ofReal |ex (inside P) (fun y => f (seen (.make u.1 S) y j) * f' (seen (.make u.1 S) y j')) -
    ex (ideal P j) f * ex (ideal P j') f'|) ≤ 4 * 2⁻¹ ^ e

/-! ## The guard -/
/-- What each odd coefficient of c adds to the chance that a guard fails, what is there without any, and the number of checks. -/
def per : ℚ := 256 * (3 * P.n2 * (4 * (2 * P.p + 1) + 2 * P.Δ) + P.n6 * (P.r6 * (2 * P.p + 1) + 2 * P.Δ) + P.bind * (2 * P.p + 1)) / P.q +
  P.m / P.G
def base : ℚ := 256 * (84 * P.n2 + 64 * P.r6 * P.n6) / P.q
def checks : ℕ := 512 * (84 * P.n2 + 64 * P.r6 * P.n6) + P.T * (256 * P.bind + P.m)
/-- On an event that reads only A_1 and A_2 and allows H odd coefficients, the guard fails with a share of at most H·per + base. -/
def Guards : Prop := ∀ (P : Params) [NeZero P.q] (e H : ℕ), Shape P → Smooth P e → ∀ (S : Secrets P)
  (good : Mat P.L1.ℓ P.n1 P.n0 → Mat P.L2.ℓ P.n2 P.n1 → State P → Prop), (∀ A A' y, good A A' y → oddCount y.1 ≤ H) →
  ∃ E : Drawn P → ℝ≥0∞, mean (drawnLaw P) E ≤ checks P * (2 * 2⁻¹ ^ e) ∧ ∀ u claim, ClaimOk P claim →
    (inside P).toOuterMeasure {y | good u.1.A1 u.1.A2 y ∧ ¬ Guard y (.make u.1 S) (.make u.2.1 S) u.2.2 claim} ≤
      .ofReal (H * per P + base P : ℚ) * (inside P).toOuterMeasure {y | good u.1.A1 u.1.A2 y} + E u

/-! ## The numbers -/
/-- c and z: the chances of the bounds, means, mean squares about a centre, and the chance of more than H odd coefficients. -/
structure Plain (bc bz mc vc mz vz : ℝ) (H : ℕ) (t : ℝ) : Prop where
  (c : bc ≤ cMeets P) (z : bz ≤ zMeets P) (mc : ex (cIn P) (cCost P) ≤ mc) (mz : ex (zIn P) (zCost P) ≤ mz)
  (vc : ∃ x, ex (cIn P) (fun a => (cCost P a - x) ^ 2) ≤ vc) (vz : ∃ x, ex (zIn P) (fun a => (zCost P a - x) ^ 2) ≤ vz)
  tail : mass (each P.T fun _ => cIn P) {c | H < oddCount c} ≤ t
/-- The calls at one place of a layer: the sums of means, of mean squares, and of the chances of a lost hint. -/
structure Cuts (M : Masked) (m v f : ℝ) : Prop where
  m : ∑ d, ex (callLaw P M d) (charge M d) ≤ m
  v : ∑ d, ex (callLaw P M d) (fun x => charge M d x ^ 2) ≤ v
  f : ∑ d, mass (callLaw P M d) {x | Lost M d x} ≤ f
def PlainSets : Prop := Plain cat1 0.9196 0.9995 3.3685 0.986 7.3 1.022 78 0.0046 ∧
  Plain cat3 0.9205 0.9994 3.3245 1 7.5977 1.023 113 0.0054 ∧ Plain cat5 0.9193 0.9991 3.2968 1.007 7.4683 1.023 148 0.0048
def CutSets : Prop := (Cuts cat1 cat1.L1 0.4977 0.971 3.8e-6 ∧ Cuts cat1 cat1.L2 0.0765 0.146 4.5e-7) ∧
  (Cuts cat3 cat3.L1 0.865 1.67 5.8e-6 ∧ Cuts cat3 cat3.L2 0.0525 0.097 2.2e-7) ∧
  Cuts cat5 cat5.L1 0.3875 0.799 5.5e-6 ∧ Cuts cat5 cat5.L2 0.0346 0.068 2.9e-7
end Vrf.Lattice.Rate
