import Vrf.Qrom.Statement.Samples
/-! # Samples: witnesses, controls, and why the square is necessary -/
noncomputable section
namespace Vrf.Qrom.Samples.Witness
open Classical Common Quantum Matrix Finset
variable {X Y α : Type} {r N M K : ℕ}

/-! ## The premises hold together -/
/-- Reads the sample at `x`, and then calls the oracle below at that sample. -/
def follow (x : Fin 2) : Prog (Bool ⊕ Fin 2) (Both (fun _ => ZMod 2) (Fin 2) Bool) (ZMod 2) := .ask (.inr x) fun y => .ask (.inl y) .ret
/-- Does so in superposition over two points, measures the answer, and does so once more classically. It returns the sum. -/
def small : Attacker Unit (Bool ⊕ Fin 2) (Both (fun _ => ZMod 2) (Fin 2) Bool) (ZMod 2) :=
  ⟨{ X := Fin 2, V := ZMod 2, W := Unit, K := 1 }, fun z => if z.2.1 0 = 0 then ((√2 : ℝ) : ℂ)⁻¹ else 0, fun _ => .layer univ follow
    (.act 1 (fun o => diagonal fun z => if z.2.1 0 = o.val then 1 else 0) fun o => after (follow 0) fun u => .ret (u + o.val))⟩
/-- It has exactly two readings. With 49 samples all premises of `Tested` and `Simulates` hold, and both bounds are below 1. -/
def Together : Prop := small.Meets (Sum.elim (fun _ => true) fun _ => false) (Lead (fun _ => true) 1) 1 1 1 ∧
  Reads (small.tree ()) 2 ∧ ¬Reads (small.tree ()) 1 ∧ 2 + 2 * 2 * 11 ≤ 49 ∧ 2 * (2 * √2 * 2 / (11 + 1) : ℝ) < 1 ∧
  2 * (6 * 2 ^ 2 / 49 : ℝ) < 1 ∧ (∀ g, Still (fun _ => true) (Env.fixed (R := fun _ : Bool => ZMod 2) g).answer) ∧
  ∀ ν, Tabled (Env.random (R := fun _ : Bool => ZMod 2) ν) fun _ => true
/-- Code that answers each call by `follow` meets the premises of `Inside`, around an attacker that calls classically too. -/
def Around : Prop := ∃ (A : Attacker Unit (Fin 2) (fun _ => ZMod 2) (ZMod 2))
  (c : Code Unit (fun _ : Fin 2 => ZMod 2) (ZMod 2) Unit (Both (fun _ : Bool => ZMod 2) (Fin 2) Bool) (ZMod 2)),
  A.Meets (fun _ => true) (Law.Plain (fun _ => true) · 1) 1 1 1 ∧ (∀ x s, Lead (fun _ => true) 1 (follow x) ∧ c.host x s = (·, s) <$> follow x) ∧
  (∀ i, Law.Calls Sum.isRight (c.first i) 0) ∧ (∀ x s, Law.Calls Sum.isRight (c.host x s) (1 * true.toNat)) ∧
  (∀ y s, Law.Calls Sum.isRight (c.last y s) 0) ∧ ¬Reads ((A.inside c).tree ()) 1
/-- If the pool holds `false` alone, `small` meets the premises of `FromPool` for calls at `false`. With `true` it does not. -/
def Pooled : Prop := (Stays {false} (· = false) (fun _ => True) (small.tree ()).skel ∧ Routines {false} (· = false) (small.tree ())) ∧
  ¬Stays {true} (· = false) (fun _ => True) (small.tree ()).skel ∧ ¬Routines {true} (· = false) (small.tree ())
/-- The quantified structures have members. -/
def Inhabited : Prop := ∀ (I J G X α : Type) (RG : G → Type) [Nonempty α] [∀ g, Nonempty (RG g)] [Nonempty I],
  Nonempty Regs ∧ (∀ S, Nonempty (Tree S G RG α)) ∧ Nonempty (Attacker I G RG α) ∧ Nonempty (Env G RG) ∧ Nonempty (PMF α) ∧
  ∀ R : X → Type, [∀ x, Nonempty (R x)] → Nonempty (Code I R α J RG α)

/-! ## Attackers with no oracle below -/
abbrev Bare (X Y : Type) := Attacker Unit (Empty ⊕ X) (Both (fun _ => Unit) X Y) Bool
/-- The premises of `Each`, with `q` slots in `d` layers and `n` readings. -/
def Fits (B : Bare X Y) (q d n : ℕ) : Prop :=
  B.Meets (Sum.elim (fun _ => true) fun _ => false) (Lead (fun _ => true) 0) q d 0 ∧ ∀ i, Reads (B.tree i) n
/-- The chance of `true` on the true oracle. -/
def truth (B : Bare X Y) (ν : PMF Y) : ℝ := Core.mass (Env.closed.law (aside (fun _ => ν) (B.shadow ()))) {true}
/-- The chance of `true` from any simulator, which is any map from `r` samples to a law on outputs. -/
def guess [Fintype Y] (sim : (Fin r → Y) → PMF Bool) (ν : PMF Y) : ℝ := Core.mass ((iid (Fin r) ν).bind sim) {true}
/-- The larger error of a simulator at two laws. -/
def errs [Fintype Y] (B : Bare X Y) (sim : (Fin r → Y) → PMF Bool) (ν ν' : PMF Y) : ℝ :=
  max |truth B ν - guess sim ν| |truth B ν' - guess sim ν'|
/-- The simulator of the sample lemma as such a map. -/
def ours [Fintype X] [Fintype Y] (B : Bare X Y) (n m r : ℕ) (b : Bool) (s : Fin r → Y) : PMF Bool :=
  Env.closed.law ((simulator B n m r b).shadow ((), s))
/-- A coin of chance `p`. -/
def coin (p : ℝ) : PMF Bool := .ofFintype (fun b => if b then min (.ofReal p) 1 else 1 - .ofReal p) (by
  rcases le_total (ENNReal.ofReal p) 1 with h | h <;> simp [h, tsub_eq_zero_of_le])
/-- Returns the sample at the one point. -/
def reader : Bare Unit Bool := ⟨{ X := Unit, V := Unit, W := Unit, K := 0 }, fun _ => 1, fun _ => .ask (.inr ()) .ret⟩

/-- `K` slots with inputs among `N` points and answers modulo `M`. -/
abbrev slots (N M K : ℕ) [NeZero M] : Regs := { X := Fin N, V := ZMod M, W := Unit, K := K }
section
variable [NeZero M]
/-- Uniform inputs, and answers in the state that takes the phase `exp (-2 π i j v / M)` when `v` is added. -/
def wave (j : ZMod M) (z : (slots N M K).Basis) : ℂ := ∏ i, ((√N : ℝ) : ℂ)⁻¹ * (ZMod.stdAddChar (j * z.2.1 i) / (√M : ℝ))
/-- The reflection `2 |u⟩⟨u| - 1` about the uniform state, on each input. -/
def mirror : Matrix (slots N M K).Basis (slots N M K).Basis ℂ :=
  fun z z' => if z.2 = z'.2 then ∏ i, (2 / N - if z.1 i = z'.1 i then 1 else 0) else 0
abbrev Run (N M K : ℕ) [NeZero M] := Tree (slots N M K) (Empty ⊕ Fin N) (Both (fun _ => Unit) (Fin N) Bool) Bool
/-- One layer: each slot adds `e` of the sample at its input. -/
def read (e : Bool → ZMod M) (k : Run N M K) : Run N M K := .layer univ (fun x => .ask (.inr x) fun y => .ret (e y)) k
def reflect (k : Run N M K) : Run N M K := .act 0 (fun _ => mirror) fun _ => k
/-- Measures whether the state is `ψ`. -/
def same (ψ : (slots N M K).Basis → ℂ) : Run N M K :=
  .act 1 (fun o => if o = 0 then vecMulVec ψ (star ψ) else 1 - vecMulVec ψ (star ψ)) fun o => .ret (o = 0)
end
def steps : ℕ → Run N 2 1
  | 0 => same (wave 1)
  | k + 1 => read (fun y => if y then 1 else 0) (reflect (steps k))
/-- `k` steps of Grover's search for samples `true`. It returns whether the state is still the first one. -/
def grover (N k : ℕ) : Bare (Fin N) Bool := ⟨slots N 2 1, wave 1, fun _ => steps k⟩
/-- The sign of a sample. -/
def sign {R : Type} [Ring R] (y : Bool) : R := if y then 1 else -1
/-- The control qubit: all answers ignore what is added, or all take the phase `exp (i π χ / 4)` when `-χ` is added. -/
def cat : (slots N 8 K).Basis → ℂ := ((√2 : ℝ) : ℂ)⁻¹ • (wave 0 + wave 1)
/-- `T R T` on `K` registers under the control, and a test of the control. Here `T` is one layer, since a slot adds any value
of its sample. -/
def turner (N K : ℕ) : Bare (Fin N) Bool := ⟨slots N 8 K, cat, fun _ => read (-sign ·) (reflect (read (-sign ·) (same cat)))⟩
/-- A sample as one bit. -/
def bit : (c : Empty ⊕ Fin N) → Both (fun _ => Unit) (Fin N) Bool c → ZMod 2 | .inl _, _ => 0 | .inr _, y => if y then 1 else 0
/-- The same with answers of one bit: each `T` is a query, the phase, and a query that erases the answer. -/
def four (N K : ℕ) : Bare (Fin N) Bool := (turner N K).unrolled Sum.isRight bit 1

/-! ## Controls -/
/-- `Tested` at the attacker `B` under no oracle below, without its premises. -/
def Ends [Fintype X] [Fintype Y] (B : Bare X Y) (n m r : ℕ) : Prop :=
  ∀ ν b, Within (truth B ν) (guess (ours B n m r b) ν) (2 * √2 * n / (m + 1))
/-- That is the conclusion of `Tested`, and the coin has its chance. -/
def Pins : Prop := (Tested → ∀ (X Y : Type) [Fintype X] [Fintype Y] (B : Bare X Y) q d n m r, Fits B q d n → n + 2 * n * m ≤ r → Ends B n m r) ∧
  ∀ p : ℝ, 0 ≤ p → p ≤ 1 → (coin p true).toReal = p ∧ (coin p false).toReal = 1 - p
/-- Without `Reads` the conclusion fails: `reader` keeps all other premises at `n = 0`. -/
def NeedsReads : Prop := reader.Meets (Sum.elim (fun _ => true) fun _ => false) (Lead (fun _ => true) 0) 0 0 0 ∧
  ∀ m r, ¬Ends reader 0 m r
/-- Without `n + 2 n m ≤ r` it fails at `n = 1` and `m ≥ 2`, even with one sample too few. -/
def NeedsSamples : Prop := Fits reader 0 0 1 ∧ ∀ m r, 2 ≤ m → r < 1 + 2 * 1 * m → ¬Ends reader 1 m r
/-- Under all premises the error is not zero: at one reading, one copy a test and three samples. -/
def NotExact : Prop := Fits (grover 64 1) 1 1 1 ∧ 1 + 2 * 1 * 1 ≤ 3 ∧
  ∀ b, 1 / 50 ≤ errs (grover 64 1) (ours (grover 64 1) 1 1 3 b) (.pure false) (coin (1 / 16))

/-! ## The square is necessary -/
/-- `r` samples tell the point mass at `false` from a coin of chance `p` with advantage at most `r p`. So each simulator errs
by half of what the attacker gains beyond that. -/
def Rare : Prop := ∀ (p : ℝ) (r : ℕ) (sim : (Fin r → Bool) → PMF Bool), 0 ≤ p → p ≤ 1 →
  |guess sim (.pure false) - guess sim (coin p)| ≤ r * p ∧ ∀ (X : Type) (B : Bare X Bool),
  (|truth B (.pure false) - truth B (coin p)| - r * p) / 2 ≤ errs B sim (.pure false) (coin p)
/-- One quantum query gains `4 p (1 - p) (1 - 1/N)`, which beats three samples. -/
def OneQuery : Prop := (∀ (N : ℕ) (p : ℝ), 0 < N → 0 ≤ p → p ≤ 1 → Fits (grover N 1) 1 1 1 ∧
    truth (grover N 1) (.pure false) - truth (grover N 1) (coin p) = 4 * p * (1 - p) * (1 - 1 / N)) ∧
  ∀ sim : (Fin 3 → Bool) → PMF Bool, 1 / 50 ≤ errs (grover 64 1) sim (.pure false) (coin (1 / 16))
/-- `n` queries gain 1/2 at `p = 1/(4 n²)`. So with `n²` samples or fewer, each simulator errs by 1/8. -/
def Square : Prop := ∀ n : ℕ, 0 < n → let B := grover (12 * n ^ 2) n; let ν := coin (1 / (4 * n ^ 2))
  Fits B n n n ∧ 1 / 2 ≤ truth B (.pure false) - truth B ν ∧
  ∀ r ≤ n ^ 2, ∀ sim : (Fin r → Bool) → PMF Bool, 1 / 8 ≤ errs B sim (.pure false) ν

/-! ## It is necessary even in four rounds -/
/-- `⟨u|T R T|u⟩ = 1 + i θ - θ²` for signs of mean `θ`, with `R = 2 |u⟩⟨u| - 1`. -/
def Overlap : Prop := ∀ (X : Type) [Fintype X] [Nonempty X] (χ : X → Bool),
  let u : X → ℂ := fun _ => ((√(Fintype.card X) : ℝ) : ℂ)⁻¹
  let T : Matrix X X ℂ := diagonal fun x => Complex.exp (Complex.I * Real.pi * sign (χ x) / 4)
  let θ : ℂ := (∑ x, sign (χ x)) / Fintype.card X
  star u ⬝ᵥ (T * (2 • vecMulVec u (star u) - 1) * T) *ᵥ u = 1 + Complex.I * θ - θ ^ 2
/-- Signs of mean `θ`. -/
def signs (θ : ℝ) : PMF Bool := coin ((1 + θ) / 2)
/-- `r` samples tell signs of mean 0 from signs of mean `θ` with advantage at most `θ √r`. -/
def Faint : Prop := ∀ (θ : ℝ) (r : ℕ) (sim : (Fin r → Bool) → PMF Bool), 0 ≤ θ → θ ≤ 1 →
  |guess sim (signs 0) - guess sim (signs θ)| ≤ θ * √r
/-- At `θ = π/K`, two layers of `K` slots decide up to `π² θ²` and the spread of the mean over `N` points. -/
def Decides : Prop := ∀ N K : ℕ, 0 < N → 4 ≤ K → let θ := Real.pi / K
  Fits (turner N K) (2 * K) 2 (2 * K) ∧ Core.work (2 * K) 2 0 = 16 * Real.pi / θ ∧
  1 - 3 * K / √N ≤ truth (turner N K) (signs 0) ∧ truth (turner N K) (signs θ) ≤ Real.pi ^ 2 * θ ^ 2 + 3 * K / √N
/-- In the usual model this is four layers of `K` queries, which is work `64 π/θ`. -/
def Four : Prop := ∀ N K : ℕ, 0 < N → 0 < K → (four N K).Usual Sum.isRight bit (4 * K) 4 0 ∧ Fits (four N K) (4 * K) 4 (4 * K) ∧
  Core.work (4 * K) 4 0 = 64 * Real.pi / (Real.pi / K) ∧ ∀ ν, truth (four N K) ν = truth (turner N K) ν
/-- So against work `64 K`, each simulator with `K²/400` samples or fewer errs by 1/10. No form of the lemma has `r = O(W)`. -/
def Shallow : Prop := ∀ K : ℕ, 16 ≤ K → ∀ r, 400 * r ≤ K ^ 2 → ∀ sim : (Fin r → Bool) → PMF Bool,
  1 / 10 ≤ errs (four (900 * K ^ 2) K) sim (signs 0) (signs (Real.pi / K))
def Claim : Prop := (Together ∧ Around ∧ Pooled ∧ Inhabited) ∧ (Pins ∧ NeedsReads ∧ NeedsSamples ∧ NotExact) ∧
  (Rare ∧ OneQuery ∧ Square) ∧ Overlap ∧ Faint ∧ Decides ∧ Four ∧ Shallow
end Vrf.Qrom.Samples.Witness
