import Vrf.Vole.Statement.Modes
import Common.Tools.Mean
/-! # Counting the openings of one correlated tree

Lemma 2 of designs/d-symmetric/proofs.md, section 6. The hashes are tables: T for the inner nodes, and com for the
commitments of the leaves. A tree of n + 1 turns has 2^(n + 1) leaves. -/
noncomputable section
namespace Vrf.Vole.Count
open Classical Common
variable {S H C : Type}

/-- m(s): the seeds with the commitment of s, s among them. -/
def mult (h : S → C) (s : S) : ℕ := Nat.card {s' // h s' = h s}
/-- Chernoff's bound on the chance that a count of mean at most μ reaches x. -/
def chernoff (μ x : ℝ) : ℝ := Real.exp (-μ) * (Real.exp 1 * μ / x) ^ x
abbrev Nodes (H : Type) := (n : ℕ) → Idx n → Bits H → Bits H
variable (T : Nodes H)
/-- The children T(s) and T(s) + s of the seed s at node p. -/
def kid {n : ℕ} (p : Idx n) (s : Bits H) (b : F2) : Bits H := T n p s + b • s
/-- The child b of node p, as a node of level n = t + 1. -/
def child {t n : ℕ} (h : t + 1 = n) (p : Idx t) (b : F2) : Idx n := cast (congrArg Idx h) (Fin.snoc p b)
/-- The seed s fits the twig p: its two leaves have the commitments c. -/
def FitsTwig {t n : ℕ} (com : Idx n → Bits H → C) (c : Idx n → C) (h : t + 1 = n) (p : Idx t) (s : Bits H) : Prop :=
  ∀ b, com (child h p b) (kid T p s b) = c (child h p b)
/-- Two seeds fit some twig. -/
def Ambiguous {n : ℕ} (com : Idx n → Bits H → C) (c : Idx n → C) : Prop :=
  ∃ t h, ∃ (p : Idx t) (s s' : Bits H), s ≠ s' ∧ FitsTwig T com c h p s ∧ FitsTwig T com c h p s'
/-- The leaves that the verifier grows from the siblings of the path to hid. -/
def regrown {n : ℕ} (hid : Idx n) (sib : Fin (n + 1) → Bits H) : Idx n → Bits H :=
  val (Z := Empty) (V := fun _ => Unit) nofun (regrowTree (fun n p s => pure (T n p s)) n hid sib)
/-- The valid openings: a hidden leaf, and seeds that give the commitments of all other leaves. -/
def openings {n : ℕ} (com : Idx n → Bits H → C) (c : Idx n → C) : Set (Idx n × (Fin (n + 1) → Bits H)) :=
  {o | ∀ j, j ≠ o.1 → com j (regrown T o.1 o.2 j) = c j}
/-- For each node below the root and each seed at it, the sum of w over its leaves is below x. -/
def Light (x : ℝ) : (n : ℕ) → (Idx n → Bits H → ℕ) → Prop
  | 0, w => ∀ p s, (w p s : ℝ) < x
  | n + 1, w => (∀ p s, (w p s : ℝ) < x) ∧ Light x n fun p s => ∑ b, w (Fin.snoc p b) (kid T p s b)
/-- Some sum of m - 1 reaches x. -/
def Heavy (x : ℝ) {n : ℕ} (com : Idx n → Bits H → C) : Prop := ¬ Light T x n fun j s => mult (com j) s - 1

/-- The count in Lemma 2. -/
def Openings : Prop := ∀ (H C : Type) [Fintype H] (T : Nodes H) n (com : Idx n → Bits H → C) c (x : ℝ), ¬ Heavy T x com →
  ¬ Ambiguous T com c → ((openings T com c).ncard : ℝ) ≤ 2 ^ (n + 1) + 2 * x
/-- The chance in Lemma 2, for any T, and any μ from the mean 2^n |seeds| / |commitments| up to x. -/
def HeavyRare : Prop := ∀ (H C : Type) [Fintype H] [Fintype C] [Nonempty C] (T : Nodes H) n (μ x : ℝ),
  2 ^ n * 2 ^ Fintype.card H / Fintype.card C ≤ μ → μ < x → mean (unif (Idx n → Bits H → C)) (fun com => ind (Heavy T x com)) ≤
    .ofReal (2 * 2 ^ (n + 1) * 2 ^ Fintype.card H * chernoff μ x)
/-- The condition of Lemma 2 on x, for L leaves and C commitments. With C = 2^c, μ is L 2^(127 - c). -/
def Cap (L C x : ℝ) : Prop := L * 2 ^ 127 / C < x ∧ chernoff (L * 2 ^ 127 / C) x ≤ 2 ^ (-268 : ℤ) / (2 * L)
/-- **Lemma 2**, for one tree under one salt, and any T. -/
def Lemma2 : Prop := ∀ n c x, Cap (2 ^ (n + 1)) (2 ^ c) x → ∀ T : Nodes (Fin 128),
  mean (unif (Idx n → Bits (Fin 128) → Bits (Fin c))) (fun com =>
    ind (∃ c, ¬ Ambiguous T com c ∧ 2 ^ (n + 1) + 2 * x < ((openings T com c).ncard : ℝ))) ≤ .ofReal (2 ^ (-140 : ℤ))

/-! ## Even positions -/
/-- No commitment has over k seeds, and the mean of m² is at most 1 + t. -/
def Even [Fintype S] (k : ℕ) (t : ℝ) (h : S → C) : Prop :=
  (∀ s, mult h s ≤ k) ∧ ∑ s, (mult h s : ℝ) ^ 2 ≤ (1 + t) * Fintype.card S
/-- A bound on the chance that a position is not even, for N seeds, where ρ bounds N over the number of commitments. -/
def uneven (N ρ k t : ℝ) : ℝ := N * chernoff ρ k + Real.exp (-(2 * (1 + t - Real.exp (3 * ρ)) ^ 2 * N / (9 * k ^ 4)))
def EvenMostly : Prop := ∀ (S C : Type) [Fintype S] [Fintype C] [Nonempty S] [Nonempty C] (k : ℕ) (ρ t : ℝ),
  Fintype.card S / Fintype.card C ≤ ρ → ρ < k → Real.exp (3 * ρ) ≤ 1 + t →
  mean (unif (S → C)) (fun h => ind (¬ Even k t h)) ≤ .ofReal (uneven (Fintype.card S) ρ k t)

/-! ## The parameter sets -/
/-- b turns, split over τ trees as evenly as they go. -/
def depth (τ b : ℕ) (i : Fin τ) : ℕ := b / τ + if i.val < b % τ then 1 else 0
/-- The whole x that lean.py finds for 2^d leaves and commitments of c bytes. -/
def least (d : ℕ) : ℕ → ℕ
  | 17 => [46, 53, 62, 74, 90, 114, 148, 199, 280, 412, 636, 1026, 1727, 3019, 5445, 10076].getD (d - 7) 0
  | 18 => [22, 23, 25, 28].getD (d - 7) 0 | 19 => [14, 15, 16].getD (d - 7) 0 | 20 => [10, 11, 11].getD (d - 7) 0
  | 21 => [8, 9].getD (d - 7) 0 | 22 => 7 | 23 => 6 | _ => 4
/-- 2^B, the product of the bounds of Lemma 2. -/
def points (τ b c : ℕ) : ℕ := ∏ i : Fin τ, (2 ^ depth τ b i + 2 * least (depth τ b i) c)
/-- All sets (τ, b, bytes of a commitment) among which lean.price chooses, and the set with 19 bytes for AES trees. A row
gives τ, the bytes, and the first and last b. -/
def sets : List (ℕ × ℕ × ℕ) := [(5, 17, 104, 110), (6, 17, 104, 127), (7, 17, 104, 127), (8, 17, 104, 127), (9, 17, 104, 127),
  (10, 17, 104, 127), (11, 17, 104, 127), (12, 17, 104, 127), (13, 17, 104, 125), (13, 18, 126, 127), (14, 17, 104, 124),
  (14, 18, 125, 127), (15, 17, 105, 121), (15, 18, 122, 125), (15, 19, 126, 126), (15, 20, 127, 127), (16, 17, 112, 118),
  (16, 18, 119, 124), (16, 19, 125, 126), (16, 21, 127, 127), (17, 18, 119, 122), (17, 19, 123, 124), (17, 20, 125, 125),
  (17, 21, 126, 126), (17, 23, 127, 127), (18, 22, 126, 126), (18, 26, 127, 127), (14, 19, 117, 117)].flatMap
  fun (τ, c, lo, hi) => (List.range' lo (hi + 1 - lo)).map (τ, ·, c)
/-- Each set meets Lemma 2 and has 2^(3B - 512)/6 ≤ 2^-128. B is at most 112.6 and 123.1 for Ascon within 4 ms and 0.5 ms. -/
def Numbers : Prop := (∀ z ∈ sets, z.1 ≤ 32 ∧ (∀ i, let d := depth z.1 z.2.1 i; Cap (2 ^ d) (2 ^ (8 * z.2.2)) (least d z.2.2)) ∧
    (points z.1 z.2.1 z.2.2 : ℝ) ^ 3 * 2 ^ (-512 : ℤ) / 6 ≤ 2 ^ (-128 : ℤ)) ∧
  (points 9 112 17 : ℝ) ≤ 2 ^ (112.6 : ℝ) ∧ (points 14 117 17 : ℝ) ≤ 2 ^ (123.1 : ℝ)
/-- The list has 274 distinct sets, with the first four of params.json, those of the crate, and further rows of calc.out, the fastest and the slowest among them. -/
def Listed : Prop := sets.Nodup ∧ sets.length = 274 ∧ (∀ z ∈ sets, 7 * z.1 ≤ z.2.1 ∧ z.2.1 ≤ 22 * z.1 ∧ 104 ≤ z.2.1 ∧ z.2.1 < 128) ∧
  [(9, 112, 17), (8, 110, 17), (7, 110, 17), (7, 109, 17), (14, 117, 17), (14, 117, 19),
    (17, 121, 18), (11, 113, 17), (5, 104, 17)] ⊆ sets
end Vrf.Vole.Count
