import Vrf.Vole.AesHide.Proof.Model
/-! # Good states, the loss at the end, and its potential -/
noncomputable section
namespace Vrf.Vole.Cipher
open Classical Common Nizk Gadget Shape Fintype Finset
open scoped ENNReal
variable {P : Params} {σ : Type} (t ν : ℕ)

/-- What holds of each simulated proof by the way it is made. -/
structure Made.Valid (m : Made P) : Prop where
  found : (faker P).found m.plan = some (m.i, m.c)
  chal : m.π.later.c = m.c
  lab : m.note.1 = m.v.lab
  keys : Function.Injective m.key
/-- No bad event so far, for the state u and the list D of all calls that reached the oracles. -/
structure Good (u : State P σ) (D : Log (V P)) : Prop where
  whole : ¬ u.Stuck
  named : ∀ s m, (s, some m) ∈ u.made → m.s = s
  valid : ∀ m ∈ u.ms, m.Valid ∧ (m.s, m.w) ∈ u.b.L
  /-- Nothing under a last digest was read from the oracles. -/
  clear : ∀ m ∈ u.ms, ∀ e ∈ D, (∀ x y, cell e ≠ .hi m.h x y) ∧ ∀ i, e.1 ≠ .inl (.delta m.h i)
  seen : ∀ m ∈ u.ms, Seen D m.h ∧ Seen D m.σ
  beside : u.ms.Pairwise Made.Beside
  /-- The adversary or the verifier asked for each entry of AES-128 and each value of the coins. -/
  asked : ∀ e ∈ D, (∃ x, e.1 = .inr (.inl x)) ∨ (∃ σ δ, e.1 = .inl (.coins σ δ)) → e ∈ u.asked
  salts : ∀ e ∈ D, ∀ s, e.1 = .inl (.salt s) → s ∈ u.b.salted ∨ ∃ y ∈ u.made, y.1 = s
  proved : ∀ s ∈ u.b.proved, ∃ y ∈ u.made, y.1 = s
/-- The number of proofs that use the key k. -/
def users (l : List (Made P)) (k : Blk) : ℕ := l.countP fun m => ∃ j, m.key j = k
def Crowded (l : List (Made P)) : Prop := ∃ k, ν < users l k
/-- A bound on the chance of a crowd after r more proofs. -/
def crowdAhead (r : ℕ) (l : List (Made P)) : ℝ≥0∞ :=
  ∑ k, (r.choose (ν + 1 - users l k) : ℝ≥0∞) * ((keys P : ℝ≥0∞) / 2 ^ 128) ^ (ν + 1 - users l k)
/-- The chance that the hidden cells do not fit, where no salt was stale and no guess was right. -/
def loss (u : State P σ) (D : Log (V P)) : ℝ≥0∞ :=
  if u.b.stale ∨ u.Guessed t then 0 else if u.Stuck then 1 else mean (hiddenAll u.ms) fun l => ind (¬ Apart D l)
variable (P)
/-- What is lost at the end, and at each new proof, with N calls and n proofs in all. -/
def lastErr (N n : ℕ) : ℝ≥0∞ := ν * (N + n * keys P) / 2 ^ 128 + n * (N + 2 * n) / 2 ^ 256
def stepErr (N : ℕ) : ℝ≥0∞ :=
  .ofReal (faker P).stuck + 148 ^ 2 / 2 ^ 129 + 2 * ν * keys P / 2 ^ 128 + 9 * N / 2 ^ 256
variable {P}
def potential (last : ℝ≥0∞) (N r : ℕ) (u : State P σ) (D : Log (V P)) : ℝ≥0∞ :=
  if u.b.stale then 0 else if Good u D then
    crowdAhead ν r u.ms + (u.ms.map Made.clash).sum + last + r * stepErr P ν N else 1
end Vrf.Vole.Cipher
