import KeysThatCompose.Counting.Sums
import KeysThatCompose.Derivations.EfficientRules

/-! # Wide rounds are carried out in polynomial time -/

noncomputable section
namespace KeysThatCompose.Counting
open Complexity Cryptography Derivations Finset

variable {α α' : Type} {e : α → Tree} {e' : α' → Tree} {V K M G X S : α → Type} [∀ a, Coded (V a)] [∀ a, Coded (K a)]
  [∀ a, Coded (M a)] [∀ a, Coded (G a)] [∀ a, Coded (X a)] [∀ a, Coded (S a)] {D width : α → ℕ}

structure PWideRound (e : α → Tree) (ρ : ∀ a, WideRound (V a) (K a) (M a) (G a) (X a) (S a)) : Prop where
  inference : PInference (ext e fun a => V a × K a) fun p => (ρ p.1).inference p.2
  left : PTime (ext e fun a => V a × K a) fun p => (ρ p.1).left p.2
  right : PTime (ext e fun a => V a × K a) fun p => (ρ p.1).right p.2
  weight : PTime (ext e fun a => (V a × K a) × V a) fun p => (ρ p.1).weight p.2.1 p.2.2
  test : PTime (ext e fun a => (V a × K a) × M a) fun p => (ρ p.1).test p.2.1 p.2.2
  sources : PTime (ext e V) fun p => (ρ p.1).sources p.2

namespace PWideRound
variable {ρ σ : ∀ a, WideRound (V a) (K a) (M a) (G a) (X a) (S a)}

theorem pull (h : PWideRound e ρ) (φ : α' → α) (hφ : PTree e' fun a => e (φ a)) : PWideRound e' fun a => ρ (φ a) :=
  have gate := hφ.ext_map fun a => V a × K a
  ⟨h.inference.pull _ gate, h.left.pull _ gate, h.right.pull _ gate,
    h.weight.pull _ (hφ.ext_map fun a => (V a × K a) × V a), h.test.pull _ (hφ.ext_map fun a => (V a × K a) × M a),
    h.sources.pull _ (hφ.ext_map V)⟩

@[ptime] theorem ite {c : α → Prop} [∀ a, Decidable (c a)] (hc : PDec e c) (hρ : PWideRound e ρ) (hσ : PWideRound e σ) :
    PWideRound e fun a => if c a then ρ a else σ a where
  inference := by simpa only [apply_ite WideRound.inference, ite_apply] using hρ.inference.ite hc.weaken hσ.inference
  left := (PTime.ite hc.weaken hρ.left hσ.left).congr fun _ => by split_ifs <;> rfl
  right := (PTime.ite hc.weaken hρ.right hσ.right).congr fun _ => by split_ifs <;> rfl
  weight := (PTime.ite hc.weaken hρ.weight hσ.weight).congr fun _ => by split_ifs <;> rfl
  test := (PTime.ite hc.weaken hρ.test hσ.test).congr fun _ => by split_ifs <;> rfl
  sources := (PTime.ite hc.weaken hρ.sources hσ.sources).congr fun _ => by split_ifs <;> rfl

end PWideRound

@[ptime] theorem ptime_part {j : α → ℕ} (parts : PTime e fun a => 2 ^ D a) (hj : PTime e j) :
    PTime e fun a => part (D a) (j a) :=
  hj.modNat parts

theorem ptime_width {r : α → ℕ} (hD : PTime e D) (parts : PTime e fun a => 2 ^ D a) (hr : PTime e r) :
    PTime e fun a => 2 ^ (D a - r a) :=
  .powNat (.const 2) (by ptime) (parts.pbound.of_le fun _ => Nat.pow_le_pow_right Nat.two_pos (Nat.sub_le ..))

@[ptime] theorem pround_narrow [∀ a, AddCommGroup (M a)] {ρ : ∀ a, WideRound (V a) (K a) (M a) (G a) (X a) (S a)}
    (hM : PAdd e M) (parts : PTime e fun a => 2 ^ D a) (h : PWideRound e ρ) : PRound e fun a => (ρ a).narrow (D a) := by
  obtain ⟨inference, left, right, weight, test, sources⟩ := h
  constructor <;> dsimp only [WideRound.narrow] <;> ptime

variable [∀ a, Fintype (V a)] {A : ∀ a, Line (V a) (G a)}

@[ptime] theorem pline_spread (hV : Listed e V) (parts : PTime e fun a => 2 ^ D a) (hwidth : PTime e width)
    (h : PLine e A) : PLine e fun a => spread (D a) (width a) (A a) := by
  obtain ⟨equations, listed, iff⟩ := h.scheme
  refine ⟨by dsimp only [spread]; ptime, fun a => (equations a).map fun q =>
    (q.1, fun i => ∑ j ∈ range (width a), if part (D a) j = i.2 then q.2 i.1 else 0), by ptime, fun a s c => ?_⟩
  simp only [mem_spread, iff, List.forall_mem_map, dotProduct, Fintype.sum_prod_type, sum_mul, mul_sum]
  simp [sum_comm (t := range (width a))]

variable [∀ a, Group (G a)] [∀ a, AddCommGroup (M a)] [∀ a, Zero (K a)]

@[ptime] theorem pround_halve (hG : PGroup e G) (hM : PAdd e M) (zero : PTime e fun a => (0 : K a))
    (parts : PTime e fun a => 2 ^ D a) (hwidth : PTime e width) (h : PLine e A) :
    PRound e fun a => halve (K := K a) (M := M a) (X := X a) (S := S a) (D a) (width a) (A a) := by
  constructor <;> dsimp only [halve] <;> ptime

theorem pderivation_narrow {Δ : ∀ a, WideDerivation (V a) (K a) (M a) (G a) (X a) (S a)} (hG : PGroup e G)
    (hV : Listed e V) (hM : PAdd e M) (zero : PTime e fun a => (0 : K a)) (hD : PTime e D)
    (parts : PTime e fun a => 2 ^ D a) (line : PLine (ext e fun _ => ℕ) fun p => (Δ p.1).line p.2)
    (round : PWideRound (ext e fun _ => ℕ) fun p => (Δ p.1).round p.2)
    (read : PTime (ext e fun a => Holding (V a) (X a)) fun p => (Δ p.1).read p.2) :
    PDerivation e fun a => (Δ a).narrow (D a) := by
  constructor <;> dsimp only [WideDerivation.narrow] <;> ptime [ptime_width]

end KeysThatCompose.Counting
