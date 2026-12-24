import QuantumLubyRackoff.Pseudorandom.Classical
import QuantumLubyRackoff.Pseudorandom.Reduction
import Shared.LinearAlgebra.Growth

/-! # Hybrid arguments against quantum circuits

Two familiar rules hold when the queries are in superposition: indistinguishability of oracles is transitive, and it passes
through a small circuit. So a pseudorandom function that is used in the rounds of a network may be replaced by a uniform one. -/

noncomputable section
namespace QuantumLubyRackoff.Reduction
open Equiv Filter Function Shared.Quantum
open Shared (PolyBounded)
open Complexity (Bits len Faithful LinearBits HasCirc IsProj)
open Cryptography (HasOracleCirc)

/-! ## The network as a Boolean circuit -/

section Network
variable {Q R G : Type} [Bits Q] [Bits R] [AddCommGroup G] [Bits G] [LinearBits G] {r s : ℕ}

theorem hasOracleCirc_nthRound (k : ℕ) {f : (Q → R) → G → G} (h : HasOracleCirc f s) :
    HasOracleCirc (fun O => ⇑(nthRound k (f O))) (s + len G) := by
  have left : HasCirc (fun p : (G × G) × G => (p.1.1 + p.2, p.1.2)) (0 + 0 + len G + 0) :=
    (IsProj.id.fst.fst.hasCirc.add IsProj.id.snd.hasCirc).prodMk IsProj.id.fst.snd.hasCirc
  have right : HasCirc (fun p : (G × G) × G => (p.1.1, p.1.2 + p.2)) (0 + (0 + 0 + len G)) :=
    IsProj.id.fst.fst.hasCirc.prodMk (IsProj.id.fst.snd.hasCirc.add IsProj.id.snd.hasCirc)
  unfold nthRound
  split
  · exact ((h.comp_proj IsProj.id.snd).share left.hasOracleCirc).mono (by omega)
  · exact ((h.comp_proj IsProj.id.fst).share right.hasOracleCirc).mono (by omega)

theorem hasOracleCirc_feistel {f : (Q → R) → Fin r → G → G} (h : ∀ i, HasOracleCirc (f · i) s) :
    HasOracleCirc (fun O => ⇑(feistel (f O))) (r * (s + len G)) ∧
      HasOracleCirc (fun O => ⇑(feistel (f O)).symm) (r * (s + len G)) := by
  induction r with
  | zero => exact ⟨IsProj.id.hasCirc.hasOracleCirc, IsProj.id.hasCirc.hasOracleCirc⟩
  | succ r ih =>
    obtain ⟨forward, backward⟩ := ih (f := fun O i => f O i.castSucc) fun i => h i.castSucc
    have last := hasOracleCirc_nthRound r (h (.last r))
    have undo : HasOracleCirc (fun O => ⇑(nthRound r (f O (.last r))).symm) (s + len G) := by simpa only [nthRound_symm]
    rw [add_one_mul r]
    exact ⟨(last.comp forward).mono (by omega), backward.comp undo⟩

theorem hasOracleCirc_bothWays {f : (Q → R) → Fin r → G → G} (h : ∀ i, HasOracleCirc (f · i) s) :
    HasOracleCirc (fun O => bothWays (feistel (f O))) (2 * (r * (s + len G)) + 6 * len G) := by
  obtain ⟨forward, backward⟩ := hasOracleCirc_feistel h
  have select := HasCirc.ite (α := (Bool × G × G) × (G × G) × G × G) ((IsProj.id.fst.fst.bit ()).hasCirc (s := 0))
    (IsProj.id.snd.snd.hasCirc (s := 0)) (IsProj.id.snd.fst.hasCirc (s := 0))
  refine ((((forward.prodMk backward).comp_proj IsProj.id.snd).share select.hasOracleCirc).congr ?_).mono
    (by rw [Complexity.len_prod]; omega)
  rintro O ⟨_ | _, x⟩ <;> rfl

end Network

/-! ## Oracles that look alike -/

variable {gates : Set QGate} {X Y X' Y' K : ℕ → Type} [∀ n, Bits (X n)] [∀ n, Bits (Y n)] [∀ n, Bits (X' n)] [∀ n, Bits (Y' n)]

/-- Security holds against any polynomial size, and with room to spare in the advantage. -/
theorem eventually_le_half {game : ∀ n, CircuitAttacker gates (X n) (Y n) → ℝ} (secure : QuantumSecure gates game) {S : ℕ → ℕ}
    (polynomial : PolyBounded S) (c : ℕ) : ∀ᶠ n in atTop, ∀ D, D.size ≤ S n → game n D ≤ 1 / (n ^ c : ℕ) / 2 := by
  obtain ⟨d, small⟩ := Shared.polyBounded_iff_eventually.1 polynomial
  filter_upwards [secure (c + 1 + d), small, eventually_ge_atTop 2] with n secure small large D size
  have power {e : ℕ} (le : e ≤ c + 1 + d) : n ^ e ≤ n ^ (c + 1 + d) := Nat.pow_le_pow_right (by omega) le
  refine (secure D (size.trans (small.trans (power (by omega))))).trans ?_
  rw [div_div]
  exact one_div_le_one_div_of_le (mul_pos (mod_cast Nat.pow_pos (by omega)) two_pos)
    (mod_cast (Nat.mul_le_mul_left (n ^ c) large).trans (power (e := c + 1) (by omega)))

variable (gates) in
/-- Circuits of polynomial size cannot tell an oracle drawn from `μ n` from one drawn from `ν n`. -/
def LookAlike (μ ν : ∀ n, Law (X n → Y n)) : Prop := QuantumSecure gates fun n D => circuitAdvantage D (μ n) (ν n)

theorem LookAlike.refl (μ : ∀ n, Law (X n → Y n)) : LookAlike gates μ μ := fun _ => .of_forall fun _ _ _ => by
  simp only [circuitAdvantage, sub_self, abs_zero]
  positivity

theorem LookAlike.trans {μ ν ρ : ∀ n, Law (X n → Y n)} (h : LookAlike gates μ ν) (h' : LookAlike gates ν ρ) :
    LookAlike gates μ ρ := fun c => by
  filter_upwards [eventually_le_half h (PolyBounded.id.pow c) c, eventually_le_half h' (PolyBounded.id.pow c) c]
    with n first second D size
  exact (abs_sub_le _ _ _).trans ((add_le_add (first D size) (second D size)).trans_eq (add_halves _))

variable [∀ n, Faithful (X n)] [∀ n, AddCommGroup (Y n)] [∀ n, LinearBits (Y n)] [∀ n, Faithful (X' n)] (hG : IsGateSet gates)
include hG

/-- The bounds of Theorems 1.2 and 1.3 are negligible for polynomially many queries. -/
theorem LookAlike.of_bound [∀ n, Fintype (X n)] [∀ n, DecidableEq (X n)] [∀ n, Nonempty (X n)] [∀ n, Fintype (Y n)]
    [∀ n, DecidableEq (Y n)] (onto : ∀ n, Surjective (toBools : X n → _)) {μ ν : ∀ n, Law (X n → Y n)}
    (bound : ∀ n A, advantage A (μ n) (ν n) ≤ 26 * A.queries ^ 3 / √(2 ^ n)) : LookAlike gates μ ν := by
  refine secure_of_reduction (LookAlike.refl μ) 0 fun n _ D => ⟨D, ?_, Nat.le_add_right _ _⟩
  obtain ⟨A, queries, agree⟩ := exists_attacker hG (onto n) D
  rw [agree, ← queries]
  exact le_add_of_nonneg_of_le (abs_nonneg _) (bound n A)

/-- Oracles that look alike still do so behind a small Boolean circuit `T n k`. The key `k` is wired into the attacker. -/
theorem LookAlike.behind {μ ν : ∀ n, Law (X' n → Y' n)} (h : LookAlike gates μ ν) (onto : ∀ n, Surjective (toBools : X n → _))
    (keys : ∀ n, Law (K n)) (T : ∀ n, K n → (X' n → Y' n) → X n → Y n) {s : ℕ → ℕ}
    (circuit : ∀ n, ∀ k ∈ (keys n).support, HasOracleCirc (T n k) (s n))
    (small : PolyBounded fun n => s n + len (X' n) + len (Y' n) + len (Y n)) :
    LookAlike gates (fun n => (keys n).bind fun k => (μ n).map (T n k)) fun n => (keys n).bind fun k => (ν n).map (T n k) := by
  obtain ⟨b, polynomial, le⟩ : ∃ b, PolyBounded b ∧ ∀ n, s n * (6 * len (X' n) + len (Y' n) + 21) + len (Y n) ≤ b n :=
    ⟨_, (small.mul (((PolyBounded.const 6).mul small).add (.const 21))).add small,
      fun n => Nat.add_le_add (Nat.mul_le_mul (by omega) (by omega)) (by omega)⟩
  intro c
  filter_upwards [eventually_le_half h (S := fun n => n ^ c + b n * n ^ c) (by fun_prop) c] with n secure D size
  have each (k) (mem : k ∈ (keys n).support) : circuitAdvantage D ((μ n).map (T n k)) ((ν n).map (T n k)) ≤ 1 / (n ^ c : ℕ) := by
    obtain ⟨D', -, size', same⟩ := (Answers.of_circuit hG (circuit n k mem) (le n)).simulate (onto n) D
    rw [circuitAdvantage, ← same, ← same]
    exact (secure D' (size'.size.trans (Nat.add_le_add size (Nat.mul_le_mul_left _ ((queries_le_size D).trans size))))).trans
      (half_le_self (by positivity))
  refine le_trans ?_ ((keys n).ex_le_const_support each)
  exact (keys n).abs_ex_sub_le fun _ => le_rfl

/-- An attacker need not use its inverse queries. -/
theorem LookAlike.forward {E E' : ∀ n, Law (Perm (Block n))}
    (h : LookAlike gates (fun n => (E n).map bothWays) fun n => (E' n).map bothWays) :
    LookAlike gates (fun n => (E n).map fun π => ⇑π) fun n => (E' n).map fun π => ⇑π :=
  h.behind hG (X := Block) (Y := Block) (fun _ => toBools_surjective) (fun _ => .pure ()) (fun _ _ O x => O (false, x))
    (fun _ _ _ => HasOracleCirc.query.comp_proj ((IsProj.const false).prodMk .id))
    (by simp; fun_prop)

/-- Let the round functions `f n k O` have small circuits with the oracle `O`. If `O` is pseudorandom, the network looks as if
`O` were uniform. The sizes leave room for one call, which takes `n` gates, since a Boolean oracle gate returns one bit. -/
theorem lookAlike_network [∀ n, Finite (X' n)] {r : ℕ} {F : ∀ n, Law (X' n → Word n)}
    (secure : QuantumSecure gates fun n => prfAdvantage (F n)) (keys : ∀ n, Law (K n))
    (f : ∀ n, K n → (X' n → Word n) → Fin r → Word n → Word n) (c : ℕ)
    (circuit : ∀ n, ∀ k ∈ (keys n).support, ∀ i, HasOracleCirc (f n k · i) (n ^ c + c + n))
    (short : PolyBounded fun n => len (X' n)) :
    LookAlike gates (fun n => (keys n).bind fun k => (F n).map fun O => bothWays (feistel (f n k O)))
      fun n => (keys n).bind fun k => law fun O => bothWays (feistel (f n k O)) :=
  LookAlike.behind hG (X := fun n => Bool × Block n) (Y := Block) secure (fun _ => toBools_bool_prod_surjective) keys _
    (fun n k mem => hasOracleCirc_bothWays (circuit n k mem)) (by simp; fun_prop)

end QuantumLubyRackoff.Reduction
