import SpnFromLpn.Feistel.Cheap
import SpnFromLpn.Keyed.Tables

/-!
# Replacing small tables inside a cipher (Lemmas 8.4 and 9.11)

Suppose that two ciphers are products of independent factors, and differ only in factors on a few wires whose whole tables
look alike. An attacker on the ciphers then gives an attacker on one table, which fixes the other factors and answers the
queries itself.
-/

noncomputable section
namespace SpnFromLpn.Feistel
open Complexity Cryptography Equiv

variable {V W : Type} [Fintype V] [Fintype W] {S m n : ℕ} {ε : ℝ} {μ ν : Law (Perm (W → F2))}

/-- Two products that differ only in tables on the wires `V` that circuits of size `S` tell apart with advantage at most
`ε`. The number counts these tables together with the gates of the other factors. -/
inductive Hybrid (V : Type) [Fintype V] (S : ℕ) (ε : ℝ) : ℕ → Law (Perm (W → F2)) → Law (Perm (W → F2)) → Prop
  | same {n : ℕ} {μ : Law _} : AlwaysCheap n μ → Hybrid V S ε n μ μ
  | replace (e : V ↪ W) {μ ν : Law (Perm (V → F2))} : μ ≈[S, ε] ν → Hybrid V S ε 1 (μ.map (onWires e)) (ν.map (onWires e))
  | mul {m n : ℕ} {μ ν μ' ν' : Law _} :
    Hybrid V S ε m μ ν → Hybrid V S ε n μ' ν' → Hybrid V S ε (m + n) (μ * μ') (ν * ν')

theorem Hybrid.mono (h : Hybrid V S ε m μ ν) (le : m ≤ n) : Hybrid V S ε n μ ν := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le le
  simpa only [mul_one] using h.mul (.same (n := d) .one)

/-- The table of the inverse is the transpose. -/
theorem isProj_inv : IsProj fun π : Perm (V → F2) => π⁻¹ :=
  isProj_of_entries fun x y => .inr ⟨y, x, fun _ => Perm.inv_eq_iff_eq.trans eq_comm⟩

theorem Hybrid.inv (h : Hybrid V S ε n μ ν) : Hybrid V S ε n (μ.map (·⁻¹)) (ν.map (·⁻¹)) := by
  induction h with
  | same cheap => exact .same (cheap.map fun _ => Cheap.symm)
  | replace e alike => simpa only [Law.map_map, map_inv] using Hybrid.replace e (alike.map_proj isProj_inv)
  | mul _ _ ih ih' =>
    rw [mul_map_inv, mul_map_inv, Nat.add_comm]
    exact ih'.mul ih

/-- A bound on the cost of looking up a value in a table. -/
def lookupCost (V : Type) [Fintype V] : ℕ := 5 * (2 ^ Fintype.card V) ^ 3

theorem hasCirc_lookup (e : V ↪ W) : HasCirc (fun p : Perm (V → F2) × (W → F2) => onWires e p.1 p.2) (lookupCost V) := by
  classical
  have row (x : V → F2) : HasCirc (fun p : Perm (V → F2) × (W → F2) => p.1 x) _ :=
    (HasCirc.sum Finset.univ (f := fun y p => bit (α := Perm (V → F2)) (x, y) p.1 • y) fun y _ =>
      HasCirc.smul (s := 0) (t := 0) (IsProj.id.fst.bit _).hasCirc (IsProj.const y).hasCirc).congr
        fun p => by simp [bit_perm]
  have value := HasCirc.cases (t := 0) (a := fun (p : Perm (V → F2) × (W → F2)) v => p.2 (e v))
    (IsProj.hasCirc (by fun_prop)) row
  have write : IsProj fun p : (Perm (V → F2) × (W → F2)) × (V → F2) => Function.extend e p.2 p.1.2 := by
    refine .pi fun w => ?_
    by_cases inside : ∃ v, e v = w
    · obtain ⟨v, rfl⟩ := inside
      simp only [e.injective.extend_apply]
      fun_prop
    · simp only [Function.extend_apply' _ _ _ inside]
      fun_prop
  refine (value.share (write.hasCirc (s := 0))).mono ?_
  have small : Fintype.card V < 2 ^ Fintype.card V := Nat.lt_two_pow_self
  simp only [lookupCost, len_fun, len_F2, Finset.card_univ, Fintype.card_fun, ZMod.card]
  generalize 2 ^ Fintype.card V = B at small ⊢
  nlinarith [Nat.mul_le_mul_left (B * B) small.le, Nat.mul_le_mul_left (B * Fintype.card V) (show 1 ≤ B by omega)]

theorem cheap_onWires (e : V ↪ W) (π : Perm (V → F2)) : Cheap (lookupCost V) (onWires e π) :=
  have circ (π : Perm (V → F2)) := (hasCirc_lookup e).comp_proj ((IsProj.const π).prodMk IsProj.id)
  ⟨circ π, circ π⁻¹⟩

theorem Hybrid.alwaysCheap (h : Hybrid V S ε n μ ν) :
    AlwaysCheap (n * lookupCost V) μ ∧ AlwaysCheap (n * lookupCost V) ν := by
  induction h with
  | same cheap => exact and_self_iff.2 (cheap.mono (Nat.le_mul_of_pos_right _ (by unfold lookupCost; positivity)))
  | replace e _ =>
    constructor <;> intro _ h <;> obtain ⟨π, -, rfl⟩ := Law.mem_support_map.1 h <;>
      exact (cheap_onWires e π).mono (one_mul _).ge
  | mul _ _ ih ih' => exact Nat.add_mul .. ▸ ⟨ih.1.mul ih'.1, ih.2.mul ih'.2⟩

/-- One table is replaced between two fixed permutations. -/
theorem replace_one (e : V ↪ W) {μ ν : Law (Perm (V → F2))} (alike : μ ≈[S, ε] ν) {a b : Perm (W → F2)} {u v s : ℕ}
    (ha : Cheap u a) (hb : Cheap v b) (hS : s * (2 * (u + lookupCost V + v) + 3 * Fintype.card W + 1) ≤ S) :
    OracleIndist s ε (μ.map fun π => bothWays (a * onWires e π * b)) (ν.map fun π => bothWays (a * onWires e π * b)) := by
  have answer {table : Perm (V → F2) → Perm (V → F2)} (ht : IsProj table) {f g : (W → F2) → W → F2} {u v : ℕ}
      (hf : HasCirc f u) (hg : HasCirc g v) :
      HasCirc (fun p : Perm (V → F2) × Bool × (W → F2) => f (onWires e (table p.1) (g p.2.2))) (u + lookupCost V + v) :=
    (hf.comp ((hasCirc_lookup e).comp
      (HasCirc.prodMk (s := 0) (ht.comp IsProj.id.fst).hasCirc (hg.comp_proj IsProj.id.snd.snd)))).mono (by omega)
  exact alike.oracleIndist (O := fun π => bothWays (a * onWires e π * b))
    (hasCirc_direction IsProj.id.snd.fst (answer IsProj.id ha.1 hb.1) ((answer isProj_inv hb.2 ha.2).mono (by omega)))
    (by rwa [len_fun, len_F2, mul_one])

/-- A mixture over the values of a random factor. -/
theorem oracleIndist_bind_support {Ξ Q R : Type} [Bits Q] [Bits R] (ρ : Law Ξ) {f g : Ξ → Law (Q → R)}
    (h : ∀ ξ ∈ ρ.support, OracleIndist S ε (f ξ) (g ξ)) : OracleIndist S ε (ρ.bind f) (ρ.bind g) := fun D hD => by
  rw [Law.pr_bind, Law.pr_bind, ← Law.ex_sub, abs_le]
  exact ⟨ρ.const_le_ex_support fun ξ hξ => (abs_le.1 (h ξ hξ D hD)).1,
    ρ.ex_le_const_support fun ξ hξ => (abs_le.1 (h ξ hξ D hD)).2⟩

/-- **The hybrid argument.** -/
theorem Hybrid.oracleIndist (h : Hybrid V S ε n μ ν) (nonneg : 0 ≤ ε) {s : ℕ}
    (hS : s * (2 * (n * lookupCost V) + 3 * Fintype.card W + 1) ≤ S) :
    OracleIndist s (n * ε) (μ.map bothWays) (ν.map bothWays) := by
  generalize total : n * lookupCost V = B at hS
  suffices ∀ {a b : Perm (W → F2)} {u v : ℕ}, Cheap u a → Cheap v b → u + n * lookupCost V + v = B →
      OracleIndist s (n * ε) (μ.map fun π => bothWays (a * π * b)) (ν.map fun π => bothWays (a * π * b)) by
    simpa only [one_mul, mul_one] using this (u := 0) (v := 0) .one .one (by omega)
  clear total
  induction h with
  | same _ => exact fun _ _ _ => (OracleIndist.refl _).mono le_rfl (by positivity)
  | replace e alike =>
    rintro a b u v ha hb rfl
    rw [one_mul] at hS
    rw [Nat.cast_one, one_mul]
    exact replace_one e alike ha hb hS
  | @mul m n μ ν μ' ν' late early ih ih' =>
    intro a b u v ha hb total
    rw [Nat.add_mul] at total
    rw [Nat.cast_add, add_mul]
    refine OracleIndist.trans (ν := (ν * μ').map fun π => bothWays (a * π * b)) ?_ ?_
    · rw [mul_eq_bind', mul_eq_bind', Law.bind_map, Law.bind_map]
      refine oracleIndist_bind_support _ fun σ hσ => ?_
      simpa only [Law.map_map, mul_assoc] using ih ha ((early.alwaysCheap.1 σ hσ).mul hb) (by omega)
    · rw [mul_eq_bind, mul_eq_bind, Law.bind_map, Law.bind_map]
      refine oracleIndist_bind_support _ fun σ hσ => ?_
      simpa only [Law.map_map, mul_assoc] using ih' (ha.mul (late.alwaysCheap.2 σ hσ)) hb (by omega)

end SpnFromLpn.Feistel
