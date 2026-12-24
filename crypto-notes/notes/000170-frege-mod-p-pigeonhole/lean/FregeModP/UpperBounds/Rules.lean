import FregeModP.UpperBounds.Game
/-!
# A few rules, which every complete system can imitate

The rules are those that turn a strategy of the Prover into a derivation. A complete system has a fixed derivation of
each, so by substitution it can use them at a constant cost.
-/
namespace FregeModP.UpperBounds
open ProofSystems
variable {p : ℕ} {U V : Type}

/-- Formulas in three variables, without MOD gates. -/
inductive Scheme | x | y | z | const (b : Bool) | not (θ : Scheme) | or (θ η : Scheme) | and (θ η : Scheme)
  deriving DecidableEq

scoped prefix:max "∼" => Scheme.not
scoped infixr:65 " ⋎ " => Scheme.or
scoped infixr:70 " ⋏ " => Scheme.and

namespace Scheme

def eval (a b c : Bool) : Scheme → Bool
  | x => a | y => b | z => c
  | const v => v
  | ∼θ => !θ.eval a b c
  | θ ⋎ η => θ.eval a b c || η.eval a b c
  | θ ⋏ η => θ.eval a b c && η.eval a b c

/-- The instance in which the variables stand for `A`, `B` and `C`. -/
def inst (A B C : Formula p V) : Scheme → Formula p V
  | x => A | y => B | z => C
  | const v => .const v
  | ∼θ => .not (θ.inst A B C)
  | θ ⋎ η => .or (θ.inst A B C) (η.inst A B C)
  | θ ⋏ η => .and (θ.inst A B C) (η.inst A B C)

def formula (p : ℕ) : Scheme → Formula p ℕ := inst (.var 0) (.var 1) (.var 2)

theorem formula_modFree (θ : Scheme) : (θ.formula p).ModFree := by
  induction θ <;> simp_all [formula, inst, Formula.ModFree]

theorem eval_formula (θ : Scheme) (v : ℕ → Bool) : (θ.formula p).eval v = θ.eval (v 0) (v 1) (v 2) := by
  induction θ <;> simp_all [formula, inst, eval, Formula.eval]

theorem subst_formula (θ : Scheme) (τ : ℕ → Formula p V) : (θ.formula p).subst τ = θ.inst (τ 0) (τ 1) (τ 2) := by
  induction θ <;> simp_all [formula, inst, Formula.subst]

end Scheme

open Scheme (x y z)

/-- Each rule is a list of premises and a conclusion. -/
def rules : List (List Scheme × Scheme) := [
  -- A conjunction implies its conjuncts, so it is false if two of them contradict each other.
  ([], ∼(x ⋏ y) ⋎ x),
  ([∼y ⋎ z], ∼(x ⋏ y) ⋎ z),
  ([∼y ⋎ x, ∼y ⋎ ∼x], ∼y),
  -- Reasoning by cases, and by contradiction.
  ([], ∼(.const false ⋏ x)),
  ([∼(x ⋏ z), ∼(y ⋏ z)], ∼((x ⋎ y) ⋏ z)),
  ([x, ∼(x ⋏ y)], ∼y),
  ([∼(∼x ⋏ .const true)], x),
  -- The truth tables.
  ([], .const true), ([], ∼(.const false)), ([], x ⋎ ∼x), ([], ∼x ⋎ ∼∼x),
  ([], x ⋎ y ⋎ ∼(x ⋎ y)), ([], x ⋎ ∼y ⋎ (x ⋎ y)), ([], ∼x ⋎ y ⋎ (x ⋎ y)), ([], ∼x ⋎ ∼y ⋎ (x ⋎ y)),
  ([], x ⋎ y ⋎ ∼(x ⋏ y)), ([], x ⋎ ∼y ⋎ ∼(x ⋏ y)), ([], ∼x ⋎ y ⋎ ∼(x ⋏ y)), ([], ∼x ⋎ ∼y ⋎ (x ⋏ y))]

theorem rules_sound {r : List Scheme × Scheme} (hr : r ∈ rules) :
    Entails (r.1.map (Scheme.formula p)) (r.2.formula p) := by
  have table : ∀ r ∈ rules, ∀ a b c, (∀ θ ∈ r.1, θ.eval a b c = true) → r.2.eval a b c = true := by decide
  intro v
  simpa only [List.forall_mem_map, Scheme.eval_formula] using table r hr (v 0) (v 1) (v 2)

/-- `A` has a derivation of height at most `n`, in which the variables of the rules stand for allowed formulas. -/
inductive Game.Derives (G : Game p V) : ℕ → Formula p V → Prop
  | given {n A} : G.Allows A → G.Given A ∨ ModAxiom A → Derives G (n + 1) A
  | rule {n A B C} (premises θ) : (premises, θ) ∈ rules → G.Allows A → G.Allows B → G.Allows C →
      (∀ η ∈ premises, Derives G n (η.inst A B C)) → Derives G (n + 1) (θ.inst A B C)

theorem Game.Derives.mono {G : Game p V} {n n' : ℕ} {A : Formula p V} (h : G.Derives n A) (le : n ≤ n' := by omega) :
    G.Derives n' A := by
  induction h generalizing n' with obtain ⟨n', rfl⟩ : ∃ k, n' = k + 1 := ⟨n' - 1, by omega⟩
  | given allowed given => exact .given allowed given
  | rule premises θ mem hA hB hC _ ih => exact .rule premises θ mem hA hB hC fun η hη => ih η hη (by omega)

variable {F : System p}

/-- A derivation from hypotheses continues any derivation that contains an instance of these hypotheses. -/
theorem derivation_subst {H : Formula p U → Prop} {H' : Formula p V → Prop} {lines old}
    (h : Derivation (F.Infers H) lines) (τ : U → Formula p V)
    (hold : Derivation (F.Infers H') old) (present : ∀ B, H B → B.subst τ ∈ old) :
    Derivation (F.Infers H') (lines.map (.subst τ) ++ old) := by
  induction h with
  | nil => exact hold
  | @cons earlier premises B _ infers sub ih =>
    cases infers with
    | hypothesis hB =>
      obtain ⟨premises, infers, sub⟩ := hold.exists_premises _ (present B hB)
      exact ih.cons infers (List.subset_append_of_subset_right _ sub)
    | modAxiom hB => exact ih.cons (.modAxiom (hB.subst τ)) (List.nil_subset _)
    | rule σ hr =>
      rw [List.map_cons, Formula.subst_subst]
      refine ih.cons (.rule _ hr) (List.subset_append_of_subset_left _ ?_)
      simpa [Function.comp_def, Formula.subst_subst] using List.map_subset (Formula.subst τ) sub

/-- Several derivations can be put one after the other. -/
theorem derivation_flatten {Line ι : Type} {R : List Line → Line → Prop} {Q : Line → Prop} {n : ℕ} (goal : ι → Line)
    (l : List ι) (h : ∀ i ∈ l, ∃ lines, Derivation R lines ∧ goal i ∈ lines ∧ lines.length ≤ n ∧ ∀ B ∈ lines, Q B) :
    ∃ lines, Derivation R lines ∧ (∀ i ∈ l, goal i ∈ lines) ∧ lines.length ≤ l.length * n ∧ ∀ B ∈ lines, Q B := by
  induction l with
  | nil => exact ⟨[], .nil, by simp⟩
  | cons i l ih =>
    obtain ⟨⟨first, derivation, _⟩, others⟩ := List.forall_mem_cons.1 h
    obtain ⟨rest, derivation', _⟩ := ih others
    clear h ih others
    rw [List.length_cons, Nat.succ_mul]
    exact ⟨first ++ rest, derivation.append derivation', by grind⟩

/-- **A complete system imitates the rules at a constant cost.** -/
theorem imitates_rules (hF : F.Complete) : ∃ c, ∀ (V : Type) (G : Game p V) n A, G.Derives n A →
    ∃ lines, Derivation (F.Infers G.Given) lines ∧ A ∈ lines ∧ lines.length ≤ (c + 2) ^ n ∧
      ∀ B ∈ lines, Within G.gates (G.logSize + 2 * c) (G.depth + c) B := by
  choose! proof derivation conclusion modFree using fun r (hr : r ∈ rules) =>
    hF _ _ (by simp [Scheme.formula_modFree]) (rules_sound hr)
  obtain ⟨c, small⟩ : ∃ c, ∀ r ∈ rules, proofSize (proof r) ≤ c := ⟨_, fun r => le_sum_map (proofSize ∘ proof)⟩
  refine ⟨c, fun V G n A h => ?_⟩
  induction h with
  | @given n A allowed given =>
    exact ⟨[A], Derivation.nil.cons (given.elim .hypothesis .modAxiom) (by simp), by simp,
      Nat.one_le_pow _ _ (by omega), List.forall_mem_singleton.2 allowed.mono⟩
  | @rule n A B C premises θ mem hA hB hC _ ih =>
    obtain ⟨old, hold, present, length, within⟩ := derivation_flatten _ premises ih
    let τ : ℕ → Formula p V | 0 => A | 1 => B | _ => C
    have allowed : ∀ i, G.Allows (τ i) | 0 => hA | 1 => hB | _ + 2 => hC
    refine ⟨_, derivation_subst (derivation _ mem) τ hold ?_, ?_, ?_, ?_⟩
    · exact List.forall_mem_map.2 fun η hη => η.subst_formula τ ▸ present η hη
    · exact List.mem_append_left _ (List.mem_map.2 ⟨_, conclusion _ mem, θ.subst_formula τ⟩)
    · have two : premises.length ≤ 2 := (by decide : ∀ r ∈ rules, r.1.length ≤ 2) _ mem
      rw [List.length_append, List.length_map, Nat.pow_succ', Nat.add_mul]
      exact Nat.add_le_add
        (((length_le_proofSize _).trans (small _ mem)).trans (Nat.le_mul_of_pos_right c (Nat.pow_pos (by omega))))
        (length.trans (Nat.mul_le_mul_right _ two))
    · refine List.forall_mem_append.2 ⟨List.forall_mem_map.2 fun D hD => ?_, within⟩
      have := (le_sum_map Formula.size hD).trans (small _ mem)
      exact (Within.subst allowed (modFree _ mem D hD)).mono

end FregeModP.UpperBounds
