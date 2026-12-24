import DepthHierarchy.Sequents
import Shared.Complexity.Math.ListSum
/-!
# Outlines of refutations

A short refutation is easier to write, and to translate, as an outline with nested lemmas. To prove a line `Γ`, one may first
prove `Δ, Γ`, and from then on use the lemma `Δ` any number of times. The rules of LK take their premises from the lemmas, and
weakening is implicit. The cost of an outline counts each premise of each rule, so it plays the part of the measure `‖Π‖` of
Section 13: a lift multiplies it by a factor that depends only on the tables.
-/
namespace DepthHierarchy.Upper
open ProofSystems LK
variable {V : Type}

/-- The clauses and the formulas that an outline may use. -/
structure System (V : Type) where
  clauses : Set (Fin 3 → Literal V)
  Allowed : Formula V → Prop
  allowed_lit : ∀ l, Allowed (.lit l)
  allowed_neg : ∀ {φ}, Allowed φ → Allowed φ.neg
  /-- The number of cases that one step of a short argument may distinguish. It matters only in `Short`. -/
  breadth : ℕ
  two_le : 2 ≤ breadth

/-- `Proves S H Γ n`: the line `Γ` follows from the lemmas `H` at cost at most `n`. A lemma `Δ` stands for the line `Δ, Γ`, so the
lemma `[θ]` is the usual premise `θ, Γ` of a rule. -/
inductive Proves (S : System V) : Set (Line V) → Line V → ℕ → Prop
  | share {H Γ a b n} (Δ : Line V) : (∀ φ ∈ Δ, S.Allowed φ) → Proves S H (Δ ++ Γ) a → Proves S (insert Δ H) Γ b →
      a + b + Δ.length ≤ n → Proves S H Γ n
  | earlier {H : Set (Line V)} {Γ Δ n} : Δ ∈ H → Δ ⊆ Γ → 0 < n → Proves S H Γ n
  | clause {H n C} {Γ : Line V} : C ∈ S.clauses → (∀ j, .lit (C j) ∈ Γ) → 0 < n → Proves S H Γ n
  | excludedMiddle {H n} {Γ : Line V} (y : V) : (∀ b, .lit (y, b) ∈ Γ) → 0 < n → Proves S H Γ n
  | cut {H : Set (Line V)} {Γ n} (φ : Formula V) : [φ] ∈ H → [φ.neg] ∈ H → 0 < n → Proves S H Γ n
  | or {H : Set (Line V)} {Γ : Line V} {n θ Θ} : .or Θ ∈ Γ → θ ∈ Θ → [θ] ∈ H → 0 < n → Proves S H Γ n
  | and {H : Set (Line V)} {Γ : Line V} {n Θ} : .and Θ ∈ Γ → (∀ θ ∈ Θ, [θ] ∈ H) → Θ.length < n → Proves S H Γ n

/-- `τ` is refuted by an outline of cost at most `n`, whose formulas are in the class `A` and have size at most `n`. -/
def HasOutline (τ : ThreeCNF) (A : Formula τ.Var → Prop) (n : ℕ) : Prop :=
  ∃ S : System τ.Var, S.clauses = Set.range τ.lit ∧ (∀ φ, S.Allowed φ → A φ ∧ φ.size ≤ n) ∧ Proves S ∅ [] n

namespace Proves
variable {S : System V} {H H' : Set (Line V)} {Γ Γ' Δ : Line V} {a b n n' : ℕ}

theorem pos (h : Proves S H Γ n) : 0 < n := by induction h <;> omega

theorem weaken (h : Proves S H Γ n) (hH : H ⊆ H') (hΓ : Γ ⊆ Γ') (hn : n ≤ n') : Proves S H' Γ' n' := by
  induction h generalizing H' Γ' n' with
  | share Δ allowed _ _ cost ih₁ ih₂ =>
    refine .share Δ allowed (ih₁ hH ?_ le_rfl) (ih₂ (Set.insert_subset_insert hH) hΓ le_rfl) (cost.trans hn)
    exact List.append_subset.2 ⟨List.subset_append_left _ _, List.subset_append_of_subset_right _ hΓ⟩
  | earlier h sub => exact .earlier (hH h) (List.Subset.trans sub hΓ) (by omega)
  | clause h sub => exact .clause h (fun j => hΓ (sub j)) (by omega)
  | excludedMiddle y sub => exact .excludedMiddle y (fun b => hΓ (sub b)) (by omega)
  | cut φ h₁ h₂ => exact .cut φ (hH h₁) (hH h₂) (by omega)
  | or h hθ premise => exact .or (hΓ h) hθ (hH premise) (by omega)
  | and h premises => exact .and (hΓ h) (fun θ hθ => hH (premises θ hθ)) (by omega)

theorem mono (h : Proves S H Γ n) (hn : n ≤ n') : Proves S H Γ n' := h.weaken (fun _ => id) (fun _ => id) hn

/-- Reasoning by cases on the formulas of a proved line `Δ`. -/
theorem byCases (allowed : ∀ φ ∈ Δ, S.Allowed φ) (h : Proves S H (Δ ++ Γ) a)
    (each : ∀ φ ∈ Δ, Proves S (insert [φ] H) Γ b) : Proves S H Γ (a + Δ.length * (b + 1)) := by
  induction Δ generalizing a with
  | nil => simpa using h
  | cons φ Δ ih =>
    rw [List.forall_mem_cons] at allowed each
    have first : Proves S H (Δ ++ Γ) (a + b + 1) :=
      .share [φ] (by simpa using allowed.1) h (each.1.weaken (fun _ => id) (by simp) le_rfl) le_rfl
    exact (ih allowed.2 first each.2).mono (by rw [List.length_cons, Nat.succ_mul]; omega)

/-- Proving many lemmas, one after the other. -/
theorem shareAll {ι : Type} {w : ℕ} (L : ι → Line V) (is : List ι) (allowed : ∀ i ∈ is, ∀ φ ∈ L i, S.Allowed φ)
    (length : ∀ i ∈ is, (L i).length ≤ w) (each : ∀ i ∈ is, Proves S H (L i ++ Γ) a)
    (rest : ∀ H', H ⊆ H' → (∀ i ∈ is, L i ∈ H') → Proves S H' Γ b) : Proves S H Γ (b + is.length * (a + w)) := by
  induction is generalizing H with
  | nil => simpa using rest H (fun _ => id) (by simp)
  | cons i is ih =>
    rw [List.forall_mem_cons] at allowed length each
    have more : H ⊆ insert (L i) H := Set.subset_insert _ _
    refine .share (L i) allowed.1 each.1 (ih allowed.2 length.2
      (fun j hj => (each.2 j hj).weaken more (fun _ => id) le_rfl) fun H' sub all =>
        rest H' (fun _ h => sub (more h)) (List.forall_mem_cons.2 ⟨sub (Set.mem_insert _ _), all⟩)) ?_
    have := length.1
    rw [List.length_cons, Nat.succ_mul]; omega

/-- The ∧-rule in its usual form. -/
theorem andRule {Θ} (h : .and Θ ∈ Γ) (allowed : ∀ θ ∈ Θ, S.Allowed θ) (each : ∀ θ ∈ Θ, Proves S H (θ :: Γ) a) :
    Proves S H Γ (1 + Θ.length * (a + 2)) :=
  (shareAll (w := 1) (fun θ => [θ]) Θ (by simpa using allowed) (by simp) each
    fun _ _ all => .and h all (Nat.lt_succ_self _)).mono (by simp only [Nat.mul_add]; omega)

end Proves

theorem HasOutline.mono {τ : ThreeCNF} {A A' n n'} (h : HasOutline τ A n) (hA : ∀ φ, A φ → A' φ) (hn : n ≤ n') :
    HasOutline τ A' n' := by
  obtain ⟨S, clauses, allowed, proof⟩ := h
  exact ⟨S, clauses, fun φ hφ => ⟨hA φ (allowed φ hφ).1, (allowed φ hφ).2.trans hn⟩, proof.mono hn⟩

end DepthHierarchy.Upper
