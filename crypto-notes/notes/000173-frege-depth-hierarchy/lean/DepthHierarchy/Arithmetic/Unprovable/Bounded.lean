import DepthHierarchy.Arithmetic.Numbers
/-!
# Reading off the bound of a quantifier
-/
namespace DepthHierarchy.Arithmetic.Unprovable
open FirstOrder
variable {n : ℕ}

/-- If `∀' φ` is a formula ∀ x ≤ t, ψ(x), then `bound φ` is the term t. -/
def bound : Formula (n + 1) → Term n
  | .imp (.rel .le ts) _ => (ts 1).subst (Sum.elim Empty.elim (Fin.snoc (fun k => &k) 0))
  | _ => 0

@[simp] theorem bound_le_imp (x : Term (n + 1)) (t : Term n) (φ : Formula (n + 1)) : bound (x.le (t.liftAt 1 n) ⟹ φ) = t := by
  change (t.liftAt 1 n).subst _ = t
  induction t with
  | var k =>
    obtain ⟨⟨⟩⟩ | k := k
    simp [Language.Term.liftAt, show Fin.castAdd 1 k = k.castSucc from rfl]
  | func f ts ih => exact congrArg _ (funext ih)

/-- The quantifier of `∀' φ` is sharply bounded. -/
def Sharp (φ : Formula (n + 1)) : Prop := ∃ t : Term n, bound φ = t.len

/-- All the quantifiers of the formula are bounded. -/
inductive IsBounded : {n : ℕ} → Formula n → Prop
  | falsum {n : ℕ} : IsBounded (.falsum : Formula n)
  | equal {n : ℕ} (s t : Term n) : IsBounded (.equal s t)
  | le {n : ℕ} (ts : Fin 2 → Term n) : IsBounded (.rel .le ts)
  | oracle {n : ℕ} (ts : Fin 1 → Term n) : IsBounded (.rel .oracle ts)
  | imp {n : ℕ} {φ ψ : Formula n} : IsBounded φ → IsBounded ψ → IsBounded (φ ⟹ ψ)
  | all {n : ℕ} (φ ψ : Formula (n + 1)) : ∀' φ = allLE (bound φ) ψ → IsBounded φ → IsBounded (∀' φ)

theorem isBounded_of_inClass {i p} {φ : Formula n} (h : InClass i p φ) : IsBounded φ := by
  induction h with
  | bot => exact .falsum
  | atomic h => obtain _ | ⟨_ | _, _⟩ := h <;> constructor
  | imp _ _ ih ih' => exact ih.imp ih'
  | @sharp _ _ _ _ ψ _ ih | @all _ _ _ ψ _ ih => exact .all _ ψ (by rw [bound_le_imp, allLE]) (.imp (.le _) ih)
  | up _ ih => exact ih

/-- Only the numbers up to the bound matter. -/
theorem realize_all_bound {M : Type} [language.Structure M] {φ ψ : Formula (n + 1)} (e : ∀' φ = allLE (bound φ) ψ)
    {v : Fin n → M} : (∀' φ).Realize Empty.elim v ↔
      ∀ x, Language.Structure.RelMap (L := language) .le ![x, (bound φ).realize (Sum.elim Empty.elim v)] →
        φ.Realize Empty.elim (Fin.snoc v x) := by
  generalize bound φ = t at e
  cases e
  simp [Language.Term.le, Language.leSymb]

theorem sat_all {α : ℕ → Prop} {φ ψ : Formula (n + 1)} (e : ∀' φ = allLE (bound φ) ψ) {v : Fin n → ℕ} :
    Sat α (∀' φ) v ↔ ∀ x ≤ eval v (bound φ), Sat α φ (Fin.snoc v x) := by
  let := withOracle α
  rw [Sat, realize_all_bound e, realize_eq_eval]
  rfl

end DepthHierarchy.Arithmetic.Unprovable
