import FregeModP.Background.Formulas
/-! # Formulas of bounded size and depth, and long disjunctions and conjunctions -/
namespace FregeModP.UpperBounds
open ProofSystems
variable {p : ℕ} {U V : Type} {gates : Prop} {σ σ' d d' k : ℕ} {A B : Formula p V} {l t : List (Formula p V)}

/-- The formula has size at most `2 ^ σ` and depth at most `d`, and has MOD gates only if `gates` holds. -/
structure Within (gates : Prop) (σ d : ℕ) (A : Formula p V) : Prop where
  size_le : A.size ≤ 2 ^ σ
  depth_le : A.depth ≤ d
  modFree : gates ∨ A.ModFree

/-- The formula which says that `A` has the given truth value. -/
def signed : Literal (Formula p V) → Formula p V
  | (A, true) => A
  | (A, false) => .not A

def bigOr : List (Formula p V) → Formula p V
  | [] => .const false
  | [A] => A
  | A :: B :: l => .or A (bigOr (B :: l))

/-- The formula which says that each formula of the list has the given truth value. -/
def conjunction : List (Literal (Formula p V)) → Formula p V
  | [] => .const true
  | a :: Γ => .and (signed a) (conjunction Γ)

namespace Within

theorem mono (h : Within gates σ d A) (hσ : σ ≤ σ' := by omega) (hd : d ≤ d' := by omega) : Within gates σ' d' A :=
  ⟨h.size_le.trans (Nat.pow_le_pow_right two_pos hσ), h.depth_le.trans hd, h.modFree⟩

/-! ## Building formulas -/

theorem var (v : V) : Within gates σ d (.var v : Formula p V) :=
  ⟨by simpa [Formula.size] using Nat.one_le_two_pow, by simp [Formula.depth], by simp [Formula.ModFree]⟩

theorem const (b : Bool) : Within gates σ d (.const b : Formula p V) :=
  ⟨by simpa [Formula.size] using Nat.one_le_two_pow, by simp [Formula.depth], by simp [Formula.ModFree]⟩

protected theorem not (h : Within gates σ d A) : Within gates (σ + 1) d A.not := by
  have := A.size_pos
  obtain ⟨size, depth, modFree⟩ := h
  constructor <;> grind [Formula.size, Formula.depth, Formula.ModFree]

protected theorem or (hA : Within gates σ d A) (hB : Within gates σ d B) : Within gates (σ + 2) (d + 1) (A.or B) := by
  have := A.size_pos
  obtain ⟨⟨_, _, _⟩, _, _, _⟩ := And.intro hA hB
  constructor <;> grind [Formula.size, Formula.depth, Formula.ModFree]

protected theorem and (hA : Within gates σ d A) (hB : Within gates σ d B) :
    Within gates (σ + 2) (d + 1) (A.and B) := by
  have := A.size_pos
  obtain ⟨⟨_, _, _⟩, _, _, _⟩ := And.intro hA hB
  constructor <;> grind [Formula.size, Formula.depth, Formula.ModFree]

protected theorem signed {a : Literal (Formula p V)} (h : Within gates σ d a.1) :
    Within gates (σ + 1) d (signed a) := by
  obtain ⟨A, _ | _⟩ := a
  exacts [h.not, h.mono]

theorem literal (a : Literal V) : Within gates 1 0 (.literal a : Formula p V) := by
  obtain ⟨v, _ | _⟩ := a
  exacts [(var (σ := 0) v).not, var v]

theorem subst {τ : U → Formula p V} (h : ∀ u, Within gates σ d (τ u)) {θ : Formula p U} (hθ : θ.ModFree) :
    Within gates (σ + 2 * θ.size) (d + θ.size) (θ.subst τ) := by
  induction θ with simp only [Formula.subst, Formula.size, Formula.ModFree] at hθ ⊢
  | var u => exact (h u).mono
  | const b => exact const b
  | not θ ih => exact (ih hθ).not.mono
  | or θ η ihθ ihη =>
    exact (Within.or (σ := σ + 2 * (θ.size + η.size)) (d := d + (θ.size + η.size)) (ihθ hθ.1).mono (ihη hθ.2).mono).mono
  | and θ η ihθ ihη =>
    exact (Within.and (σ := σ + 2 * (θ.size + η.size)) (d := d + (θ.size + η.size))
      (ihθ hθ.1).mono (ihη hθ.2).mono).mono

private theorem total_le {n : ℕ} (h : n ≤ 2 ^ k) : n * (2 ^ σ + 1) + 1 ≤ 2 ^ (σ + k + 2) :=
  calc n * (2 ^ σ + 1) + 1 ≤ 2 ^ k * (2 ^ σ + 2 ^ σ) + 2 ^ (σ + k + 1) := by gcongr <;> exact Nat.one_le_two_pow
    _ = 2 ^ (σ + k + 2) := by ring

protected theorem bigOr (h : ∀ A ∈ l, Within gates σ d A) (short : l.length ≤ 2 ^ k) :
    Within gates (σ + k + 2) (d + 1) (bigOr l) := by
  suffices (bigOr l).size ≤ l.length * (2 ^ σ + 1) + 1 ∧
      (bigOr l).depth ≤ d + (bigOr l).isOr.toNat ∧ (gates ∨ (bigOr l).ModFree) from
    ⟨this.1.trans (total_le short), this.2.1.trans (Nat.add_le_add_left (Bool.toNat_le _) d), this.2.2⟩
  clear short
  induction l using bigOr.induct with
  | case1 => simp [bigOr, Formula.size, Formula.depth, Formula.ModFree]
  | case2 A =>
    obtain ⟨size, depth, modFree⟩ := h A (by simp)
    grind [bigOr]
  | case3 A B l ih =>
    obtain ⟨⟨size, depth, modFree⟩, rest⟩ := List.forall_mem_cons.1 h
    have := ih rest
    rw [bigOr, List.length_cons, Nat.succ_mul, Formula.size, Formula.depth, Formula.ModFree, Formula.isOr]
    grind

protected theorem conjunction {Γ : List (Literal (Formula p V))} (h : ∀ a ∈ Γ, Within gates σ d a.1)
    (short : Γ.length ≤ k) : Within gates (σ + 1 + k + 2) (d + 1) (conjunction Γ) := by
  suffices (conjunction Γ).size ≤ Γ.length * (2 ^ (σ + 1) + 1) + 1 ∧
      (conjunction Γ).depth ≤ d + (conjunction Γ).isAnd.toNat ∧ (gates ∨ (conjunction Γ).ModFree) from
    ⟨this.1.trans (total_le (short.trans Nat.lt_two_pow_self.le)),
      this.2.1.trans (Nat.add_le_add_left (Bool.toNat_le _) d), this.2.2⟩
  clear short
  induction Γ with
  | nil => simp [conjunction, Formula.size, Formula.depth, Formula.ModFree]
  | cons a Γ ih =>
    obtain ⟨first, rest⟩ := List.forall_mem_cons.1 h
    obtain ⟨size, depth, modFree⟩ := first.signed
    have := ih rest
    rw [conjunction, List.length_cons, Nat.succ_mul, Formula.size, Formula.depth, Formula.ModFree, Formula.isAnd]
    grind

/-! ## The bounds pass to subformulas -/

theorem of_not (h : Within gates σ d A.not) : Within gates σ d A := by
  obtain ⟨size, depth, modFree⟩ := h
  constructor <;> grind [Formula.size, Formula.depth, Formula.ModFree]

theorem of_or (h : Within gates σ d (A.or B)) : Within gates σ d A ∧ Within gates σ d B := by
  obtain ⟨size, depth, modFree⟩ := h
  constructor <;> constructor <;> grind [Formula.size, Formula.depth, Formula.ModFree]

theorem of_and (h : Within gates σ d (A.and B)) : Within gates σ d A ∧ Within gates σ d B := by
  obtain ⟨size, depth, modFree⟩ := h
  constructor <;> constructor <;> grind [Formula.size, Formula.depth, Formula.ModFree]

theorem of_suffix (h : Within gates σ d (bigOr l)) (suffix : t <:+ l) : Within gates σ d (bigOr t) := by
  induction l with
  | nil => rwa [List.suffix_nil.1 suffix]
  | cons A l ih =>
    rcases List.suffix_cons_iff.1 suffix with rfl | suffix
    · exact h
    · refine ih ?_ suffix
      cases l
      exacts [const false, h.of_or.2]

end Within

theorem proofSize_le (h : ∀ A ∈ l, Within gates σ d A) : proofSize l ≤ l.length * 2 ^ σ := by
  simpa [proofSize] using List.sum_le_sum fun A hA => (h A hA).size_le

/-- A clause, written as a formula. -/
def clauseFormula (p : ℕ) (C : Clause V) : Formula p V := bigOr (C.map .literal)

theorem Within.clauseFormula {C : Clause V} (short : C.length ≤ 2 ^ k) : Within gates (k + 3) 1 (clauseFormula p C) :=
  (Within.bigOr (k := k) (List.forall_mem_map.2 fun a _ => .literal a) (by simpa using short)).mono

theorem isClause_clauseFormula (C : Clause V) : (clauseFormula p C).IsClause C := by
  have single (a : Literal V) : (.literal a : Formula p V).disjuncts = [.literal a] := by
    obtain ⟨v, _ | _⟩ := a <;> simp [Formula.literal, Formula.disjuncts]
  obtain _ | ⟨a, C⟩ := C
  · exact .inl ⟨rfl, rfl⟩
  suffices (clauseFormula p (a :: C)).disjuncts = (a :: C).map .literal from .inr fun B => by rw [this]
  induction C generalizing a with
  | nil => exact single a
  | cons b C ih => simpa [clauseFormula, bigOr, Formula.disjuncts, single] using ih b

end FregeModP.UpperBounds
