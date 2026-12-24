import FregeModP.Background.Formulas
import Shared.ProofSystems.FregeDepth
import Shared.ProofSystems.Frege.Shoenfield
/-!
# An ordinary Frege system is a system in our sense

The shared library defines Frege systems without counting gates. If `A → B` is read as `¬A ∨ B`, each of them becomes
one of ours. Its refutations keep their depth and at most double their size, so the lower bounds apply to them. If
it is complete, and its language has 0, 1, ¬, ∨ and ∧, then the upper bounds apply to it as well.
-/
namespace FregeModP
open ProofSystems
variable {p : ℕ} {V W : Type}

/-- The connectives of our formulas, apart from the MOD gates. -/
def connectives : List Frege.Connective := [.const false, .const true, .not, .or, .and]

namespace Formula

/-- An ordinary formula, written without →. -/
def ofFrege (p : ℕ) : Frege.Formula V → Formula p V
  | .var v => var v
  | .const b => const b
  | .not A => not (ofFrege p A)
  | .or A B => or (ofFrege p A) (ofFrege p B)
  | .and A B => and (ofFrege p A) (ofFrege p B)
  | .imp A B => or (not (ofFrege p A)) (ofFrege p B)

@[simp] theorem eval_ofFrege (x : V → Bool) (A : Frege.Formula V) : (ofFrege p A).eval x = A.eval x := by
  induction A <;> simp [ofFrege, eval, Frege.Formula.eval, *]

theorem ofFrege_subst (σ : V → Frege.Formula W) (A : Frege.Formula V) :
    ofFrege p (A.subst σ) = (ofFrege p A).subst fun v => ofFrege p (σ v) := by
  induction A <;> simp [ofFrege, subst, Frege.Formula.subst, *]

theorem size_ofFrege (A : Frege.Formula V) : (ofFrege p A).size ≤ 2 * A.size := by
  induction A <;> simp only [ofFrege, size, Frege.Formula.size] <;> omega

theorem depth_ofFrege (A : Frege.Formula V) : (ofFrege p A).depth = A.depth := by
  have top (A : Frege.Formula V) : (ofFrege p A).isOr = A.isOr ∧ (ofFrege p A).isAnd = A.isAnd := by
    cases A <;> exact ⟨rfl, rfl⟩
  have negation (A : Formula p V) : A.not.isOr = false := rfl
  induction A <;> simp [ofFrege, depth, Frege.Formula.depth, *]

theorem modFree_ofFrege (A : Frege.Formula V) : (ofFrege p A).ModFree := by
  induction A <;> simp [ofFrege, ModFree, *]

/-- Every formula without MOD gates is an ordinary formula. -/
theorem ModFree.exists_ofFrege {A : Formula p V} (h : A.ModFree) :
    ∃ A' : Frege.Formula V, A'.Over connectives ∧ ofFrege p A' = A := by
  induction A with
  | var v => exact ⟨.var v, trivial, rfl⟩
  | const b => exact ⟨.const b, by simp [Frege.Formula.Over, connectives], rfl⟩
  | not A ih =>
    obtain ⟨A, hA, rfl⟩ := ih h
    exact ⟨.not A, ⟨by decide, hA⟩, rfl⟩
  | or A B ihA ihB =>
    obtain ⟨⟨A, hA, rfl⟩, B, hB, rfl⟩ := And.intro (ihA h.1) (ihB h.2)
    exact ⟨.or A B, ⟨by decide, hA, hB⟩, rfl⟩
  | and A B ihA ihB =>
    obtain ⟨⟨A, hA, rfl⟩, B, hB, rfl⟩ := And.intro (ihA h.1) (ihB h.2)
    exact ⟨.and A B, ⟨by decide, hA, hB⟩, rfl⟩
  | mod => exact h.elim

theorem disjuncts_ofFrege {A : Frege.Formula V} (h : ∀ B C, .imp B C ∉ A.disjuncts) :
    (ofFrege p A).disjuncts = A.disjuncts.map (ofFrege p) := by
  induction A with
  | or A B ihA ihB =>
    simp only [Frege.Formula.disjuncts, List.mem_append, not_or, forall_and] at h
    simp [ofFrege, disjuncts, Frege.Formula.disjuncts, ihA h.1, ihB h.2]
  | imp A B => exact absurd (.head _) (h A B)
  | _ => simp [ofFrege, disjuncts, Frege.Formula.disjuncts]

theorem isClause_ofFrege {A : Frege.Formula V} {C : Clause V} (h : A.IsClause C) : (ofFrege p A).IsClause C := by
  have literals (l : Literal V) : ofFrege p (.literal l) = literal l := by obtain ⟨v, _ | _⟩ := l <;> rfl
  refine Or.imp (And.imp_right (congrArg (ofFrege p))) (fun same B => ?_) h
  rw [disjuncts_ofFrege fun B C mem => by obtain ⟨⟨v, _ | _⟩, -, ⟨⟩⟩ := List.mem_map.1 ((same _).1 mem)]
  simp only [List.mem_map, same, exists_exists_and_eq_and, literals]

end Formula

/-- The same rules, together with the MOD_p axioms. -/
def System.ofFrege (p : ℕ) (F : Frege.System) : System p :=
  F.map fun r => ⟨r.premises.map (.ofFrege p), .ofFrege p r.conclusion, fun x => by simpa using r.sound x⟩

open Formula
variable {F : Frege.System} {lines : List (Frege.Formula V)}

theorem derivation_ofFrege {H : Frege.Formula V → Prop} {H' : Formula p V → Prop} (h : Derivation (F.Infers H) lines)
    (hypotheses : ∀ A, H A → H' (ofFrege p A)) :
    Derivation ((System.ofFrege p F).Infers H') (lines.map (ofFrege p)) := by
  refine h.map _ fun premises A infers => ⟨_, ?_, List.Subset.refl _⟩
  cases infers with
  | hypothesis h => exact .hypothesis (hypotheses A h)
  | rule σ hr =>
    have : (System.ofFrege p F).Infers H' _ _ := .rule (fun i => ofFrege p (σ i)) (List.mem_map_of_mem hr)
    simpa [ofFrege_subst, Function.comp_def] using this

/-- **An ordinary refutation is one of ours**, of the same depth and at most twice the size. -/
theorem refutes_ofFrege {Φ : CNF V} {d : ℕ} (h : F.Refutation Φ lines) (shallow : ∀ A ∈ lines, A.depth ≤ d) :
    (System.ofFrege p F).RefutesInSize Φ d (2 * Frege.proofSize lines) := by
  refine ⟨_, ⟨derivation_ofFrege h.1 fun A ⟨C, hC, clause⟩ => ⟨C, hC, isClause_ofFrege clause⟩,
    List.mem_map.2 ⟨_, h.2, rfl⟩, by simpa [depth_ofFrege] using shallow⟩, ?_⟩
  rw [proofSize, Frege.proofSize, List.map_map, ← List.sum_map_mul_left]
  exact List.sum_le_sum fun A _ => size_ofFrege A

/-- **An ordinary system that is complete, for a language with all our connectives, is complete in our sense.** -/
theorem complete_ofFrege {basis : List Frege.Connective} (h : F.Complete basis) (enough : connectives ⊆ basis) :
    (System.ofFrege p F).Complete := by
  intro Γ A modFree entails
  have : Nonempty (Frege.Formula ℕ) := ⟨.const false⟩
  choose! ordinary language same using fun B hB => (modFree B hB).exists_ofFrege
  have value (B) (hB : B ∈ A :: Γ) (x) : (ordinary B).eval x = B.eval x := by rw [← eval_ofFrege (p := p), same B hB]
  obtain ⟨lines, derivation, mem, -⟩ := h.derives (Γ.map ordinary) (ordinary A)
    ((List.forall_mem_map (l := A :: Γ)).2 fun B hB => (language B hB).mono enough)
    fun x holds => (value A (.head _) x).trans <| entails x fun B hB =>
      value B (.tail _ hB) x ▸ holds _ (List.mem_map_of_mem hB)
  exact ⟨_, derivation_ofFrege derivation (List.forall_mem_map.2 fun B hB => (same B (.tail _ hB)).symm ▸ hB),
    List.mem_map.2 ⟨_, mem, same A (.head _)⟩, List.forall_mem_map.2 fun B _ => modFree_ofFrege B⟩

/-- There is a complete system, namely Shoenfield's. -/
theorem exists_complete (p : ℕ) : ∃ F : System p, F.Complete :=
  ⟨.ofFrege p (Frege.shoenfield connectives),
    complete_ofFrege (Frege.shoenfield_complete (by decide) (by decide)) (List.Subset.refl _)⟩

end FregeModP
