import LargeCoefficients.ShortRefutation
import LargeCoefficients.Background.Derivations
import Shared.ProofSystems.Resolution.Width
/-!
# For these formulas the exponent cannot be improved (Section 2.6)

Each step of the short refutation involves only `O(K)` variables. Resolution can perform it by trying all their values, so
the formula has a resolution refutation of width `O(K)`. There are few clauses of that width, and cutting planes imitates
resolution with coefficients of absolute value at most 2.
-/
noncomputable section
namespace LargeCoefficients
open ProofSystems CuttingPlanes Finset

section
variable {V : Type} {Φ Ψ : CNF V} {t : ℕ} {S T : Finset V} {x : V → Bool}

/-! ## Trying all values -/

/-- Resolution of width `t` excludes the values that `x` has on `S`. This is said in terms of the pebble game of Atserias
and Dalmau: a player who pretends that `Φ` is satisfiable, to an examiner who remembers `t` answers, loses if he gives
these values. -/
def Excluded (Φ : CNF V) (t : ℕ) (S : Finset V) (x : V → Bool) : Prop :=
  ∀ H, Φ.Strategy t H → ¬H (S.toList.map fun v => (v, x v))

/-- All variables of `Ψ` lie in `S`. -/
def Within (Ψ : CNF V) (S : Finset V) : Prop := ∀ C ∈ Ψ, ∀ l ∈ C, l.1 ∈ S

theorem Excluded.mono (h : Excluded Φ t S x) (sub : S ⊆ T) : Excluded Φ t T x :=
  fun H wins mem => h H wins (wins.forget _ _ mem (List.map_subset _ fun _ hv => mem_toList.2 (sub (mem_toList.1 hv))))

variable [DecidableEq V]

/-- To exclude values on `S`, try all values of the other variables in `T`, and exclude each result. -/
theorem Excluded.of_extensions (sub : S ⊆ T) (small : #T ≤ t) (h : ∀ x', Set.EqOn x' x S → Excluded Φ t T x') :
    Excluded Φ t S x := by
  induction d : #T - #S generalizing S x with
  | zero => exact eq_of_subset_of_card_le sub (by omega) ▸ h x fun _ _ => rfl
  | succ d ih =>
    obtain ⟨v, hv, new⟩ := exists_mem_notMem_of_card_lt_card (s := S) (t := T) (by omega)
    intro H wins mem
    obtain ⟨b, mem⟩ := wins.extend _ mem (by simp; omega) v
    refine ih (S := insert v S) (x := Function.update x v b) (insert_subset hv sub)
      (fun x' agree => h x' (by grind [Set.EqOn])) (by rw [card_insert_of_notMem new]; omega) H wins
      (wins.forget _ _ mem fun l hl => ?_)
    simp only [List.mem_map, mem_toList, List.mem_cons] at hl ⊢
    grind

/-- If a line is derived from clauses on `S`, then values that falsify it falsify one of the clauses or one of the
premises. -/
theorem Derives.excluded {known f n B} (h : Derives Ψ known f n B) (sub : Ψ ⊆ Φ) (within : Within Ψ S) (fails : f x < 0)
    (premises : ∀ g ∈ known, g x < 0 → Excluded Φ t S x) : Excluded Φ t S x := by
  refine fun H wins mem =>
    fails.not_ge (h.sound (fun C hC => ?_) fun g hg => not_lt.1 fun neg => premises g hg neg H wins mem)
  by_contra false
  refine wins.safe _ mem C (sub hC) fun l hl => List.mem_map.2 ⟨l.1, mem_toList.2 (within C hC l hl), ?_⟩
  exact congrArg _ (Bool.eq_not_of_ne fun h => false ⟨l, hl, h⟩)

/-! ## From narrow resolution to cutting planes -/

variable [Fintype V]

/-- The coefficients are at most 2, and the right side is linear in the number of variables. -/
def SmallLine (I : Inequality V) : Prop := (∀ v, |I.coeff v| ≤ 2) ∧ |I.bound| ≤ 2 * Fintype.card V + 1

/-- Cutting planes imitates each step of resolution with small lines. -/
theorem imitation_small (Φ : CNF V) :
    Resolution.Imitation Φ (Restricted (Infers Φ) SmallLine) (fun _ => 1) ofClause 2 2 := by
  have unit (C : Clause V) (v) : |(ofClause C).coeff v| ≤ 1 := by simp only [ofClause, abs_le]; omega
  have right (C : Clause V) : 1 - Fintype.card V ≤ (ofClause C).bound ∧ (ofClause C).bound ≤ 1 := by
    simp only [ofClause, sum_boole]
    have := card_le_univ {v | (v, false) ∈ C}
    omega
  have small (C : Clause V) : SmallLine (ofClause C) :=
    ⟨fun v => (unit C v).trans one_le_two, by have := right C; rw [abs_le]; omega⟩
  refine ⟨(imitation Φ).congr, fun C h => (DerivableAtCost.infer₀ ⟨.given (.clause h), small C⟩).mono one_le_two, ?_, ?_⟩
  · rintro C ⟨v, _ | _⟩ new
    · exact .infer₂ (a := 0) ⟨ofClause_cons_false new ▸ Infers.add (ofClause C) ⟨_, _⟩, small _⟩ (.of_mem (.head _))
        (.infer₀ ⟨.given (.le_one v), fun u => by simp only [abs_le]; omega, by simp only [abs_le]; omega⟩)
    · exact .infer₂ (a := 0) ⟨ofClause_cons_true new ▸ Infers.add (ofClause C) ⟨_, _⟩, small _⟩ (.of_mem (.head _))
        (.infer₀ ⟨.given (.nonneg v), fun u => by simp only [abs_le]; omega, by simp only [abs_le]; omega⟩)
  · intro C v ht hf
    have add : Infers Φ [ofClause ((v, true) :: C), ofClause ((v, false) :: C)]
        ⟨fun u => 2 * (ofClause C).coeff u, 2 * (ofClause C).bound - 1⟩ := by
      refine cast (congrArg _ ?_) (Infers.add (Φ := Φ) (ofClause ((v, true) :: C)) (ofClause ((v, false) :: C)))
      rw [ofClause_cons_true ht, ofClause_cons_false hf]
      congr 1
      · funext u; dsimp only; split <;> ring
      · ring
    have divide := Infers.divide (Φ := Φ) (ofClause C).coeff (2 * (ofClause C).bound - 1) two_pos
    rw [show (2 * (ofClause C).bound - 1 + 2 - 1) / 2 = (ofClause C).bound by omega] at divide
    have := right C
    exact .infer₁ (a := 1) ⟨divide, small C⟩
      (.infer ⟨add, fun u => by simpa [abs_mul] using unit C u, by simp only [abs_le]; omega⟩ (by simp))

/-- A resolution refutation of width `t` has few distinct clauses, so its imitation has few lines. -/
theorem exists_refutation_of_excluded (h : Excluded Φ t ∅ x) : ∃ lines, Refutation Φ lines ∧
    (∀ I ∈ lines, SmallLine I) ∧ lines.length ≤ (8 * Fintype.card V + 2) ^ (t + 1) := by
  obtain ⟨clauses, refutation, narrow⟩ : ∃ clauses, Resolution.Refutation Φ clauses ∧ clauses.WidthAtMost t := by
    by_contra wide
    obtain ⟨H, wins⟩ := Resolution.consistent_of_not_narrow wide
    exact h H wins (by simpa using wins.empty)
  obtain ⟨once, valid, nodup, same⟩ := exists_nodup refutation.1
  have few : once.length ≤ (8 * Fintype.card V + 2) ^ t := calc
    _ = #once.toFinset := (List.toFinset_card_of_nodup nodup).symm
    _ ≤ #(univ : Finset (Fin t → Option (Literal V))) :=
      card_le_card_of_injOn (fun C i => C[i.val]?) (fun _ _ => mem_univ _) fun C hC D hD eq => List.ext_getElem? fun i => by
        have := narrow C ((same C).1 (List.mem_toFinset.1 hC))
        have := narrow D ((same D).1 (List.mem_toFinset.1 hD))
        by_cases hi : i < t
        · exact congrFun eq ⟨i, hi⟩
        · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
    _ ≤ _ := by simpa using Nat.pow_le_pow_left (by omega) t
  obtain ⟨lines, valid, last, length⟩ :=
    (imitation_small Φ).refutation (literals := univ.toList) (by simp) ⟨valid, (same _).2 refutation.2⟩
  obtain ⟨valid, small⟩ := of_restricted valid
  refine ⟨lines, ⟨valid, by simpa [ofClause, contradiction] using last⟩, small, ?_⟩
  rw [sum_map_one] at length
  rw [pow_succ']
  exact length.trans (Nat.mul_le_mul (by simp; omega) few)

end

/-! ## The formula has a narrow refutation -/

@[simp] theorem within_conj {V α : Type} [Fintype α] [Complexity.Coded α] {Φ : α → CNF V} {S} :
    Within (conj Φ) S ↔ ∀ a, Within (Φ a) S := by
  simp only [Within, mem_conj]; grind

@[simp] theorem within_append {V : Type} {Φ Ψ : CNF V} {S} : Within (Φ ++ Ψ) S ↔ Within Φ S ∧ Within Ψ S :=
  List.forall_mem_append

@[simp] theorem within_cons {V : Type} {C} {Φ : CNF V} {S} : Within (C :: Φ) S ↔ (∀ l ∈ C, l.1 ∈ S) ∧ Within Φ S :=
  List.forall_mem_cons

@[simp] theorem within_nil {V : Type} {S : Finset V} : Within [] S := by simp [Within]

namespace NumberCircuit
variable {ι Γ : Type} [Fintype ι] [Fintype Γ] [DecidableEq ι] [DecidableEq Γ] (C : NumberCircuit ι Γ) {K T : ℕ}

/-- The variables that belong to the given inputs and gates. -/
def varsOf (K : ℕ) (nodes : Finset (Option (ι ⊕ Γ))) : Finset (Var ι Γ K) := univ ×ˢ nodes ×ˢ univ

/-- The arguments of a gate. An input has none. -/
def args : ι ⊕ Γ → Finset (ι ⊕ Γ)
  | .inl _ => ∅
  | .inr g => {C.arg g false, C.arg g true}

/-- A refutation with coefficients at most 2, whose length is exponential only in the length `K` of a word. -/
theorem exhaustive_refutation [Complexity.Coded ι] [Complexity.Coded Γ] (b : ℕ) (pos : 0 < T) (fits : T < 2 ^ K) :
    ∃ lines, Refutation (C.formula K b T) lines ∧ (∀ I ∈ lines, SmallLine I) ∧
      lines.length ≤ (8 * Fintype.card (Var ι Γ K) + 2) ^ (36 * (K + 1) + 1) := by
  obtain ⟨nodes, output⟩ := List.append_subset.1 (List.Subset.refl (C.formula K b T))
  have few {N : Finset (Option (ι ⊕ Γ))} (h : #N ≤ 3) : #(varsOf K N) ≤ 36 * (K + 1) := by
    simp only [varsOf, card_product, card_univ, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin,
      show Fintype.card Register = 6 from rfl]
    grw [h]; omega
  have mono {N N' : Finset (Option (ι ⊕ Γ))} (h : N ⊆ N') : varsOf K N ⊆ varsOf K N' := fun v => by simpa [varsOf] using @h _
  -- Gate by gate, all values with `Q_g < P_g` are excluded.
  have claims (g x) (fails : claim K g x < 0) : Excluded (C.formula K b T) (36 * (K + 1)) (varsOf K {some g}) x := by
    induction r : C.rank g using Nat.strong_induction_on generalizing g x with | _ r' ih
    refine .of_extensions (T := varsOf K ((insert g (C.args g)).image some)) (mono (by simp)) (few ?_) fun x' agree => ?_
    · grw [card_image_le, card_insert_le]
      cases g <;> simp [args, Nat.lt_succ_iff, card_le_two]
    refine (derives_node (known := claim K '' C.args g) (List.Subset.refl (C.nodeClauses K b g))
      fun g' side h => Set.mem_image_of_mem _ (by cases side <;> simp [h, args])).excluded (conj_subset.1 nodes g) ?_ ?_ ?_
    · obtain i | g := g
      · exact within_conj.2 fun _ => by split <;> simp [varsOf, Var.value]
      · cases op : C.op g <;> simp [nodeClauses, gateClauses, op, adder, fullAdder, zeroIf, args, varsOf, Var.value,
          Var.difference, Var.carry, Var.selector]
    · have same (half i) := agree (x := Var.value K half (some g) i) (by simp [varsOf, Var.value])
      simpa only [claim, word, lit, same] using fails
    · rintro _ ⟨g', mem, rfl⟩ fails'
      refine (ih _ (r ▸ ?_) g' x' fails' rfl).mono (mono (by simp [mem_coe.1 mem]))
      have := C.acyclic
      cases g <;> grind [args]
  refine exists_refutation_of_excluded (x := fun _ => false) <|
    .of_extensions (T := varsOf K {none, some C.out}) (empty_subset _) (few (card_le_two.trans (by omega))) fun x _ => ?_
  refine (derives_contradiction (known := {claim K C.out}) pos fits (List.Subset.refl _) rfl).excluded
    output ?_ (by omega) ?_
  · simp [outputClauses, constant, adder, fullAdder, varsOf, Var.value, Var.difference, Var.carry]
  · rintro _ rfl fails
    exact (claims _ _ fails).mono (mono (by simp))

end NumberCircuit
end LargeCoefficients
