import RandomFrege.Reduction.Circuit
import RandomFrege.Reduction.Trees
/-!
# A short refutation catches every liar (Sections 2 and 8.4)

The search descends to the first line that the labeling calls false. If that line followed from true lines by a sound
rule, one of the few connectives of the rule would be wrongly evaluated, and the search would meet an incorrect gate. So
the line is a violated clause.
-/
namespace RandomFrege
open Finset ProofSystems ProofSystems.Frege OrCircuit

/-- The bits of the variables make no literal of the clause true. -/
def Violates {Φ : CNF ℕ} {G : Type} (ℓ : Labeling Φ.vars G) (C : Clause ℕ) : Prop := ∀ v : Φ.vars, (v.1, ℓ.var v) ∉ C

namespace OrderedRefutation
variable {F : System} {d K h : ℕ} {Φ : CNF ℕ} (P : OrderedRefutation F d Φ) {A B X : Formula ℕ} {a b sign : Bool}

/-! ## Step 2: descending and ascending in the tree of a formula -/

/-- A true formula has a true disjunct. -/
theorem find_disjunct (pos : 0 < K) (hA : A ∈ P.formulas) (sign : Bool) : (P.circuit.split K h).Finds (h + 1) fun ℓ p =>
    P.claimed ℓ.roots A = sign → p ∈ disj A sign ∧ P.claimed ℓ.roots p.1 = p.2 := by
  simp only [← P.value_wire]
  obtain ⟨p, only, same⟩ | ⟨g, root, inputs⟩ := P.wire_cases hA sign
  · exact .output p fun ℓ holds => ⟨by simp [only], same ▸ holds⟩
  refine ((descend pos g).andThen (t := 0) fun i => .output ((disj A sign).toFinset.toList[i]?.getD (A, sign))
    fun ℓ found holds => ?_).mono (by omega)
  obtain ⟨e, input, isTrue⟩ := (found (by simpa [root, Labeling.value] using holds)).1
  rw [inputs, disjWires, List.getElem?_map, Option.map_eq_some_iff] at input
  obtain ⟨p, input, rfl⟩ := input
  rw [input]
  exact ⟨by simpa using List.mem_of_getElem? input, isTrue⟩

/-- If a clause is called false, then it is violated. -/
theorem check_clause (pos : 0 < K) (hA : A ∈ P.formulas) {C : Clause ℕ} (clause : A.IsClause C) (narrow : C.length ≤ K) :
    (P.circuit.split K h).Checks (h + 1) fun ℓ => P.claimed ℓ.roots A = false → Violates ℓ C := by
  obtain ⟨rfl, -⟩ | literals := clause
  · exact .output () (by simp [Violates])
  have all : (P.circuit.split K h).Checks (h + 1) fun ℓ =>
      ∀ p ∈ disj A true, ℓ.roots.value (P.wire p.1 p.2) = true → P.claimed ℓ.roots A = true := by
    obtain ⟨p, only, same⟩ | ⟨g, root, inputs⟩ := P.wire_cases hA true
    · exact .output () (by simp [only, same, claimed])
    refine (ascend_all (g := g) pos ?_).imp fun ℓ _ ascends p hp holds => ?_
    · rw [inputs, disjWires, List.length_map, length_toList]
      exact (card_le_card fun p hp => List.mem_toFinset.2 ((mem_disj_clause literals).1 (List.mem_toFinset.1 hp))).trans
        ((List.toFinset_card_le _).trans (by simpa))
    · simpa [claimed, root, Labeling.value] using ascends _ (inputs ▸ List.mem_map.2 ⟨p, by simpa, rfl⟩) holds
  refine all.imp fun ℓ _ ascends fails v mem => ?_
  simpa [fails, wire, Labeling.value, show ℓ.roots.var = ℓ.var from rfl] using
    ascends _ ((mem_disj_clause literals).2 (List.mem_map_of_mem mem))

variable (pos : 0 < K) (fits : ∀ g, (P.circuit.inputs g).length ≤ K ^ (h + 1))
include pos fits

/-- A formula with a true disjunct is true. -/
theorem check_disjunct (hA : A ∈ P.formulas) (sign : Bool) (p : Formula ℕ × Bool) :
    (P.circuit.split K h).Checks (h + 1) fun ℓ =>
    p ∈ disj A sign → P.claimed ℓ.roots p.1 = p.2 → P.claimed ℓ.roots A = sign := by
  simp only [← P.value_wire]
  obtain ⟨p', only, same⟩ | ⟨g, root, inputs⟩ := P.wire_cases hA sign
  · exact .output () (by simp +contextual [only, same])
  by_cases hp : p ∈ disj A sign
  · obtain ⟨j, input⟩ := List.getElem?_of_mem
      (show P.wire p.1 p.2 ∈ P.circuit.inputs g from inputs ▸ List.mem_map.2 ⟨p, by simpa, rfl⟩)
    exact (ascend pos (fits g) input).imp fun ℓ _ ascends _ holds => by simpa [root, Labeling.value] using (ascends holds).1
  · exact .output () fun _ h => absurd h hp

/-! ## Step 4: the connectives of a rule -/

/-- A disjunction `X` of `A` and `B` is evaluated correctly: descend in each of the three trees, and ascend in the
others. -/
theorem check_connective (hX : X ∈ P.formulas) (hA : A ∈ P.formulas) (hB : B ∈ P.formulas)
    (split : disj X sign = disj A a ++ disj B b) :
    (P.circuit.split K h).Checks (7 * (h + 1)) fun ℓ =>
      P.claimed ℓ.roots X = sign ↔ P.claimed ℓ.roots A = a ∨ P.claimed ℓ.roots B = b := by
  have up {A a} (hA : A ∈ P.formulas) (sub : disj A a ⊆ disj X sign) :
      (P.circuit.split K h).Checks ((h + 1) + (h + 1)) fun ℓ => P.claimed ℓ.roots A = a → P.claimed ℓ.roots X = sign :=
    (P.find_disjunct pos hA a).andThen fun p => (P.check_disjunct pos fits hX sign p).imp
      fun ℓ _ ascends found holds => ascends (sub (found holds).1) (found holds).2
  have down : (P.circuit.split K h).Checks ((h + 1) + (h + 1) + (h + 1)) fun ℓ =>
      P.claimed ℓ.roots X = sign → P.claimed ℓ.roots A = a ∨ P.claimed ℓ.roots B = b :=
    (P.find_disjunct pos hX sign).andThen fun p =>
      ((P.check_disjunct pos fits hA a p).and (P.check_disjunct pos fits hB b p)).imp
      fun ℓ _ ascends found holds =>
        (List.mem_append.1 (split ▸ (found holds).1)).imp (ascends.1 · (found holds).2) (ascends.2 · (found holds).2)
  exact ((down.and ((up (a := a) hA (by simp [split])).and (up (a := b) hB (by simp [split])))).mono (by omega)).imp
    fun ℓ _ h => ⟨h.1, Or.rec h.2.1 h.2.2⟩

/-- An instance of a scheme `R` has the value that `R` gives to the values of the substituted formulas. -/
theorem check_instance (σ : ℕ → Formula ℕ) (R : Formula ℕ) (mem : R.subst σ ∈ P.formulas) :
    (P.circuit.split K h).Checks (R.size * (7 * (h + 1))) fun ℓ =>
      P.claimed ℓ.roots (R.subst σ) = R.eval fun v => P.claimed ℓ.roots (σ v) := by
  induction R with
  | var v => exact .output () fun _ => rfl
  | const b => exact .output () fun _ => beq_true b
  | not R ih =>
    refine ((ih (P.subformula_mem mem (List.mem_cons_of_mem _ (Formula.mem_subformulas_self _)))).mono
      (Nat.mul_le_mul_right _ (Nat.le_succ _))).imp fun ℓ _ eq =>
        Bool.eq_iff_iff.2 ((P.value_wire _ (R.subst σ) false).trans ?_)
    simp [eq, Formula.eval]
  | and R S ihR ihS | or R S ihR ihS | imp R S ihR ihS =>
    have hR : R.subst σ ∈ P.formulas := P.subformula_mem mem
      (by simp [Formula.subst, Formula.subformulas, Formula.mem_subformulas_self])
    have hS : S.subst σ ∈ P.formulas := P.subformula_mem mem
      (by simp [Formula.subst, Formula.subformulas, Formula.mem_subformulas_self])
    first
      | have top := P.check_connective pos fits (sign := true) mem hR hS (by rw [Formula.subst, disj])
      | have top := P.check_connective pos fits (sign := false) mem hR hS (by rw [Formula.subst, disj])
    refine ((top.and ((ihR hR).and (ihS hS))).mono (by rw [Formula.size]; linarith)).imp fun ℓ _ ⟨top, left, right⟩ => ?_
    simp only [Formula.eval, ← left, ← right]
    grind

/-- A sound rule does not lead from true lines to a false one. Here `M` bounds the size of the rule. -/
theorem check_rule (r : Rule) (σ : ℕ → Formula ℕ) {M : ℕ} (small : proofSize (r.conclusion :: r.premises) ≤ M)
    (mem : ∀ R ∈ r.conclusion :: r.premises, R.subst σ ∈ P.formulas) :
      (P.circuit.split K h).Checks (M * (M * (7 * (h + 1)))) fun ℓ =>
      (∀ B ∈ r.premises.map (.subst σ), P.claimed ℓ.roots B = true) → P.claimed ℓ.roots (r.conclusion.subst σ) = true := by
  refine ((checks_all fun R hR => (P.check_instance pos fits σ R (mem R hR)).mono
    (Nat.mul_le_mul_right _ ((size_le_proofSize hR).trans small))).mono
    (Nat.mul_le_mul_right _ ((length_le_proofSize _).trans small))).imp fun ℓ _ evaluated premises => ?_
  rw [evaluated _ List.mem_cons_self]
  exact r.sound _ fun R hR => (evaluated R (List.mem_cons_of_mem _ hR)).symm.trans (premises _ (List.mem_map_of_mem hR))

/-! ## Step 3: a false line with true premises -/

/-- Ascend in the top tree from a line. -/
theorem check_line {j : ℕ} (line : P.lines[j]? = some A) : (P.circuit.split K h).Checks (h + 1) fun ℓ =>
    P.claimed ℓ.roots A = false → ℓ.roots.gate none = true ∧ ¬ P.circuit.PassedOver none ℓ j := by
  simp only [← P.value_wire]
  exact ascend pos (fits none) (by simp [circuit, line])

/-- The line `0` is false, so the top gate is true, and we can descend from it to a false line. -/
theorem find_false_line : (P.circuit.split K h).Finds ((h + 1) + (h + 1)) fun ℓ i =>
    (∃ A, P.lines[i]? = some A ∧ P.claimed ℓ.roots A = false) ∧ ∀ j < i, P.circuit.PassedOver none ℓ j := by
  obtain ⟨j, last⟩ := List.getElem?_of_mem P.ends
  refine ((descend pos none).and (P.check_line pos fits last)).imp fun ℓ i ⟨found, top⟩ => (found (top rfl).1).imp_left ?_
  simp [circuit, P.value_wire]

/-- **The search.** With `O(h)` queries, it meets an incorrect gate or outputs a violated clause. -/
theorem finds_violation {M : ℕ} (rules : ∀ r ∈ F, proofSize (r.conclusion :: r.premises) ≤ M)
    (narrow : ∀ C ∈ Φ, C.length ≤ K) :
    (P.circuit.split K h).Finds ((7 * M ^ 2 + M + 3) * (h + 1)) fun ℓ (output : Option Φ.toFinset) =>
      ∃ C, output = some C ∧ Violates ℓ C := by
  refine ((P.find_false_line pos fits).andThen (t := (7 * M ^ 2 + M + 1) * (h + 1)) fun i => ?_).mono (by linarith)
  obtain _ | ⟨A, line⟩ := P.lines[i]?.eq_none_or_eq_some
  · exact .output none (by simp [*])
  simp only [line, Option.some.injEq, exists_eq_left']
  obtain ⟨premises, infers, earlier⟩ := P.justified i A line
  have hA := P.line_mem (List.mem_of_getElem? line)
  cases infers with
  | hypothesis isClause =>
    obtain ⟨C, hC, clause⟩ := isClause
    exact ((P.check_clause pos hA clause (narrow C hC)).andThen (t := 0) fun _ =>
      .output (some ⟨C, List.mem_toFinset.2 hC⟩) fun ℓ violated found => ⟨_, rfl, violated found.1⟩).mono
        (by rw [add_mul]; omega)
  | @rule r σ hr =>
    -- The descent has passed over the premises, so they are true, and yet the conclusion is false.
    have premises := checks_all (Γ := P.circuit.split K h) (l := r.premises.map (.subst σ)) (t := h + 1)
      (P := fun ℓ B => (∀ j < i, P.circuit.PassedOver none ℓ j) → P.claimed ℓ.roots B = true) fun B hB =>
        let ⟨j, lt, line⟩ := earlier B hB
        (P.check_line pos fits line).imp fun ℓ _ ascends passed => Bool.eq_true_of_ne_false fun fails =>
          (ascends fails).2 (passed j lt)
    have sound := P.check_rule pos fits r σ (rules r hr) (List.forall_mem_cons.2 ⟨hA, fun R hR =>
      let ⟨_, _, line⟩ := earlier _ (List.mem_map_of_mem hR)
      P.line_mem (List.mem_of_getElem? line)⟩)
    have few := Nat.mul_le_mul_right (h + 1) ((Nat.le_succ _).trans
      ((length_le_proofSize (_ :: r.premises)).trans (rules r hr)))
    exact ((premises.and sound).andThen (t := 0) fun _ => .output none fun ℓ checked found =>
      absurd (checked.2 fun B hB => checked.1 B hB found.2) (by simp [found.1])).mono (by rw [List.length_map]; linarith)

end OrderedRefutation

/-! ## The parameters -/

theorem le_fanInFor {k : ℕ} (large : 20 ≤ k) : k ≤ fanInFor k := by
  have (j : ℕ) (h : 5 ≤ j) : 4 * j + 3 ≤ 2 ^ j := by induction j, h using Nat.le_induction <;> omega
  exact le_trans (by omega) ((this (k / 4) (by omega)).trans (two_pow_le_fanInFor k))

/-- Trees of fan-in `K` and constant height suffice for a circuit of polynomial size. -/
theorem OrCircuit.Bounded.trees {V G : Type} [Fintype G] {Γ : OrCircuit V G} {a k L : ℕ} (large : 20 ≤ k)
    (wide : Γ.Bounded (2 ^ (a * k) + 1) (2 ^ (a * k) * 2) L) :
    (Γ.split (fanInFor k) (8 * (a + 1))).Bounded (2 ^ ((17 * (a + 1) + 1) * k)) (fanInFor k) (L * (8 * (a + 1) + 1)) ∧
      ∀ g, (Γ.inputs g).length ≤ fanInFor k ^ (8 * (a + 1) + 1) := by
  set h := 8 * (a + 1)
  set K := fanInFor k
  have trees := wide.split (K := K) (h := h)
  have double (a : ℕ) : 2 ^ (a * k) * 2 ≤ 2 ^ ((a + 1) * k) :=
    Nat.pow_le_pow_right two_pos (i := _ + 1) (by rw [add_mul]; omega)
  have leaves : 2 ^ ((a + 1) * k) ≤ K ^ (h + 1) := by
    refine le_trans ?_ (Nat.pow_le_pow_left (two_pow_le_fanInFor k) _)
    rw [← pow_mul]
    refine Nat.pow_le_pow_right two_pos ?_
    unfold h
    linarith [Nat.mul_le_mul_left (a + 1) (by omega : k ≤ 8 * (k / 4)), Nat.zero_le (k / 4)]
  have gates : (2 ^ (a * k) + 1) * ((h + 1) * (K ^ h + 1)) ≤ 2 ^ ((a + 1 + (h + (h + 1))) * k) := by
    have next (a : ℕ) : 2 ^ (a * k) + 1 ≤ 2 ^ ((a + 1) * k) := by linarith [double a, Nat.two_pow_pos (a * k)]
    have row : K ^ h ≤ 2 ^ (h * k) :=
      pow_mul' 2 h k ▸ Nat.pow_le_pow_left ((fanInFor_lt_two_pow k).le.trans (Nat.pow_le_pow_right two_pos (by omega))) h
    have height : h + 1 ≤ 2 ^ (h * k) := (Nat.le_mul_of_pos_right h (by omega)).trans_lt Nat.lt_two_pow_self
    rw [add_mul (a + 1), add_mul h (h + 1), pow_add, pow_add]
    exact Nat.mul_le_mul (next a) (Nat.mul_le_mul height ((Nat.succ_le_succ row).trans (next h)))
  exact ⟨⟨trees.size.trans (gates.trans_eq (by congr 2; omega)), trees.fanIn, trees.levels⟩,
    fun g => ((wide.fanIn g).trans (double a)).trans leaves⟩

/-- **The reduction.** A refutation of constant depth and polynomial size gives a circuit of constant depth, polynomial
size and fan-in `K`, and a search with a constant number of queries that meets an incorrect gate or outputs a violated
clause. -/
theorem short_refutation_catches (F : System) (a d : ℕ) : ∃ γ L t, ∀ k ≥ 20, ∀ Φ lines,
    Width Φ k → RefutesInDepth F d Φ lines → distinctSubformulas lines ≤ 2 ^ (a * k) →
      ∃ (G : Type) (_ : Fintype G) (Γ : OrCircuit Φ.vars G), Γ.Bounded (2 ^ (γ * k)) (fanInFor k) L ∧
        Γ.Finds t fun ℓ (output : Option Φ.toFinset) => ∃ C, output = some C ∧ Violates ℓ C := by
  -- The trees have height `h + 1`, and no rule is larger than `M`.
  let h := 8 * (a + 1)
  obtain ⟨M, rules⟩ : ∃ M, ∀ r ∈ F, proofSize (r.conclusion :: r.premises) ≤ M := by
    classical
    exact ⟨_, fun r hr => le_sup (f := fun r : Rule => proofSize (r.conclusion :: r.premises)) (List.mem_toFinset.2 hr)⟩
  refine ⟨17 * (a + 1) + 1, (d + 2) * (h + 1), (7 * M ^ 2 + M + 3) * (h + 1), fun k large Φ lines width refutes short => ?_⟩
  obtain ⟨P, few⟩ := refutes.exists_ordered
  obtain ⟨bounded, fits⟩ := (P.bounded (few.trans short)).trees large
  exact ⟨_, _, P.circuit.split (fanInFor k) h, bounded,
    P.finds_violation ((Nat.two_pow_pos _).trans_le (two_pow_le_fanInFor k)) fits rules
      fun C hC => (width C hC).1.trans_le (le_fanInFor large)⟩

end RandomFrege
