import GraphIsomorphism.Groups.Definitions
import GraphIsomorphism.Matching.MatchedParts
import GraphIsomorphism.Matching.StructuredPart

/-!
# Matching two relations (Proposition 10.1)

The relations are refined to coherent configurations. Then either some part has a structure of its own, or some parts
are matched with one another. In both cases a small piece of the configuration is still asymmetric, and its isomorphisms
can be computed.
-/

noncomputable section

namespace GraphIsomorphism

open Complexity Equiv Finset PermGroups Pointwise WeisfeilerLeman

section
variable {V : Type} [DecidableEq V] {parts : Finset (Finset V)} {R R' : Finset (List V)} {t w : ℕ}

/-- The input of the refinement: whether a tuple is in the relation, and whether it lies in one part. -/
def firstColor (parts : Finset (Finset V)) (R R' : Finset (List V)) (side : Bool) (u : List V) : Bool × Bool :=
  (decide (u ∈ cond side R' R), decide (∃ Δ ∈ parts, ∀ a ∈ u, a ∈ Δ))

/-- The Weisfeiler–Leman algorithm provides the two configurations. -/
theorem refinement_color [Fintype V] (partition : ∀ v, ∃! Δ, Δ ∈ parts ∧ v ∈ Δ) (eight_le : ∀ Δ ∈ parts, 8 ≤ #Δ)
    (large : #parts = 1 ∨ (10 * t) ^ 8 ≤ Fintype.card V ∧ ∀ Δ ∈ parts, Fintype.card V ^ 3 ≤ #Δ ^ 4)
    (arity : 45 * t + baseConstant * lg (Fintype.card V) ≤ w) (short : ∀ u ∈ R, u.length ≤ t)
    (asymmetric : Asymmetric parts R) :
    Refinement parts R R' t w (color w (firstColor parts R R') false) (color w (firstColor parts R R') true) := by
  have two : 2 ≤ w := by unfold baseConstant lg at arity; omega
  have sees (side) : SeesParts (color w (firstColor parts R R') side) (partOf parts) := fun a b a' b' e => by
    simpa [partOf] using decide_eq_decide.1 (congrArg Prod.snd (eq_of_color_eq (v := [b', a']) two e))
  refine ⟨partition, eight_le, large, arity, isCoherent_color two _, isCoherent_color two _, sees _, sees _,
    fun σ permutes maps u len => color_map (fun u => Prod.ext (decide_eq_decide.2 ?_) (decide_eq_decide.2 ?_)) len, ?_⟩
  · exact maps ▸ (smul_mem_smul_finset_iff σ).symm
  · refine (MulAction.toPerm σ : Perm (Finset V)).exists_congr fun Δ =>
      and_congr (MulAction.mem_stabilizer_finset.1 permutes Δ).symm ?_
    exact (List.forall_mem_map.trans (forall₂_congr fun _ _ => smul_mem_smul_finset_iff σ)).symm
  · obtain ⟨Δ, hΔ, a, ha, b, hb, c, hc, ab, ac, bc, u, hu, moved⟩ := asymmetric
    have len := short u hu
    exact ⟨Δ, hΔ, u, len, a, ha, b, hb, c, hc, ab, ac, bc, fun e =>
      moved ((decide_eq_decide.1 (congrArg Prod.fst (eq_of_color_eq (by omega) e))).2 hu)⟩

end

variable {α : Type} {O : α → Oracle} {e : α → Tree} {Γ : α → Type} [∀ a, Coded (Γ a)] [∀ a, Fintype (Γ a)]
  [∀ a, DecidableEq (Γ a)] {parts : ∀ a, Finset (Finset (Γ a))} {R R' : ∀ a, Finset (List (Γ a))} {t size price : α → ℕ}

/-- The two cases, once the configurations are known. -/
theorem matching_of_refinement {C : α → Type} [∀ a, Coded (C a)] {χ χ' : ∀ a, List (Γ a) → C a} {w : α → ℕ}
    (H : ∀ a, Refinement (parts a) (R a) (R' a) (t a) (w a) (χ a) (χ' a)) (hΓ : Listed e Γ)
    (hχ : PTime (ext e fun a => List (Γ a)) fun p => χ p.1 p.2)
    (hχ' : PTime (ext e fun a => List (Γ a)) fun p => χ' p.1 p.2)
    (hparts : PTime e parts) (ht : PTime e t) (hw : PTime e w) (time : PBound e fun a => (Fintype.card (Γ a) + 1) ^ w a)
    (oracle : Answers O e size price) (fits : ∀ a, ∀ Δ ∈ parts a, #Δ ≤ size a) :
    Finds O e (fun a => #(parts a) ^ 2 * price a) fun a => Matches (parts a) (R a) (R' a) := by
  classical
  have test {ψ : ∀ a, List (Γ a) → C a} (hψ : PTime (ext e fun a => List (Γ a)) fun p => ψ p.1 p.2) :
      PDec e fun a => ∀ Δ ∈ parts a, Homogeneous (ψ a) (40 * t a) Δ :=
    .ball hparts <|
      pdec_homogeneous (ptime_tuplesUpTo hΓ hw time).weaken (by polytime) .var (by polytime) fun p => (H p.1).long
  refine .branch _ (test hχ) (.branch _ ((test hχ').pull Subtype.val .self) ?both ?first) ?structured <;> clear test
  case structured =>
    -- Case 1: some part has a structure of its own.
    refine (computes_componentwise (fun p => H (Subtype.val p)) (by polytime) (by polytime) (by polytime) (by polytime)
      (by polytime) (time.pull _ (by input)) (oracle.pull _ (by input)) (fun _ => fits _) (by polytime)).finds
      fun p => ?_
    obtain ⟨Δ, hΔ, differ⟩ := not_forall₂.1 p.2
    exact (H _).matches_componentwise hΔ differ
  case both =>
    -- Case 2: no part of either configuration has one.
    refine Computes.finds (PTime.computes ?_) fun p => (H p.1.1).matches_gridIsos p.1.2
    exact Refinement.ptime_gridIsos (fun p => H p.1.1) (by polytime) (by polytime) (by polytime) (by polytime)
      (fun p => p.1.2) fun p => p.2
  case first =>
    exact Computes.finds (f := fun _ => ∅) (PTime.computes (by polytime)) fun p => (H p.1.1).matches_empty p.1.2 p.2

omit [∀ a, DecidableEq (Γ a)] in
/-- Time `k ^ O(t + log k)` is enough for a refinement of dimension `w = 45 t + c₀ log k`. -/
theorem exists_dimension (hΓ : Listed e Γ) (ht : PTime e t) (two : ∀ a, 2 ≤ Fintype.card (Γ a))
    (time : PBound e fun a => Fintype.card (Γ a) ^ (t a + lg (Fintype.card (Γ a)))) :
    ∃ w : α → ℕ, PTime e w ∧ (PBound e fun a => (Fintype.card (Γ a) + 1) ^ w a) ∧
      ∀ a, 45 * t a + baseConstant * lg (Fintype.card (Γ a)) ≤ w a := by
  refine ⟨fun a => 45 * t a + baseConstant * lg (Fintype.card (Γ a)), by polytime,
    (time.pow (2 * baseConstant)).of_le fun a => ?_, fun _ => le_rfl⟩
  have two := two a
  refine (Nat.pow_le_pow_left (show _ ≤ Fintype.card (Γ a) ^ 2 by nlinarith) _).trans ?_
  rw [← pow_mul, ← pow_mul]
  exact Nat.pow_le_pow_right (by omega) (by simp only [baseConstant]; omega)

/-- **Proposition 10.1.** Let `R` be a relation of arity `t` on `k` points that is not invariant under the alternating
groups of the `s` parts. In time `k ^ O(t + log k)`, and with `s ^ 2` queries on one part each, one finds a coset
that contains the permutations from `R` to `R'` and has lost some of the symmetry. -/
theorem matching (hΓ : Listed e Γ) (hparts : PTime e parts) (hR : PTime e R) (hR' : PTime e R') (ht : PTime e t)
    (time : PBound e fun a => Fintype.card (Γ a) ^ (t a + lg (Fintype.card (Γ a))))
    (oracle : Answers O e size price) (fits : ∀ a, ∀ Δ ∈ parts a, 8 ≤ Δ.card ∧ Δ.card ≤ size a)
    (partition : ∀ a v, ∃! Δ, Δ ∈ parts a ∧ v ∈ Δ) (arity : ∀ a, ∀ u ∈ R a, u.length ≤ t a)
    (asymmetric : ∀ a, Asymmetric (parts a) (R a))
    (large : ∀ a, (parts a).card = 1 ∨
      (10 * t a) ^ 8 ≤ Fintype.card (Γ a) ∧ ∀ Δ ∈ parts a, Fintype.card (Γ a) ^ 3 ≤ Δ.card ^ 4) :
    Finds O e (fun a => #(parts a) ^ 2 * price a) fun a => Matches (parts a) (R a) (R' a) := by
  have two (a) : 2 ≤ Fintype.card (Γ a) :=
    let ⟨Δ, hΔ, _⟩ := asymmetric a
    le_trans (by omega) ((fits a Δ hΔ).1.trans (card_le_univ Δ))
  obtain ⟨w, hw, time, long⟩ := exists_dimension hΓ ht two time
  have colors := ptime_color (R := fun a => firstColor (parts a) (R a) (R' a)) hΓ hw time (by polytime [PDec.bex])
  have refined := fun a =>
    refinement_color (R' := R' a) (partition a) (fun Δ hΔ => (fits a Δ hΔ).1) (large a) (long a) (arity a)
      (asymmetric a)
  exact matching_of_refinement refined hΓ (colors false) (colors true) hparts ht hw time oracle
    fun a Δ hΔ => (fits a Δ hΔ).2

end GraphIsomorphism
