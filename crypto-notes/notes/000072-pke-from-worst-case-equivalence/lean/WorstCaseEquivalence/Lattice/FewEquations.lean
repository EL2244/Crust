import WorstCaseEquivalence.Lattice.SmallPart
import WorstCaseEquivalence.Background.RationalMatrices
import WorstCaseEquivalence.Background.Subspaces

/-!
# Finding the small part

This prepares the search of Section 9.2. A projection onto `D` within the group ring is the solution of a linear system.
`SmallPart.lean` then names polynomially many candidates, and all are tried.
-/

noncomputable section
namespace WorstCaseEquivalence
open Complexity Cryptography Equiv Matrix PermGroups

/-- A projection onto `D` is a matrix that fixes the generators of `D`, and whose columns pass its parity checks. -/
private theorem projects_iff {n : ℕ} {F : Type} [Field F] (P : Square F n) (D : LinearCode F (Fin n)) :
    P * P = P ∧ LinearMap.range P.mulVecLin = D ↔
      generatorMatrix D.perp * P = 0 ∧ ∀ i, P *ᵥ generatorMatrix D i = generatorMatrix D i := by
  have checks : generatorMatrix D.perp * P = 0 ↔ ∀ v, P *ᵥ v ∈ D := ext_iff_mulVec.trans <| forall_congr' fun v => by
    rw [← mulVec_mulVec, zero_mulVec, funext_iff]
    exact mem_iff_parityChecks.symm
  have fixes : (∀ i, P *ᵥ generatorMatrix D i = generatorMatrix D i) ↔ ∀ v ∈ D, P *ᵥ v = v := by
    simpa only [SetLike.le_def, LinearMap.mem_ker, mulVecLin_apply, sub_mulVec, one_mulVec, sub_eq_zero] using
      (le_iff_generatorMatrix (D := D) (V := LinearMap.ker (P - 1).mulVecLin)).symm
  rw [checks, fixes]
  constructor
  · rintro ⟨idem, rfl⟩
    exact ⟨fun v => ⟨v, rfl⟩, fun _ ⟨v, eq⟩ => by rw [← eq, mulVecLin_apply, mulVec_mulVec, idem]⟩
  · refine fun ⟨into, id⟩ => ⟨ext_iff_mulVec.2 fun v => by rw [← mulVec_mulVec, id _ (into v)], ?_⟩
    exact le_antisymm (fun _ ⟨v, eq⟩ => eq ▸ into v) fun v hv => ⟨v, id v hv⟩

variable {α : Type} {e : α → Tree} {n q : α → ℕ} [∀ a, Fact (q a).Prime] {G : ∀ a, Subgroup (Perm (Fin (n a)))}
  {Γ : ∀ a, Finset (Perm (Fin (n a)))}

section AnyField
variable {F : α → Type} [∀ a, Field (F a)] [∀ a, Coded (F a)] {D : ∀ a, LinearCode (F a) (Fin (n a))}
  {E : ∀ a, Square (F a) (n a)}

private theorem exists_projection (hF : PField e F) (hn : PTime e n) (hΓ : PTime e Γ) (hD : PTime e D) :
    ∃ P : ∀ a, Square (F a) (n a), PTime e P ∧ ∀ a, Spans (Γ a) (G a) → IsSummand (G a) (D a) →
      P a ∈ groupAlgebra (F a) (G a) ∧ P a * P a = P a ∧ LinearMap.range (P a).mulVecLin = D a := by
  have ⟨_, _, _, _⟩ := hF
  have listed := Listed.coeFinset hΓ
  let conditions (a) (X : Square (F a) (n a)) (x : Bool × Fin (n a) × Fin (n a)) : F a :=
    cond x.1 ((X *ᵥ generatorMatrix (D a) x.2.1) x.2.2) ((generatorMatrix (D a).perp x.2.1 ᵥ* X) x.2.2)
  let wanted (a) (x : Bool × Fin (n a) × Fin (n a)) : F a := cond x.1 (generatorMatrix (D a) x.2.1 x.2.2) 0
  have meaning (a X) : conditions a X = wanted a ↔ X * X = X ∧ LinearMap.range X.mulVecLin = D a := by
    simp only [projects_iff, funext_iff, Prod.forall, Bool.forall_bool, ← Matrix.ext_iff (N := 0)]
    rfl
  have linear (a) : IsLinearMap (F a) (conditions a) :=
    ⟨fun _ _ => by ext ⟨_ | _, _⟩ <;> simp [conditions, add_mulVec, vecMul_add],
      fun _ _ => by ext ⟨_ | _, _⟩ <;> simp [conditions, smul_mulVec, vecMul_smul]⟩
  have system (a) (c : Γ a → F a) :
      (of fun x (g : Γ a) => conditions a (permMatrix _ g.1) x) *ᵥ c = (linear a).mk' _ (∑ g, c g • permMatrix _ g.1) := by
    simp only [map_sum, map_smul]
    ext x
    simp [mulVec, dotProduct, mul_comm]
  obtain ⟨c, hc, solves⟩ := PTime.exists_mulVec_eq (A := fun a => of fun x (g : Γ a) => conditions a (permMatrix _ g.1) x)
    (b := wanted) hF listed (by polytime) (by polytime)
  refine ⟨fun a => ∑ g, c a g • permMatrix _ g.1, by polytime, fun a spans ⟨P, mem, projects⟩ => ⟨spans.mem_iff.2 ⟨_, rfl⟩, ?_⟩⟩
  obtain ⟨c₀, rfl⟩ := spans.mem_iff.1 mem
  exact (meaning a _).1 ((system a _).symm.trans (solves a ⟨c₀, (system a _).trans ((meaning a _).2 projects)⟩))

private theorem pdec_fixes_code (hF : PField e F) (hG : PTime e G) (hD : PTime e D) : PDec e fun a => Fixes (G a) (D a) := by
  refine PDec.congr (p := fun a => ∀ g ∈ generators (G a : Set (Perm (Fin (n a)))), g • D a = D a)
    (by polytime [ptime_smul_code]) fun a => ?_
  refine Iff.trans ?_ (Subgroup.closure_le (MulAction.stabilizer (Perm (Fin (n a))) (D a)))
  rw [closure_generators, Subgroup.closure_eq]
  rfl

private theorem ptime_partOf {dual : α → Bool} (hF : PField e F) (hE : PTime e E) (hdual : PTime e dual) (hD : PTime e D) :
    PTime e fun a => partOf (E a) (dual a) (D a) := by
  have := listed_of_subspace hD
  polytime

/-- The projections for all shares `i / j`. -/
private theorem exists_shareProjections {P : ∀ a, Square (F a) (n a)} (hF : PField e F) (hn : PTime e n) (hG : PTime e G)
    (hE : PTime e E) (hP : PTime e P) : ∃ ε : ∀ a, Fin (n a + 1) × Fin (n a + 1) → Square (F a) (n a), PTime e ε ∧
      ∀ a, CharAbove (F a) (n a) → ∀ x, ε a x = shareProjection (G a) (E a) (P a) (x.1.1 / x.2.1) := by
  have ⟨_, _, _, _⟩ := hF
  obtain ⟨Z, hZ, eqZ⟩ := exists_ptime_classAverage hF hn hG hP
  obtain ⟨ε, hε, eqε⟩ := exists_ptime_classAverage (e := ext e fun a => Fin (n a + 1) × Fin (n a + 1))
    (X := fun p => E p.1 * kernelProjection (Z p.1 - (p.2.1.1 / p.2.2.1 : F p.1) • 1)) (hF.pull _ ptree_ext) hn.weaken hG.weaken
    (by polytime)
  exact ⟨fun a x => ε ⟨a, x⟩, .lam (by polytime) hε, fun a char x => (eqε ⟨a, x⟩ char).trans (by rw [eqZ a char]; rfl)⟩

end AnyField

variable {E : ∀ a, Square ℚ (n a)} {D D' : ∀ a, LinearCode (𝔽 (q a)) (Fin (n a))}

/-- **Either many equations or a small subspace.** From `(D, D')` one computes a pair of dimension at most `κ₀` that every
equivalence matches. It is informative unless `D` constrains the component. -/
theorem exists_small_pair (hn : PTime e n) (hq : BTime e q) (hG : PTime e G) (hΓ : PTime e Γ) (hE : PTime e E) (hD : PTime e D)
    (hD' : PTime e D') : ∃ S S' : ∀ a, LinearCode (𝔽 (q a)) (Fin (n a)), PTime e S ∧ PTime e S' ∧
      ∀ a, (S a).dim ≤ κ₀ (n a) (q a) ∧ (n a < q a → Spans (Γ a) (G a) → IsSummand (G a) (D a) →
        (¬Fixes (G a) (D a) → n a ^ 34 < q a →
          IsComponent (G a) (E a) ∧ ¬Fixes (G a) ((D a).map (reduce (q a) (E a)).mulVecLin)) →
        (∀ g ∈ G a, g • D a = D' a → g • S a = S' a) ∧
          (¬Fixes (G a) (D a) → ¬Fixes (G a) (S a) ∨ n a ^ 34 < q a ∧ Constrains (G a) (D a) (E a))) := by
  classical
  have hF := pfield_primeField hq
  obtain ⟨P, hP, projects⟩ := exists_projection (G := G) hF hn hΓ hD
  obtain ⟨ε, hε, eqε⟩ := exists_shareProjections hF hn hG (ptime_reduce hn hq hE) hP
  -- The candidates are `D` itself, and the parts of `D` and of its dual. We take a small one that `G` moves, if there is any.
  let part (a) (c : Option ((Fin (n a + 1) × Fin (n a + 1)) × Bool)) (V : LinearCode (𝔽 (q a)) (Fin (n a))) :=
    c.elim V fun x => partOf (ε a x.1) x.2 V
  let good (a c) := (part a c (D a)).dim ≤ κ₀ (n a) (q a) ∧ ¬Fixes (G a) (part a c (D a))
  obtain ⟨c, hc, best⟩ := PDec.exists_ptime (e := e) (p := fun a c => good a c ∨ ¬∃ c, good a c) (by polytime)
    (by polytime [pdec_le_κ₀, pdec_fixes_code, ptime_partOf])
    fun a => (em (∃ c, good a c)).elim (.imp fun _ => .inl) (⟨none, .inr ·⟩)
  refine ⟨fun a => if good a (c a) then part a (c a) (D a) else ⊥, fun a => if good a (c a) then part a (c a) (D' a) else ⊥,
    by polytime [pdec_le_κ₀, pdec_fixes_code, ptime_partOf], by polytime [pdec_le_κ₀, pdec_fixes_code, ptime_partOf], fun a => ?_⟩
  dsimp only
  by_cases found : good a (c a)
  · rw [ite_eq_left found, ite_eq_left found]
    refine ⟨found.1, fun lt _ _ _ => ⟨fun g hg maps => ?_, fun _ => .inl found.2⟩⟩
    rcases c a with _ | x
    · exact maps
    · exact maps ▸ smul_partOf (eqε a (charAbove_of_lt lt) x.1 ▸ fun _ => classAverage_comm _) hg x.2 (D a)
  rw [ite_eq_right found, ite_eq_right found]
  have nothing := (best a).resolve_left found
  refine ⟨by simp [LinearCode.dim], fun lt spans summand component => ⟨fun g _ _ => ?_, fun moved => .inr ?_⟩⟩
  · exact (Submodule.eq_bot_iff _).2 fun x (h : x ∘ g = 0) => g.surjective.injective_comp_right h
  -- Since `D` itself is too large, `κ₀ < n`.
  have large : n a ^ 34 < q a := not_le.1 fun le => nothing ⟨none, ((D a).finrank_le_card.trans_eq (Fintype.card_fin _)).trans
    ((le_κ₀_iff (Fact.out : (q a).Prime).one_lt).2 (pow_mul (n a) 34 _ ▸ Nat.pow_le_pow_left le _)), moved⟩
  obtain ⟨mem, idem, range⟩ := projects a spans summand
  refine ⟨large, not_not.1 fun few => ?_⟩
  obtain ⟨i, j, dual, small⟩ := exists_small_part (component moved large).1 large mem idem range (component moved large).2 few
  rw [← eqε a (charAbove_of_lt lt) (i, j)] at small
  exact nothing ⟨some ((i, j), dual), small⟩

end WorstCaseEquivalence
