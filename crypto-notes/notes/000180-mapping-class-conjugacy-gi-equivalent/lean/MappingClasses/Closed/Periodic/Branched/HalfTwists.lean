import MappingClasses.Gluing.Charts
import MappingClasses.Groups.DehnNielsenBaer

/-!
# Half twists

Any puncture can be taken to any other by a class that becomes trivial when the punctures are filled in. For the two
ends of an edge this is a half twist. It changes just one generator of the deck group, the one that crosses the edge.
-/

noncomputable section

namespace MappingClasses.Branched

open Equiv Triangulation

variable {S S' : Triangulation} {φ : Perm Cusp} {x y : Cusp} {G : Type} [Group G]

/-- The loop around a cusp, as a member of the deck group. -/
def around (S : Triangulation) (x : Cusp) : S.deck := ⟨S.loop x, S.loop_mem x⟩

theorem deckEquiv_around (h : IsLift S S' φ) (x : Cusp) : h.deckEquiv (around S x) = around S' (φ x) :=
  Subtype.ext (h.loop_apply x).symm

theorem around_apply (γ : S.deck) (x : Cusp) : around S (γ.1 x) = γ * around S x * γ⁻¹ :=
  Subtype.ext (loop_deck_apply γ.2 x)

theorem exists_eq_zpow_around {γ : S.deck} (fixed : γ.1 x = x) : ∃ k : ℤ, γ = around S x ^ k :=
  (exists_eq_zpow_loop γ.2 fixed).imp fun _ eq => Subtype.ext eq

/-- How the loop around a puncture changes if we replace just one of the generators that are read around it. -/
private theorem isConj_hom_around (D : Domain S) {c : Fin S.size → S.deck} (hc : S.IsCocycle c) {e : Fin S.size}
    (he : S.puncture x = S.puncture (D.corner e))
    (others : ∀ e' ≠ e, S.puncture (D.corner e') = S.puncture (D.corner e) → (c e').1 = D.pairing e') :
    IsConj (around S (D.corner e) * ⟨D.pairing e, D.pairing_mem e⟩ * (c e)⁻¹) (hc.hom (around S x)) := by
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_one.2 (S.valence_pos e)
  obtain ⟨y, lies⟩ := mem_edgesAt.1 ((D.lies_over e).mem_edgesAt_iff.2 he)
  have read (i : ℕ) (le : i ≤ n) :
      (S.readAround c e (i + 1)).1 = (c e).1 * (D.pairing e)⁻¹ * S.readAround D.pairing e (i + 1) := by
    induction i with
    | zero => simp [readAround]
    | succ i ih =>
      have ne : ((S.next * S.rev) ^ (i + 1)) e ≠ e :=
        MulAction.pow_smul_ne_of_lt_period (m := S.next * S.rev) i.succ_pos (by omega)
      rw [readAround_succ, readAround_succ (c := D.pairing), Subgroup.coe_mul, ih (by omega), mul_assoc, others _ ne]
      exact (((D.lies_over e).puncture_eq_iff (D.lies_over _)).2 ⟨(i + 1 : ℕ), rfl⟩).symm
  refine isConj_iff.2 ⟨S.develop c x y, .trans ?_ (hc.holonomy_loop lies hn).symm⟩
  congr 2
  exact Subtype.ext (by simp [around, read n le_rfl, D.loop_corner hn, mul_assoc])

/-- The half twist about an edge between two different punctures. -/
private theorem exists_halfTwist (P : S.deck →* G) (filled : ∀ x, P (around S x) = 1) (D : Domain S) (e : Fin S.size)
    (ends : S.puncture (D.corner (S.rev e)) ≠ S.puncture (D.corner e)) : ∃ (σ : Perm Cusp) (hσ : IsLift S S σ),
      S.puncture (σ (D.corner e)) = S.puncture (D.corner (S.rev e)) ∧ ∀ γ, P (hσ.deckEquiv γ) = P γ := by
  classical
  let old (e : Fin S.size) : S.deck := ⟨D.pairing e, D.pairing_mem e⟩
  have back (e) : old (S.rev e) = (old e)⁻¹ := Subtype.ext (D.isCocycle e)
  let new := old e * (around S (D.corner (S.rev e)))⁻¹ * (old e)⁻¹ * around S (D.corner e) * old e
  let c (e' : Fin S.size) : S.deck := if e' = e then new else if S.rev e' = e then new⁻¹ else old e'
  have hc : S.IsCocycle c := fun e' => by
    have := S.rev_ne e'
    simp only [c, S.rev_rev, back]
    split_ifs <;> first | omega | simp
  have kept {e'} (ne : e' ≠ e) (ne' : e' ≠ S.rev e) : c e' = old e' :=
    (ite_eq_right ne).trans (ite_eq_right fun eq => ne' (by rw [← eq, S.rev_rev]))
  -- The substitution `c` takes peripheral loops to peripheral loops, so it comes from a class.
  have first {x} (hx : S.puncture x = S.puncture (D.corner e)) :
      IsConj (around S (D.corner (S.rev e))) (hc.hom (around S x)) := by
    refine .trans (isConj_iff.2 ⟨old e, ?_⟩)
      (isConj_hom_around D hc hx fun e' ne same => by rw [kept ne fun eq => ends (eq ▸ same)])
    show _ = _ * old e * _
    simp [c, new, mul_assoc]
  have loops (x) : ∃ y, IsConj (around S y) (hc.hom (around S x)) := by
    by_cases hx : S.puncture x = S.puncture (D.corner e)
    · exact ⟨_, first hx⟩
    by_cases hy : S.puncture x = S.puncture (D.corner (S.rev e))
    · refine ⟨D.corner e, .trans (isConj_iff.2 ⟨(old e)⁻¹, ?_⟩)
        (isConj_hom_around D hc hy fun e' ne same => by rw [kept (fun eq => ends (by rw [← same, eq])) ne])⟩
      show _ = _ * old (S.rev e) * _
      simp [c, new, mul_assoc, S.rev_ne, S.rev_rev, back]
    obtain ⟨y, edge⟩ := exists_farey x
    have same := (D.lies_over _).mem_edgesAt_iff.1 (mem_edgesAt.2 ⟨y, S.over_under edge⟩)
    have all {e'} (he : S.puncture x = S.puncture (D.corner e')) : c e' = old e' :=
      kept (fun eq => hx (eq ▸ he)) fun eq => hy (eq ▸ he)
    have := isConj_hom_around D hc same fun e' _ he => by rw [all (same.trans he.symm)]
    exact ⟨_, by rwa [all same, mul_inv_cancel_right] at this⟩
  obtain ⟨σ, hσ, conj⟩ := IsPeripheralHom.exists_isLift (T := S) (T' := S) (h := fun γ => (S.holonomy c γ).1)
    ⟨fun _ _ => Subtype.prop _, fun γ hγ δ hδ => congrArg Subtype.val (hc.holonomy_mul hγ hδ), fun x =>
      have ⟨y, hy⟩ := loops x
      have ⟨γ, eq⟩ := isConj_iff.1 hy
      ⟨_, congrArg Subtype.val ((around_apply γ y).trans eq).symm⟩⟩ le_rfl
  have acts (γ : S.deck) : hσ.deckEquiv γ = hc.hom γ := Subtype.ext (conj γ.1 γ.2)
  refine ⟨σ, hσ, ?_, fun γ => ?_⟩
  · obtain ⟨γ, eq⟩ := isConj_iff.1 (first rfl)
    rw [← acts, deckEquiv_around, ← around_apply] at eq
    rw [← S.loop_injective (Subtype.mk.inj eq), puncture_deck_apply γ.2]
  -- The new generator differs from the old one only by peripheral loops.
  have same : (fun e' => P (c e')) = fun e' => P (old e') := funext fun e' => by
    simp only [c]
    split_ifs with eq eq
    · simp [new, filled, eq]
    · simp [new, filled, ← eq, back]
    · rfl
  rw [acts, hc.hom_apply, ← hc.holonomy_map P γ.2, same]
  exact (D.holonomy_hom P).2 γ

/-- Some class takes a given puncture to another, and preserves a given homomorphism that kills the loops around all
punctures. -/
theorem exists_isLift_apply_eq (P : S.deck →* G) (filled : ∀ x, P (around S x) = 1) (x y : Cusp) :
    ∃ (σ : Perm Cusp) (hσ : IsLift S S σ), S.puncture (σ x) = S.puncture y ∧ ∀ γ, P (hσ.deckEquiv γ) = P γ := by
  induction farey_connected x y with
  | refl => exact ⟨1, .one S, rfl, fun γ => congrArg P (Subtype.ext (by simp))⟩
  | @tail y z _ edge ih =>
    by_cases same : S.puncture z = S.puncture y
    · exact same ▸ ih
    obtain ⟨σ, hσ, moves, invisible⟩ := ih
    obtain ⟨D, -⟩ := S.exists_isPolygon
    have hy := (D.lies_over _).mem_edgesAt_iff.1 (mem_edgesAt.2 ⟨z, S.over_under edge⟩)
    have hz := (D.lies_over _).mem_edgesAt_iff.1 (mem_edgesAt.2 ⟨y, (S.over_under edge).rev⟩)
    obtain ⟨τ, hτ, moves', invisible'⟩ := exists_halfTwist P filled D (S.under y z) (by rwa [← hy, ← hz])
    refine ⟨τ * σ, hτ.mul hσ, (hτ.puncture_eq_iff.2 (moves.trans hy)).trans (moves'.trans hz.symm), fun γ => ?_⟩
    rw [← invisible γ, ← invisible' (hσ.deckEquiv γ)]
    exact congrArg P (Subtype.ext (by simp [mul_assoc]))

end MappingClasses.Branched
