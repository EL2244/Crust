import Shared.ProofSystems.Algebraic.Monomials
import Shared.ProofSystems.Algebraic.Closure
/-!
# Reducing a monomial modulo a set of clauses

Order the monomials by degree, breaking ties in any way. A monomial is reducible modulo some clauses if, on their
solutions, it equals a combination of earlier monomials. On these solutions, every monomial equals exactly one combination of
irreducible ones.
-/
noncomputable section
namespace ProofSystems.PolynomialCalculus
variable {V : Type} (K : Type) [Field K] {S S' : Finset (Clause V)} {T U A : Finset V}

/-- The functions that vanish on all solutions of the clauses `S`. -/
def ideal (S : Finset (Clause V)) : Submodule K ((V → Bool) → K) where
  carrier := {f | ∀ x, (∀ C ∈ S, C.Holds x) → f x = 0}
  zero_mem' _ _ := rfl
  add_mem' hf hg x hx := by simp [hf x hx, hg x hx]
  smul_mem' a _ hf x hx := by simp [hf x hx]

variable {K} in
theorem ideal_mono {f : (V → Bool) → K} (hf : f ∈ ideal K S) (h : S ⊆ S') : f ∈ ideal K S' :=
  fun x hx => hf x fun C hC => hx C (h hC)

variable [Fintype V]

/-- The place of a monomial in an order in which lower degrees come first. -/
def place (T : Finset V) : ℕ := Fintype.equivFin (Finset V) T + Fintype.card (Finset V) * T.card

theorem place_lt (h : U.card < T.card) : place U < place T := by
  have := (Fintype.equivFin (Finset V) U).2
  have := Nat.mul_le_mul_left (Fintype.card (Finset V)) (Nat.succ_le_of_lt h)
  simp only [place, Nat.mul_succ] at *
  omega

theorem card_le_of_place_le (h : place U ≤ place T) : U.card ≤ T.card :=
  Nat.le_of_not_lt fun h' => absurd (place_lt h') (Nat.not_lt.2 h)

theorem place_injective (h : place U = place T) : U = T := by
  have := le_antisymm (card_le_of_place_le h.le) (card_le_of_place_le h.ge)
  rw [place, place, this] at h
  exact (Fintype.equivFin (Finset V)).injective (Fin.ext (Nat.add_right_cancel h))

theorem place_le (h : U ⊆ T) : place U ≤ place T := by
  rcases eq_or_ne U T with rfl | hne
  · exact le_rfl
  · exact (place_lt (Finset.card_lt_card (lt_of_le_of_ne h hne))).le

/-- On the solutions of `S`, the monomial `T` equals a combination of earlier monomials. -/
def Reducible (S : Finset (Clause V)) (T : Finset V) : Prop :=
  ∃ g ∈ spanOf K (place · < place T), term K T - g ∈ ideal K S

variable {K}

theorem Reducible.mono (h : Reducible K S T) (hS : S ⊆ S') : Reducible K S' T :=
  have ⟨g, hg, h⟩ := h
  ⟨g, hg, ideal_mono h hS⟩

/-- Normal forms are unique, since the last monomial of a nonzero function in the ideal is reducible. -/
theorem eq_zero_of_irreducible {f : (V → Bool) → K} (hf : f ∈ spanOf K (¬Reducible K S ·)) (hS : f ∈ ideal K S) :
    f = 0 := by
  obtain ⟨n, hn⟩ : ∃ n, f ∈ spanOf K fun T => ¬Reducible K S T ∧ place T < n :=
    ⟨Finset.univ.sup (place (V := V)) + 1,
      spanOf_mono hf fun T hT => ⟨hT, Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ T))⟩⟩
  induction n with
  | zero => exact (Submodule.mem_bot K).1 (mem_of_mem_spanOf hn fun T hT => absurd hT.2 (Nat.not_lt_zero _))
  | succ n ih =>
    apply ih
    by_cases h : ∃ T, ¬Reducible K S T ∧ place T = n
    · obtain ⟨T, hT, rfl⟩ := h
      have : f ∈ Submodule.span K {term K T} ⊔ spanOf K fun U => ¬Reducible K S U ∧ place U < place T :=
        mem_of_mem_spanOf hn fun U hU => by
          rcases (Nat.le_of_lt_succ hU.2).eq_or_lt with e | lt
          · exact place_injective e ▸ Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)
          · exact Submodule.mem_sup_right (term_mem ⟨hU.1, lt⟩)
      obtain ⟨_, last, g, hg, rfl⟩ := Submodule.mem_sup.1 this
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 last
      rcases eq_or_ne a 0 with rfl | ha
      · simpa using hg
      · refine absurd ⟨-(a⁻¹ • g), Submodule.neg_mem _ (Submodule.smul_mem _ _ (spanOf_mono hg fun _ h => h.2)), ?_⟩ hT
        simpa [smul_smul, ha] using Submodule.smul_mem _ a⁻¹ hS
    · exact spanOf_mono hn fun T hT => ⟨hT.1, lt_of_le_of_ne (Nat.le_of_lt_succ hT.2) fun e => h ⟨T, hT.1, e⟩⟩

variable [DecidableEq V]

/-- Every monomial has a normal form. It has no larger degree, and no variables but those of the monomial and the
clauses. -/
theorem exists_normalForm {d : ℕ} (hS : ∀ C ∈ S, C.vars ⊆ A) (hA : T ⊆ A) (hd : T.card ≤ d) :
    ∃ g ∈ spanOf K fun U => U ⊆ A ∧ U.card ≤ d ∧ ¬Reducible K S U, term K T - g ∈ ideal K S := by
  suffices term K T ∈ (spanOf K fun U => U ⊆ A ∧ U.card ≤ d ∧ ¬Reducible K S U) ⊔ ideal K S by
    obtain ⟨g, hg, f, hf, e⟩ := Submodule.mem_sup.1 this
    exact ⟨g, hg, by simpa [← e] using hf⟩
  induction hn : place T using Nat.strongRecOn generalizing T with
  | _ n ih =>
    subst hn
    by_cases h : Reducible K S T
    · -- Set the other variables to 0 in the reduction, and reduce its monomials in turn.
      obtain ⟨g, hg, h⟩ := h
      have h₁ : fix Aᶜ false (term K T - g) ∈ ideal K S := fun x hx =>
        h _ fun C hC => holds_of_agree (fun v hv => by simp [hS C hC hv]) (hx C hC)
      have h₂ : fix Aᶜ false g ∈ spanOf K fun U => U ⊆ A ∧ place U < place T :=
        fix_mem _ _ hg fun U hU => ⟨fun v hv => by simpa using (Finset.mem_sdiff.1 hv).2,
          (place_le Finset.sdiff_subset).trans_lt hU⟩
      rw [map_sub, fix_term_of_disjoint _ fun v hv => by simpa using hA hv] at h₁
      rw [← sub_add_cancel (term K T) (fix Aᶜ false g)]
      exact Submodule.add_mem _ (Submodule.mem_sup_right h₁)
        (mem_of_mem_spanOf h₂ fun U hU => ih _ hU.2 hU.1 ((card_le_of_place_le hU.2.le).trans hd) rfl)
    · exact Submodule.mem_sup_left (term_mem ⟨hA, hd, h⟩)

/-- A clause with a boundary variable outside the monomial is of no use in reducing it: fix that variable so that the
clause is true. -/
theorem Reducible.exists_enclosed (h : Reducible K S T) : ∃ S' ⊆ S, Enclosed S' T ∧ Reducible K S' T := by
  induction S using Finset.strongInduction with
  | H S ih =>
    by_cases hS : Enclosed S T
    · exact ⟨S, Finset.Subset.refl S, hS, h⟩
    obtain ⟨C, hC, v, hv, hvT, alone⟩ : ∃ C ∈ S, ∃ v ∈ C.vars, v ∉ T ∧ ∀ C' ∈ S, C' ≠ C → v ∉ C'.vars := by
      simpa [Enclosed] using hS
    obtain ⟨b, hb⟩ := Clause.mem_vars.1 hv
    obtain ⟨g, hg, h⟩ := h
    have : fix {v} b (term K T - g) ∈ ideal K (S.erase C) := fun x hx => h _ fun C' hC' => by
      rcases eq_or_ne C' C with rfl | hne
      · exact ⟨_, hb, by simp⟩
      · exact holds_of_agree (fun u hu => ite_eq_right fun e : u ∈ {v} => alone C' hC' hne (by rwa [← Finset.mem_singleton.1 e]))
          (hx C' (Finset.mem_erase.2 ⟨hne, hC'⟩))
    rw [map_sub, fix_term_of_disjoint (A := {v}) _ fun u hu e => hvT (Finset.mem_singleton.1 e ▸ hu)] at this
    obtain ⟨S', hS', h⟩ := ih _ (Finset.erase_ssubset hC)
      ⟨_, fix_mem _ _ hg fun U hU => (place_le Finset.sdiff_subset).trans_lt hU, this⟩
    exact ⟨S', hS'.trans (Finset.erase_subset _ _), h⟩

/-- If any few clauses reduce a monomial, then its closure does. -/
theorem Reducible.closure {Φ : CNF V} {r : ℝ} (h : Reducible K S T) (hS : Few Φ r S) :
    Reducible K (closure Φ r T) T :=
  have ⟨_, hS', enclosed, h⟩ := h.exists_enclosed
  h.mono (subset_closure (hS.subset hS') enclosed)

end ProofSystems.PolynomialCalculus
