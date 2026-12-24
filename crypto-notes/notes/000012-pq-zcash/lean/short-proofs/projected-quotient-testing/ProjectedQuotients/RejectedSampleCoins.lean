import ProjectedQuotients.AffineMaskEvents
import ProjectedQuotients.StaggeredTestDefinitions
/-! Rejected samples; a mask map in the coin of `γ`; cells exist. -/
open Polynomial Finset Module
open scoped Classical NNReal
namespace ProjQuotientTest
open PolyMultLevels (Pr Proto LastRound)
section
variable {B W ι Ω Out St Wit Or Qs : Type} [Field B] [Fintype B] [Fintype W] [Fintype ι] [Fintype Ω]
  [Fintype Qs] {Dom : Finset B}
  {R : Ω → Type} [∀ o, AddCommGroup (R o)] [∀ o, Module B (R o)] [∀ o, Module B[X] (R o)]
  [∀ o, IsScalarTower B B[X] (R o)] [∀ o, Finite (R o)]
  {R' : Out → Type} [∀ o, AddCommGroup (R' o)] [∀ o, Module B (R' o)] [∀ o, Module B[X] (R' o)]
  [∀ o, IsScalarTower B B[X] (R' o)] [∀ o, Finite (R' o)]
  {d s As r r₀ c' : ℕ} {O : Finset W} {ψ : ∀ o, W → R o} {E : Ends W R'} {π : ∀ o, R o → St → Proto Out}
  {ε₁ εγ εq : ℝ≥0} {Rd : Vec B W → Option Wit} {Rel : St → Wit → Prop} {pts : Qs → Set Dom}

lemma Pr_sub (good : Ω → Prop) (F : {o // good o} → Prop) : Pr (fun o => ∃ h : good o, F ⟨o, h⟩) ≤ Pr F := by
  rcases isEmpty_or_nonempty {o // good o} with h | h
  · exact (PolyMultLevels.Pr_false fun o ⟨a, _⟩ => h.elim ⟨o, a⟩).trans_le (PolyMultLevels.Pr_nonneg _)
  unfold Pr
  refine div_le_div₀ (by positivity) (Nat.cast_le.2 (card_le_card_of_surjOn Subtype.val fun o ho => ?_))
    (by exact_mod_cast Fintype.card_pos) (by exact_mod_cast Fintype.card_subtype_le _)
  obtain ⟨a, b⟩ : ∃ h : good o, F ⟨o, h⟩ := by simpa using ho
  exact ⟨⟨o, a⟩, by simpa using b, rfl⟩

theorem compiled_knowledge_rej {x : Or → ι → B} {U : Or → ι → W → B} (good : Ω → Prop)
    (h1 : ∀ a, Names (R := fun o : {o // good o} => R o.1) d (x a) (U a) (fun o => ψ o.1) s As r r₀ c' O ε₁ εγ)
    (rej : ∀ o, ¬ good o → ∀ v st, (π o v st).RBR fun o' => ¬ E.ok o') (hgap : ∀ o', Gap B (R' o') c')
    (hπ : ∀ o v st, SoundFF d r₀ E Rd (Rel st) (π o v st)) (hq : LastRound pts (As - 1) εq) :
    ((commit d s O x U ψ E π ε₁ εγ).bind (points As Rd εq pts)).Knowledge Rel := by
  refine (Proto.rbr_bind _ _).2 (Proto.RBR.mono (good := fun p => ∃ φs, p.Named As φs Rd Rel)
    (fun _ ⟨_, h⟩ => (h.last hq).mono fun _ h2 h3 => h2.1 ▸ (h2.2 h3).2) fun a => ?_)
  have k := (Pr_sub good _).trans (named (R := fun o : {o // good o} => R o.1) (E := E) (Rd := Rd) (Rel := Rel)
    (π := fun o => π o.1) (h1 a) hgap fun o => hπ o.1)
  refine ⟨_, k, fun o ho m => ?_⟩
  by_cases g : good o
  · obtain ⟨φs, h⟩ := not_not.1 (not_exists.1 ho g) m.1
    exact (h m.2).mono fun p hp => ⟨φs, hp.2⟩
  · exact (Proto.rbr_bind _ _).2 ((rej o g m.1 m.2).mono fun o' h =>
      Proto.rbr_coin_of_forall fun γ g => ⟨none, fun k => (h k).elim⟩)

theorem same_coin {x : ι → B} {U : ι → W → B} {ε₁ εγ : ℝ} (h : NamesM d x U ψ s As r r₀ c' O ε₁ εγ)
    {Γ : Type} [Fintype Γ] (γO : Γ → (O → B) →ₗ[B] Fin s → B) :
    Pr (fun o => ¬ ∀ v : R o, ∃ φs : Option (Vec B W), (∀ φ ∈ φs, Cand d x U As r φ) ∧
      ∀ (R' : Type) [AddCommGroup R'] [Module B R'] [Module B[X] R'] [IsScalarTower B B[X] R'] [Finite R'],
        Gap B R' c' → ∀ (ψ' : W → R') (v' : R'),
        Pr (fun γ : Γ × (R o × R' →ₗ[B] Fin s → B) => ¬ ∀ (g : Fin s → degreeLT B d) (S : Finset ι), Tr x S →
          #S = As → (∀ p ∈ S, Agrees d x U O (fun i => (ψ o i, ψ' i)) (v, v') (γ.2.coprod (γO γ.1)) g p) →
          ∃ φ ∈ φs, (nrm d φ ≤ r₀ ∧ nrm d φ + #{p ∈ S | ¬ Fits x U φ p} ≤ r) ∧ defect ψ' v' φ = 0 ∧
            NS d x U ∅ (fun i => (ψ o i, ψ' i)) (v, v') S ≠ ⊥ ∧
            ∀ χ ∈ NS d x U ∅ (fun i => (ψ o i, ψ' i)) (v, v') S, ∃ f : B[X], χ = f • φ) ≤ εγ) ≤ ε₁ :=
  (PolyMultLevels.Pr_mono fun o => mt fun h v => (h v).imp fun φs h => ⟨h.1, fun R' _ _ _ _ _ g ψ' v' =>
    PolyMultLevels.Pr_prod_le' ((PolyMultLevels.Pr_nonneg _).trans (h.2 R' g ψ' v' 0)) fun a => h.2 R' g ψ' v' (γO a)⟩).trans h
end

theorem cells_ex {d As r : ℕ} {low : Finset (ℕ × ℕ)} (h : ∀ t ∈ low, t.1 + t.2 ≤ r ∧ d + 1 + 2 * t.1 + t.2 ≤ As) :
    ∃ cls, Sorted d As r low cls := by
  refine ⟨(range (d + 2 * r + 1)).image fun l => (⟨0, r, r, l, low, low, 0, d + 2 * r, 2⟩ : Cls), h, ?_, ?_, ?_, ?_,
    ?_, ?_⟩
  all_goals try (intro κ hκ; obtain ⟨l, -, rfl⟩ := mem_image.1 hκ)
  · intro t ht; exact ⟨ht, Nat.zero_le _⟩
  · intro t ht; have := h t ht; exact ⟨ht, by dsimp; omega, by dsimp; omega⟩
  · simp
  · intro c; dsimp at c; exact absurd c (by decide)
  · intro c; dsimp at c; exact absurd c (by decide)
  · intro t ht t' ht' lam y _ _ c
    have := h t ht; have := h t' ht'
    exact ⟨_, mem_image.2 ⟨lam, mem_range.2 (by omega), rfl⟩, .inl ⟨ht, ht', rfl, Nat.zero_le _, by dsimp; omega⟩⟩
end ProjQuotientTest
