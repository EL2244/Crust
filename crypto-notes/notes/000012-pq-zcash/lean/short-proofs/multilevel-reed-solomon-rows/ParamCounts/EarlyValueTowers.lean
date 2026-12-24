import ParamCounts.PaddedLength
import PolyMultipliers.DeferredProducts
import PolyMultipliers.MergingCoins
/-! Towers of one-row levels with early values and deferred terms. -/
open Polynomial Finset Module PolyMultLevels
open scoped Classical NNReal
namespace SeedParamCount
variable {B F I W J Ch St St' O Q Cells Ξ Y A Γ T : Type} [Field B] [Field F] [Algebra B F] [Fintype I]
  [Fintype W] [Fintype J] [Fintype Ch] [Fintype Q] [Fintype Ξ] [Fintype A] [Fintype Γ] [Fintype T]
  {Dom : Finset B} {H n : ℕ}

theorem all_of_tables {Rel : Table B J H → Prop} {π : Proto O} {y : O → J → F} {Adm : O → Set F[X]}
    (h : S1 Rel π y Adm) (ℒ : ℕ) : SoundAll ℒ Rel (π.times ℒ) y Adm := fun 𝒯 h𝒯 =>
  (rbr_scale (A := {f ∈ 𝒯 | ¬ Rel f}) ((card_filter_le _ _).trans h𝒯) π
    fun f hf => h f (mem_filter.1 hf).2).mono fun _ ho f a b => ho f (mem_filter.2 ⟨a, b⟩)

theorem all_of_early [Fintype F] {ℒ Θ : ℕ} {η εq εm : ℝ≥0} {pin : Ξ → Table B J H → Y}
    (hp : KeepsRank B pin 1 η) {pts : Q → Set Dom} (hq : LastRound pts Θ εq) {cf : Γ → A → F}
    (hm : Merges cf εm) (eqs : Table B J H → Prop) (pass : Table B J H → Dom → Prop)
    (idx : J → Fin n → Bool) (w : Ξ → Y → Q → A → (Fin n → Bool) → Dual F F[X])
    (tm : Ξ → Y → Q → A → T → Term F n) (v : Ξ → Y → Q → A → F)
    (h : ∀ ξ υ q f, Meets idx (w ξ υ q) (tm ξ υ q) (v ξ υ q) f →
      (eqs f ∧ ∀ x ∈ pts q, pass f x) ∧ pin ξ f = υ) :
    SoundAll ℒ (fun f => eqs f ∧ Θ < #{x | pass f x}) (earlyDown ℒ η εq εm cf w tm v)
      (fun o j => eqw o.1 (idx j)) fun o => {h | o.2.1 h = o.2.2} := by
  intro 𝒯 h𝒯
  refine list_pinned h𝒯 hp (early := fun _ _ => .done ())
    (holds := fun f _ q => eqs f ∧ ∀ x ∈ pts q, pass f x) (εγ := εm)
    (rest := fun ξ υ _ q γ => (cubeRounds n (fun b => ∑ a, cf γ a • w ξ υ q a b)
      (∑ a, cf γ a * v ξ υ q a)).bind fun o =>
      .done (o.1, o.2.1, o.2.2 - ∑ a, cf γ a * ∑ t, (tm ξ υ q a t).at o.1))
    (fun ξ υ f hf => invalid_rare hq hf) fun ξ υ _ q f hn => ?_
  obtain ⟨bad, b1, b2⟩ := deferred_tables (Dom := ({0} : Finset B)) (Θ := 0) (εq := 0)
    (pts := fun _ : Unit => Set.univ) (fun S hS => (Pr_false fun _ e => by
      have := e (Set.mem_univ ⟨0, mem_singleton_self _⟩)
      rw [card_eq_zero.1 (Nat.le_zero.1 hS)] at this
      simp at this).trans_le le_rfl) hm (fun g => g ≠ f) (fun _ _ => True) idx
    (fun _ => w ξ υ q) (fun _ => tm ξ υ q) (fun _ => v ξ υ q)
    (fun g _ e => ⟨fun hg => hn (h ξ υ q f (hg ▸ e)), fun _ _ => trivial⟩) f (by simp)
  refine ⟨fun γ => bad ((), γ), ?_, fun γ hγ => b2 ((), γ) hγ⟩
  rw [zero_add] at b1
  exact le_trans (le_of_eq (Pr_equiv (Equiv.uniqueProd Γ Unit).symm bad)) b1

theorem clear_terms [Fintype F] {Θ : ℕ} {εq εm : ℝ≥0} {pts : Q → Set Dom} (hq : LastRound pts Θ εq)
    {cf : Γ → A → F} (hm : Merges cf εm) (eqs : Table B J H → Prop) (pass : Table B J H → Dom → Prop)
    (idx : J → Fin n → Bool) (w : Q → A → (Fin n → Bool) → Dual F F[X]) (tm : Q → A → T → Term F n)
    (v : Q → A → F) (h : ∀ q f, Meets idx (w q) (tm q) (v q) f → eqs f ∧ ∀ x ∈ pts q, pass f x) :
    (clearRounds B H idx (handDownDeferred εq εm cf w tm v)).Doomed
      fun _ f => eqs f ∧ Θ < #{x | pass f x} :=
  clear_rounds (deferred_tables hq hm eqs pass idx w tm v fun f q => h q f)

theorem doomed_knowledge {Wit : Type} {Rel : St → Wit → Prop} {π : Proto (Outcome St Wit)}
    (h : π.Doomed Rel) : π.Knowledge Rel := by
  have all : ∀ {g : Outcome St Wit → Prop} {π : Proto (Outcome St Wit)}, π.All g → π.RBR g := by
    intro g π h
    induction π with
    | done o => exact h
    | send _ _ ih => exact fun m => ih m (h m)
    | coin ε _ _ ih => exact Proto.rbr_coin_of_forall fun c => ih c (h c)
  induction π with
  | done o => exact fun a => absurd a h
  | send _ _ ih => exact fun m => ih m (h m)
  | coin ε _ _ ih =>
    rcases h with ⟨st, w, r, a⟩ | h
    · exact Proto.rbr_coin_of_forall fun c => (all (a c)).mono fun o ho _ => ⟨w, ho.2, ho.1 ▸ r⟩
    · exact ⟨_, h, fun c hc => ih c (not_not.1 hc)⟩

theorem powers_any [Fintype F] {m : ℕ} (e : A ≃ Fin m) :
    Merges (fun (γ : F) a => γ ^ (e a : ℕ)) ((m - 1 : ℕ) / Fintype.card F) := fun v hv => by
  refine le_trans (le_of_eq (Pr_congr fun γ => ?_)) ((powers_merge m).1 (v ∘ e.symm) fun h =>
    hv (funext fun a => by simpa using congrFun h (e a)))
  rw [← e.sum_comp]
  simp

theorem value_pin [Fintype F] {V : Type} [AddCommGroup V] [Module B V] {N : ℕ}
    {read : V →ₗ[B] degreeLT B N} (h : Function.Injective read) :
    KeepsRank B (fun (ξ : F) f => aeval ξ (read f).1) 1 ((N - 1 : ℕ) / Fintype.card F) := by
  intro g₀ g hg
  have : (read (g 0 - g₀)).1 ≠ 0 := fun e => hg.ne_zero 0 (h (by rw [map_zero]; exact Subtype.ext e))
  refine le_trans ?_ (Pr_zero (map_ne_zero (f := algebraMap B F) this) (natDegree_map_le.trans
    (natDegree_le_pred (mem_degreeLT.1 (read _).2))))
  apply Pr_mono
  intro ξ e
  rw [eval_map_algebraMap, map_sub, Submodule.coe_sub, map_sub, sub_eq_zero]
  exact e 0

variable [FiniteDimensional B F]

theorem early_equations (lv : PadRow F I W Ch Dom H) (y' : O → W → F) (y'' : O → I → F)
    (Adm : O → Set F[X]) {H' t : ℕ} {idx : J → Fin n → Bool} (hi : idx.Injective)
    (read : Table B J H' →ₗ[B] lv.Row) (p : Late St W O F Ch Dom) (x : Fin t → Dom)
    (pin : A → Table B J H' →ₗ[B] F) (υ : A → F) (tm : Option (Fin t) ⊕ A → T → Term F n) :
    ∃ w v, ∀ f, Meets idx w tm v f ↔
      (lv.eqs y'' Adm p (read f) ∧ ∀ i, lv.pass y' p (read f) (x i)) ∧ ∀ a, pin a f = υ a := by
  have one : ∀ o : Option (Fin t), ∃ (ℓ : lv.Row →ₗ[B] F) (c : F), ∀ G, ℓ G = c ↔
      o.elim (lv.eqs y'' Adm p G) fun i => lv.pass y' p G (x i) := by
    rintro (_ | i)
    · by_cases h : p.ζ ∈ lv.Z ∧ p.h ∈ Adm p.out
      · have hR := lv.real h.1 (y' p.out) (y'' p.out)
        refine ⟨⟨⟨fun G => ∑ u, y'' p.out u * aeval p.ζ (lv.σ.cmp G u), fun G G' => hR.add _ _⟩,
          fun c G => ?_⟩, p.h.eval p.ζ, fun G => (and_iff_right h).symm⟩
        have := hR.semi (C c) G
        rw [aeval_C, aeval_C, ← Algebra.smul_def, ← Algebra.smul_def] at this
        exact this
      · exact ⟨0, 1, fun G => iff_of_false zero_ne_one fun a => h a.1⟩
    · exact ⟨Algebra.linearMap B F ∘ₗ ⟨⟨fun G => ev G.1 (x i), fun _ _ => by simp⟩, fun _ _ => by simp⟩,
        algebraMap B F _, fun G => (algebraMap B F).injective.eq_iff⟩
  choose ℓ c hℓ using one
  choose w hw using fun o : Option (Fin t) ⊕ A => linear_form hi (o.elim (fun o => ℓ o ∘ₗ read) pin)
  refine ⟨w, fun o => o.elim c υ + ∑ t, (tm o t).value, fun f => ?_⟩
  simp only [Meets, ← hw, add_left_inj, Sum.forall, Sum.elim_inl, Sum.elim_inr, LinearMap.comp_apply, hℓ,
    Option.forall, Option.elim]

theorem pad_over (lv : PadRow F I W Ch Dom H) {π : St → Proto O} {y' : O → W → F} {y'' : O → I → F}
    {Adm : O → Set F[X]} {Rel : St → Table B (W × I) H → Prop}
    (s : ∀ st, SoundAll lv.ℒ (Rel st) (π st) (fun o j => y' o j.1 * y'' o j.2) Adm)
    (read : Cells → lv.Row) {next : Late St W O F Ch Dom → Proto (Outcome St' Cells)}
    (h : ∀ p, (next p).Doomed fun _ f => lv.Valid y' y'' Adm p (read f)) :
    (lv.over π y' read next).Doomed Rel :=
  compose_doomed ((joint_level lv s).mono fun _ hp _ hf => ⟨_, rfl, hp _ hf⟩) h

theorem two_levels [Fintype F] {W' Ch' Q' A' Γ' T' : Type} [Fintype W'] [Fintype Ch'] [Fintype Q']
    [Fintype A'] [Fintype Γ'] [Fintype T'] {Dom' : Finset B} {H' H'' a b : ℕ}
    (lv : PadRow F I W Ch Dom H) (lv' : PadRow F (Fin b → Bool) W' Ch' Dom' H')
    {π : St → Proto O} {y' : O → W → F} {y'' : O → I → F} {Adm : O → Set F[X]}
    {Rel : St → Table B (W × I) H → Prop}
    (s : ∀ st, SoundAll lv.ℒ (Rel st) (π st) (fun o j => y' o j.1 * y'' o j.2) Adm)
    (read : Table B (W' × (Fin b → Bool)) H' → lv.Row) (row : W' → Fin a → Bool)
    {η εq εm εq' εm' : ℝ≥0} {pin : Ξ → Table B (W' × (Fin b → Bool)) H' → Y} (hp : KeepsRank B pin 1 η)
    {pts : Q → Set Dom} (hq : LastRound pts (lv.As - 1) εq) {cf : Γ → A → F} (hm : Merges cf εm)
    (w : Late St W O F Ch Dom → Ξ → Y → Q → A → (Fin (a + b) → Bool) → Dual F F[X])
    (tm : Late St W O F Ch Dom → Ξ → Y → Q → A → T → Term F (a + b))
    (v : Late St W O F Ch Dom → Ξ → Y → Q → A → F)
    (e : ∀ p ξ υ q f, Meets (fun j => Fin.append (row j.1) j.2) (w p ξ υ q) (tm p ξ υ q) (v p ξ υ q) f →
      (lv.eqs y'' Adm p (read f) ∧ ∀ x ∈ pts q, lv.pass y' p (read f) x) ∧ pin ξ f = υ)
    (read' : Table B J H'' → lv'.Row) (idx : J → Fin n → Bool)
    {pts' : Q' → Set Dom'} (hq' : LastRound pts' (lv'.As - 1) εq') {cf' : Γ' → A' → F}
    (hm' : Merges cf' εm') :
    let O' := (Fin (a + b) → F) × Dual F F[X] × F
    let y₁ := fun (o : O') i => eqw (fun i => o.1 (Fin.castAdd b i)) (row i)
    let y₂ := fun (o : O') => eqw fun i => o.1 (Fin.natAdd a i)
    let P := Late St W O F Ch Dom × Late Unit W' O' F Ch' Dom'
    ∀ (w' : P → Q' → A' → (Fin n → Bool) → Dual F F[X]) (tm' : P → Q' → A' → T' → Term F n)
      (v' : P → Q' → A' → F),
      (∀ p q f, Meets idx (w' p q) (tm' p q) (v' p q) f →
        lv'.eqs y₂ (fun o => {h | o.2.1 h = o.2.2}) p.2 (read' f) ∧
          ∀ x ∈ pts' q, lv'.pass y₁ p.2 (read' f) x) →
      (lv.over π y' read fun p =>
        lv'.over (fun _ => earlyDown lv'.ℒ η εq εm cf (w p) (tm p) (v p)) y₁ read' fun p' =>
          clearRounds B H'' idx
            (handDownDeferred εq' εm' cf' (w' (p, p')) (tm' (p, p')) (v' (p, p')))).Doomed Rel := by
  intro O' y₁ y₂ P w' tm' v' e'
  refine pad_over lv s read fun p => pad_over lv' (y'' := y₂) (Adm := fun o => {h | o.2.1 h = o.2.2})
    (fun _ => ?_) read' fun p' => clear_terms hq' hm' _ _ idx _ _ _ (e' (p, p'))
  have := all_of_early (ℒ := lv'.ℒ) hp hq hm _ _ _ (w p) (tm p) (v p) (e p)
  simp only [eqw_append] at this
  exact this

end SeedParamCount
