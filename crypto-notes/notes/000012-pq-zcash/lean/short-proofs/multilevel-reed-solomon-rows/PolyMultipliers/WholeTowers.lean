import PolyMultipliers.OneRowTest
import PolyMultipliers.NamedLevelList
/-! Towers with any number of levels, and a tower of two one-row levels from end to end. -/
open Polynomial Finset Module
open scoped Classical NNReal
set_option linter.unusedSectionVars false
namespace PolyMultLevels
variable {B F I W Ch St O Q Wit : Type} [Field B] [Field F] [Algebra B F] [Fintype I] [Fintype W]
  [Fintype Ch] [Fintype Q] {Dom : Finset B}

theorem clear_last {Cells : Type} {Θ : ℕ} {εq : ℝ≥0} {pts : Q → Set Dom} (hq : LastRound pts Θ εq)
    (eqs : Cells → Prop) (pass : Cells → Dom → Prop) :
    (clearLast εq pts eqs pass).Doomed fun _ f => eqs f ∧ Θ < #{x | pass f x} := by
  intro f
  by_cases hf : eqs f ∧ Θ < #{x | pass f x}
  · exact Or.inl ⟨(), f, hf, fun q => ⟨rfl, rfl⟩⟩
  refine Or.inr ?_
  by_cases h0 : eqs f
  · refine le_trans ?_ (hq {x | pass f x} (not_lt.1 fun hc => hf ⟨h0, hc⟩))
    apply Pr_mono
    exact fun q h x hx => mem_filter.2 ⟨mem_univ _, (not_not.1 h).2 x hx⟩
  · exact (Pr_false fun q h => h0 (not_not.1 h).1).trans_le εq.2

theorem tower_doomed {Rel : St → Wit → Prop} {π : Proto (Outcome St Wit)} (h : Tower Rel π) :
    π.Doomed Rel := by
  induction h with
  | last eqs pass hq => exact clear_last hq eqs pass
  | step h _ ih => exact compose_doomed h ih

variable [FiniteDimensional B F] {H : ℕ}

lemma OneRow.real (lv : OneRow F I W Ch Dom H) {ζ : F} (hζ : ζ ∈ lv.Z) (y' : W → F) (y'' : I → F) :
    Realises lv.σ ζ (fun j => y' j.1 * y'' j.2) (finrank B F * lv.μ + lv.t)
      (fun p => ∑ u, y'' u * aeval ζ (lv.σ.cmp p u)) fun i => aeval lv.σ.sg (rep B ζ (y' i)) :=
  have h := realises_product lv.σ (lv.hZ ζ hζ).1 y' y''
  ⟨h.add, h.semi, fun i => (h.deg i).trans
    ((Nat.mul_le_mul_right _ (Nat.sub_le _ _)).trans (Nat.le_add_right _ _)), h.weight⟩

theorem row_level (lv : OneRow F I W Ch Dom H) {π : St → Proto O} {y' : O → W → F} {y'' : O → I → F}
    {Adm : O → Set F[X]} {Rel : St → Table B (W × I) H → Prop}
    (s1 : ∀ st, S1 (Rel st) (π st) (fun o j => y' o j.1 * y'' o j.2) Adm) :
    (lv.run π).RBR fun p => ∀ G, lv.eqs y'' Adm p G ∧ lv.As - 1 < #{x | lv.pass y' p G x} →
      Rel p.st (lv.solve y' p G) := by
  refine (row_sound lv.σ lv.hz lv.hd lv.hA lv.hℒ lv.hC (fun ζ h => (lv.hZ ζ h).2) s1
    (fun o ζ h => lv.real h (y' o) (y'' o)) lv.pr lv.hε).mono fun p hp G ⟨a, b⟩ => ?_
  have hp := hp G (mem_degreeLT.1 G.2) a.1.2 a.2
  have eS : passing univ p.U (fun i => aeval lv.σ.sg (rep B p.ζ (y' p.out i)) +
      aeval lv.σ.sg (minpoly B p.ζ) * lv.z p.χ i) G = ({x | lv.pass y' p G x} : Finset Dom) := by
    ext x; rw [passing, mem_filter, mem_filter]; rfl
  dsimp only at hp
  rw [eS] at hp
  obtain ⟨⟨D, P, c⟩, e⟩ := hp (by omega)
  have hF := lv.sol.spec (fun i _ x => ev (aeval lv.σ.sg (minpoly B p.ζ)) x * p.U i x) _
    ⟨D, fun i => ⟨fun _ => P i, c.ne, c.degD, fun _ => c.degP i, fun _ => c.eq i⟩⟩
  have := e _ (fun i => lv.sol.P _ _ (i, ())) ⟨hF.ne, hF.degD, fun i => hF.degP (i, ()),
    fun i => hF.eq (i, ())⟩
  convert this using 1
  funext j
  rw [OneRow.solve, Solver.fracs, div_div, mul_comm (rat _)]
  simp only [rat, map_mul]

lemma eqw_append {a b : ℕ} (ξ : Fin (a + b) → F) (u : Fin a → Bool) (v : Fin b → Bool) :
    eqw ξ (Fin.append u v) = eqw (fun i => ξ (Fin.castAdd b i)) u * eqw (fun i => ξ (Fin.natAdd a i)) v := by
  simp [eqw, Fin.prod_univ_add]

theorem row_equations (lv : OneRow F I W Ch Dom H) (y' : O → W → F) (y'' : O → I → F)
    (Adm : O → Set F[X]) {J : Type} [Fintype J] {H' l n t : ℕ} (hl : 1 + t ≤ 2 ^ l)
    {idx : J → Fin n → Bool} (hi : idx.Injective) (read : Table B J H' →ₗ[B] lv.Row)
    (p : Late St W O F Ch Dom) (x : Fin t → Dom) :
    ∃ (w : (Fin l → Bool) → (Fin n → Bool) → Dual F F[X]) (v : (Fin l → Bool) → F), ∀ f,
      (∀ c, ∑ j, w c (idx j) ((f j : B[X]).map (algebraMap B F)) = v c) ↔
        lv.eqs y'' Adm p (read f) ∧ ∀ i, lv.pass y' p (read f) (x i) := by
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
  choose w hw using fun o => linear_form hi (ℓ o ∘ₗ read)
  obtain ⟨ι⟩ := Function.Embedding.nonempty_of_card_le (α := Option (Fin t)) (β := Fin l → Bool)
    (by simpa [add_comm] using hl)
  refine ⟨fun a => w (Function.invFun ι a), fun a => c (Function.invFun ι a), fun f => ?_⟩
  simp only [← hw, LinearMap.comp_apply, hℓ]
  exact ((Function.invFun_surjective ι.injective).forall (p := fun o => o.elim
    (lv.eqs y'' Adm p (read f)) fun i => lv.pass y' p (read f) (x i))).symm.trans Option.forall

theorem read_exists {J : Type} [Fintype J] {N : ℕ} (h : N ≤ Fintype.card J * H) :
    ∃ read : Table B J H →ₗ[B] degreeLT B N, Function.Surjective read := by
  obtain ⟨g, hg⟩ := (finrank_le_iff_exists_linearMap (R := B) (M := degreeLT B N)
    (M' := Table B J H)).1 (by
      simpa [finrank_pi_fintype, finrank_eq_card_basis (degreeLT.basis B _)] using h)
  obtain ⟨f, hf⟩ := g.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 hg)
  exact ⟨f, fun x => ⟨g x, LinearMap.congr_fun hf x⟩⟩

theorem row_last (lv : OneRow F I W Ch Dom H) {π : St → Proto O} {y' : O → W → F} {y'' : O → I → F}
    {Adm : O → Set F[X]} {Rel : St → Table B (W × I) H → Prop}
    (s1 : ∀ st, S1 (Rel st) (π st) (fun o j => y' o j.1 * y'' o j.2) Adm) {εq : ℝ≥0}
    {pts : Q → Set Dom} (hq : LastRound pts (lv.As - 1) εq) :
    Tower Rel ((lv.run π).onTop (·.st) (fun p G => some (lv.solve y' p G)) fun p =>
      clearLast εq pts (lv.eqs y'' Adm p) (lv.pass y' p)) :=
  .step ((row_level lv s1).mono fun _ hp G hG => ⟨_, rfl, hp G hG⟩) fun _ => .last _ _ hq

theorem row_on_top [Fintype F] {St' : Type} {H' a b l t : ℕ} (lv : OneRow F I W Ch Dom H)
    (y' : O → W → F) (y'' : O → I → F) (Adm : O → Set F[X])
    (read : Table B ((Fin a → Bool) × (Fin b → Bool)) H' →ₗ[B] lv.Row) (hl : 1 + t ≤ 2 ^ l)
    {εq : ℝ≥0} {pts : Q → Fin t → Dom} (hq : LastRound (fun q => Set.range (pts q)) (lv.As - 1) εq)
    {next : Proto ((Fin (a + b) → F) × Dual F F[X] × F) →
      Proto (Outcome St' (Table B ((Fin a → Bool) × (Fin b → Bool)) H'))}
    (h : ∀ π' Rel', S1 Rel' π' (fun o j => eqw (fun i => o.1 (Fin.castAdd b i)) j.1 *
      eqw (fun i => o.1 (Fin.natAdd a i)) j.2) (fun o => {h | o.2.1 h = o.2.2}) →
      Tower (fun _ => Rel') (next π')) :
    ∃ (w : Late St W O F Ch Dom → Q → (Fin l → Bool) → (Fin (a + b) → Bool) → Dual F F[X])
      (v : Late St W O F Ch Dom → Q → (Fin l → Bool) → F),
      (∀ p q f, (∀ c, ∑ j, w p q c (Fin.append j.1 j.2) ((f j : B[X]).map (algebraMap B F)) = v p q c) ↔
        lv.eqs y'' Adm p (read f) ∧ ∀ i, lv.pass y' p (read f) (pts q i)) ∧
      ∀ (π : St → Proto O) (Rel : St → Table B (W × I) H → Prop),
        (∀ st, S1 (Rel st) (π st) (fun o j => y' o j.1 * y'' o j.2) Adm) →
        Tower Rel ((lv.run π).onTop (·.st) (fun p f => some (lv.solve y' p (read f))) fun p =>
          next (handDown εq (w p) (v p))) := by
  have hi : Function.Injective fun j : (Fin a → Bool) × (Fin b → Bool) => Fin.append j.1 j.2 :=
    (Fin.appendEquiv a b).injective
  choose w v e using fun (p : Late St W O F Ch Dom) q => row_equations lv y' y'' Adm hl hi read p (pts q)
  refine ⟨w, v, e, fun π Rel s1 => .step (valid := fun p f => lv.eqs y'' Adm p (read f) ∧
    lv.As - 1 < #{x | lv.pass y' p (read f) x}) ((row_level lv s1).mono fun p hp f hf =>
      ⟨_, rfl, hp _ hf⟩) fun p => h _ _ ?_⟩
  have := next_valid hq (fun f => lv.eqs y'' Adm p (read f)) (fun f => lv.pass y' p (read f))
    (fun j : (Fin a → Bool) × (Fin b → Bool) => Fin.append j.1 j.2) (w p) (v p) fun f q e' =>
      ⟨((e p q f).1 e').1, Set.forall_mem_range.2 ((e p q f).1 e').2⟩
  simpa only [eqw_append] using this

theorem two_rows [Fintype F] {Ch' Q' : Type} [Fintype Ch'] [Fintype Q'] {Dom' : Finset B}
    {H' a b l t : ℕ} (lv : OneRow F I W Ch Dom H)
    (lv' : OneRow F (Fin b → Bool) (Fin a → Bool) Ch' Dom' H') {π : St → Proto O} {y' : O → W → F}
    {y'' : O → I → F} {Adm : O → Set F[X]} {Rel : St → Table B (W × I) H → Prop}
    (s1 : ∀ st, S1 (Rel st) (π st) (fun o j => y' o j.1 * y'' o j.2) Adm)
    (read : Table B ((Fin a → Bool) × (Fin b → Bool)) H' →ₗ[B] lv.Row) (hl : 1 + t ≤ 2 ^ l)
    {εq εq' : ℝ≥0} {pts : Q → Fin t → Dom} (hq : LastRound (fun q => Set.range (pts q)) (lv.As - 1) εq)
    {pts' : Q' → Set Dom'} (hq' : LastRound pts' (lv'.As - 1) εq') :
    let y₁ := fun (o : (Fin (a + b) → F) × Dual F F[X] × F) => eqw fun i => o.1 (Fin.castAdd b i)
    let y₂ := fun (o : (Fin (a + b) → F) × Dual F F[X] × F) => eqw fun i => o.1 (Fin.natAdd a i)
    ∃ (w : Late St W O F Ch Dom → Q → (Fin l → Bool) → (Fin (a + b) → Bool) → Dual F F[X])
      (v : Late St W O F Ch Dom → Q → (Fin l → Bool) → F),
      (∀ p q f, (∀ c, ∑ j, w p q c (Fin.append j.1 j.2) ((f j : B[X]).map (algebraMap B F)) = v p q c) ↔
        lv.eqs y'' Adm p (read f) ∧ ∀ i, lv.pass y' p (read f) (pts q i)) ∧
      Tower Rel ((lv.run π).onTop (·.st) (fun p f => some (lv.solve y' p (read f))) fun p =>
        (lv'.run fun _ : Unit => handDown εq (w p) (v p)).onTop (·.st)
          (fun p' G => some (lv'.solve y₁ p' G)) fun p' =>
          clearLast εq' pts' (lv'.eqs y₂ (fun o => {h | o.2.1 h = o.2.2}) p') (lv'.pass y₁ p')) := by
  intro y₁ y₂
  obtain ⟨w, v, e, h⟩ := row_on_top (St := St) lv y' y'' Adm read hl hq
    (next := fun π' => (lv'.run fun _ : Unit => π').onTop (·.st) (fun p' G => some (lv'.solve y₁ p' G))
      fun p' => clearLast εq' pts' (lv'.eqs y₂ (fun o => {h | o.2.1 h = o.2.2}) p') (lv'.pass y₁ p'))
    fun π' Rel' s => row_last lv' (y' := y₁) (y'' := y₂) (fun _ => s) hq'
  exact ⟨w, v, e, h π Rel s1⟩
end PolyMultLevels
