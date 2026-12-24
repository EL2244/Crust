import Vrf.Combiner.Proof.Fixed
/-! # A guess at the pair is a guess at each half -/
noncomputable section
namespace Vrf.Combiner
open Classical Vrf.Core Vrf.Core.Proof Function System
open Common hiding right
open Quantum (Tabled Code)
open scoped ENNReal
variable {Q X α : Type} {R : Q → Type} {S T : Scheme Q R} {N : Naming S.toVerifier T.toVerifier X} {n : ℕ}

theorem twin_some {α β : Type} {y : Option α} {g : Option β} {v} (h : twin y g = some v) : y = some v.1 ∧ g = some v.2 := by
  cases y <;> cases g <;> cases h; exact ⟨rfl, rfl⟩
theorem toFirst_le (s : Total S) (t : Total T) {E} (hE : Tabled E fun _ => true) (B) : (owners (pair N) n).guessing.chance E (foretells _) B ≤
    (owners S n).guessing.chance E (foretells _) ((toFirst N n).run B) := pr_le hE fun g => Le.imp <| by
  let V (K : Fin n → S.PK × T.PK) (a : Fin n → S.SK) (b : Fin n → T.SK) (e : Fin n × X) :=
    twin (Hop.eval g (S.eval (K e.1).1 (a e.1) (N.a (N.id (K e.1), e.2)))) (Hop.eval g (T.eval (K e.1).2 (b e.1) (N.b (N.id (K e.1), e.2))))
  let Rel (s : (owners (pair N) n).guessing.State) (u : ((Fin n → S.PK × T.PK) × (Fin n → T.SK × T.SK)) × (owners S n).guessing.State) : Prop :=
    s.1 = u.1.1 ∧ u.2.1 = (fun i => (u.1.1 i).1) ∧ s.2.1 = (fun i => (((u.2.2.1 i).1, (u.1.2 i).1), (u.2.2.1 i).2, (u.1.2 i).2)) ∧
    Calm s.2.2 ∧ Calm u.2.2.2 ∧ (∀ i x, used u.2.2.2 (i, N.a (N.id (u.1.1 i), x)) → used s.2.2 (i, x)) ∧
    (Won (V s.1 (fun i => (u.2.2.1 i).1) fun i => (u.1.2 i).1) s.2.2 →
      Won (fun e => Hop.eval g (S.eval (u.1.1 e.1).1 (u.2.2.1 e.1).1 e.2)) u.2.2.2)
  have inj : ∀ {K : Fin n → S.PK × T.PK} {i j x y}, (i, N.a (N.id (K i), x)) = (j, N.a (N.id (K j), y)) → (i, x) = (j, y) := fun h =>
    Prod.ext (congrArg (·.1) h) (congrArg (·.2) (N.a.injective (congrArg (·.2) h)))
  rw [run_run]
  simp only [Code.run, game, toFirst, fx_bind, fx_map, PMF.bind_map, fx_each, Function.comp_def, Common.serve_map]
  simp only [serve_left, serve_pure, fx_bind, fx_pure, fx_map, fx_each, PMF.bind_map, PMF.pure_bind, Function.comp_def]
  rw [Common.Ladder.each_bind, PMF.bind_bind]
  refine Le.draw _ fun k _ => ?_
  refine Le.bind (Le.each (Rel := fun i (a : (pair N).PK × (pair N).SK) (b : T.PK × T.SK) => a = (((k i).1, b.1), (k i).2, b.2))
    fun i => PMF.bind_pure (fixed g T.keygen) ▸ ?_) fun a b e => ?_
  · rw [PMF.bind_bind]; exact Le.draw _ fun a _ => by rw [PMF.pure_bind]; exact Le.pure rfl
  obtain rfl := funext e
  refine (Le.serve g (Rel := Rel) ?_ _ ⟨rfl, rfl, rfl, calm_nil, calm_nil, by simp [used], id⟩).bind fun r r' ⟨_, h⟩ => ?_
  · rintro c ⟨pk, σ, l⟩ ⟨⟨K, τ⟩, Y, σ₀, l₀⟩ ⟨h1, h2, h3, c1, c0, hu, hw⟩
    dsimp only at h1 h2 h3 c1 c0 hu hw; subst pk σ Y
    rcases c with z | e | ((⟨i, x, a⟩ | i) | e) | p
    · exact Le.pure ⟨rfl, rfl, rfl, rfl, c1, c0, hu, hw⟩
    · simp only [nest, host, serve_seq, serve_left, serve_pure, fx_map, fx_bind, fx_pure]
      erw [serve_right]
      simp only [host, fx_map, Hop.fixed_eval _ (s ..).1, Hop.fixed_eval _ (t ..).1, PMF.pure_map, PMF.pure_bind]
      exact Le.pure ⟨rfl, rfl, rfl, rfl, c1.cons nofun, c0.cons nofun, fun i x h => used_output.2 ((used_output.1 h).imp inj (hu i x)), hw⟩
    · simp only [nest, host, serve_seq, serve_left, serve_pure, fx_map, fx_bind, fx_pure]
      erw [serve_right]
      simp only [host, fx_map, PMF.map_bind, PMF.bind_map, PMF.pure_map, Function.comp_def]
      refine Le.draw _ fun p _ => Le.draw _ fun r _ => Le.pure ⟨rfl, rfl, rfl, funext fun j => ?_, c1.cons nofun, c0.cons nofun,
        fun j y h => used_prove.2 ((used_prove.1 h).imp inj (hu j y)), by simp only [first_keeps]; exact hw⟩
      by_cases e : j = i
      · subst e; simp
      · simp [update_of_ne e]
    · exact Le.pure ⟨rfl, rfl, rfl, rfl, c1.cons fun _ _ e => by cases e; rfl, c0, fun j y h => used_corrupt.2 (hu j y h), hw⟩
    · exact Le.pure ⟨rfl, rfl, rfl, rfl, c1.cons nofun, c0.cons nofun, fun j y h => used_guess.2 (hu j y (used_guess.1 h)),
        Or.imp (fun ⟨a, b⟩ => ⟨fun u => a (hu _ _ u), (twin_some b).1⟩) hw⟩
    · exact p.elim
  · obtain ⟨h1, h2, h3, c1, c0, -, hw⟩ := h
    rw [fx_foretells g _ _ (fun e => ?_) c1, fx_foretells g _ _ (fun e => ?_) c0]
    · exact Le.pure hw
    · rw [h2]; exact Hop.fixed_eval _ (s ..).1
    · simp only [h3, fx_bind, Hop.fixed_eval _ (s ..).1, Hop.fixed_eval _ (t ..).1, PMF.pure_bind, fx_pure]; rfl
theorem toSecond_le (s : Total S) (t : Total T) {E} (hE : Tabled E fun _ => true) (B) : (owners (pair N) n).guessing.chance E (foretells _) B ≤
    (owners T n).guessing.chance E (foretells _) ((toSecond N n).run B) := pr_le hE fun g => Le.imp <| by
  let V (K : Fin n → S.PK × T.PK) (a : Fin n → S.SK) (b : Fin n → T.SK) (e : Fin n × X) :=
    twin (Hop.eval g (S.eval (K e.1).1 (a e.1) (N.a (N.id (K e.1), e.2)))) (Hop.eval g (T.eval (K e.1).2 (b e.1) (N.b (N.id (K e.1), e.2))))
  let Rel (s : (owners (pair N) n).guessing.State) (u : ((Fin n → S.PK × T.PK) × (Fin n → S.SK × S.SK)) × (owners T n).guessing.State) : Prop :=
    s.1 = u.1.1 ∧ u.2.1 = (fun i => (u.1.1 i).2) ∧ s.2.1 = (fun i => (((u.1.2 i).1, (u.2.2.1 i).1), (u.1.2 i).2, (u.2.2.1 i).2)) ∧
    Calm s.2.2 ∧ Calm u.2.2.2 ∧ (∀ i x, used u.2.2.2 (i, N.b (N.id (u.1.1 i), x)) → used s.2.2 (i, x)) ∧
    (Won (V s.1 (fun i => (u.1.2 i).1) fun i => (u.2.2.1 i).1) s.2.2 →
      Won (fun e => Hop.eval g (T.eval (u.1.1 e.1).2 (u.2.2.1 e.1).1 e.2)) u.2.2.2)
  have inj : ∀ {K : Fin n → S.PK × T.PK} {i j x y}, (i, N.b (N.id (K i), x)) = (j, N.b (N.id (K j), y)) → (i, x) = (j, y) := fun h =>
    Prod.ext (congrArg (·.1) h) (congrArg (·.2) (N.b.injective (congrArg (·.2) h)))
  rw [run_run]
  simp only [Code.run, game, toSecond, fx_bind, fx_map, PMF.bind_map, fx_each, Function.comp_def, Common.serve_map]
  simp only [serve_left, serve_pure, fx_bind, fx_pure, fx_map, fx_each, PMF.bind_map, PMF.pure_bind, Function.comp_def]
  conv_lhs => enter [1, 2, i]; rw [PMF.bind_comm]
  rw [Common.Ladder.each_bind, PMF.bind_bind]
  refine Le.draw _ fun k _ => ?_
  refine Le.bind (Le.each (Rel := fun i (a : (pair N).PK × (pair N).SK) (b : S.PK × S.SK) => a = ((b.1, (k i).1), b.2, (k i).2))
    fun i => PMF.bind_pure (fixed g S.keygen) ▸ ?_) fun a b e => ?_
  · rw [PMF.bind_bind]; exact Le.draw _ fun a _ => by rw [PMF.pure_bind]; exact Le.pure rfl
  obtain rfl := funext e
  refine (Le.serve g (Rel := Rel) ?_ _ ⟨rfl, rfl, rfl, calm_nil, calm_nil, by simp [used], id⟩).bind fun r r' ⟨_, h⟩ => ?_
  · rintro c ⟨pk, σ, l⟩ ⟨⟨K, τ⟩, Y, σ₀, l₀⟩ ⟨h1, h2, h3, c1, c0, hu, hw⟩
    dsimp only at h1 h2 h3 c1 c0 hu hw; subst pk σ Y
    rcases c with z | e | ((⟨i, x, a⟩ | i) | e) | p
    · exact Le.pure ⟨rfl, rfl, rfl, rfl, c1, c0, hu, hw⟩
    · simp only [nest, host, serve_seq, serve_left, serve_pure, fx_map, fx_bind, fx_pure, Hop.fixed_eval _ (s ..).1, PMF.pure_map, PMF.pure_bind]
      erw [serve_right]
      simp only [host, fx_map, Hop.fixed_eval _ (t ..).1, PMF.pure_map, PMF.pure_bind]
      exact Le.pure ⟨rfl, rfl, rfl, rfl, c1.cons nofun, c0.cons nofun, fun i x h => used_output.2 ((used_output.1 h).imp inj (hu i x)), hw⟩
    · simp only [nest, host, serve_seq, serve_left, serve_pure, fx_map, fx_bind, fx_pure, PMF.map_bind, PMF.bind_map, PMF.pure_map, Function.comp_def]
      refine Le.draw _ fun p _ => ?_
      erw [serve_right]
      simp only [host, fx_map, PMF.bind_map, Function.comp_def]
      refine Le.draw _ fun r _ => Le.pure ⟨rfl, rfl, rfl, funext fun j => ?_, c1.cons nofun, c0.cons nofun,
        fun j y h => used_prove.2 ((used_prove.1 h).imp inj (hu j y)), by simp only [first_keeps]; exact hw⟩
      by_cases e : j = i
      · subst e; simp
      · simp [update_of_ne e]
    · exact Le.pure ⟨rfl, rfl, rfl, rfl, c1.cons fun _ _ e => by cases e; rfl, c0, fun j y h => used_corrupt.2 (hu j y h), hw⟩
    · exact Le.pure ⟨rfl, rfl, rfl, rfl, c1.cons nofun, c0.cons nofun, fun j y h => used_guess.2 (hu j y (used_guess.1 h)),
        Or.imp (fun ⟨a, b⟩ => ⟨fun u => a (hu _ _ u), (twin_some b).2⟩) hw⟩
    · exact p.elim
  · obtain ⟨h1, h2, h3, c1, c0, -, hw⟩ := h
    rw [fx_foretells g _ _ (fun e => ?_) c1, fx_foretells g _ _ (fun e => ?_) c0]
    · exact Le.pure hw
    · rw [h2]; exact Hop.fixed_eval _ (t ..).1
    · simp only [h3, fx_bind, Hop.fixed_eval _ (s ..).1, Hop.fixed_eval _ (t ..).1, PMF.pure_bind, fx_pure]; rfl
end Vrf.Combiner
