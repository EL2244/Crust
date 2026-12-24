import Vrf.Hash.Secrecy.Statement.Guess
import Vrf.Hash.Secrecy.Proof.Base
import Vrf.Core.Proof.Delta
import Vrf.Core.Proof.Hidden
/-! # Guesses: the root form of the hiding lemma, and a guess in the ideal game -/
noncomputable section
namespace Vrf.Hash.Secrecy
open Classical Common Function Vrf.Core Vrf.Core.Proof Vrf.Core.System
open scoped ENNReal

section
open Quantum Quantum.Textbook Vrf.Hash.Delay Vrf.Hash.Delay.Family
variable {X ι κ Y α : Type} [Fintype ι] [Fintype Y] [Nonempty Y] {F : Family X ι κ Y} {ε δ₀ δ : ℝ}
/-- Delayed programming, with the chance of equal values outside the square. -/
theorem delays_root (ok : F.Ok ε δ₀) {calm} (hid : F.Hidden calm δ) (p : Program (Call X ι κ) Y α) {q d h : ℕ}
    (E : End ι Y α → Prop) (hE : ∀ r, E r → calm r.2.2) (cnt : Qrom.Counted Call.still Call.asks 1 q d h p) :
    pr (F.real p) E ≤ (2 * √(q * d * δ) + √(h * δ + pr (F.ideal p) E)) ^ 2 + ε := by
  let c := fun w => F.good w ∧ calm w
  have key := (Qrom.hide _ _ _ _ _ (games F c) (.random fun _ => unif Y) p (fun a s => pure (E (a, s))) _ _ 1 q d h δ hid.1
    ((Quantum.Lifting.mixtures.1 _ _ _).2 _) (games_ok F c) (fun P => ?_) cnt).1
  · have ev : (games F c).event (.random fun _ => unif Y) Call.still p = 0 :=
      (pr_watch F c p fun r => r.2.2).trans (by simp [pr])
    rw [ev, add_zero, chance_games, chance_games, mixed_false,
      mixed_on (c' := F.good) p fun r e => by simp [c, hE r e], Nat.cast_one, one_mul] at key
    have a := (abs_sub_le_iff.1 (near ok p E)).1
    have b := pow_le_pow_left₀ (Real.sqrt_nonneg _) key.2.1 2
    rw [Real.sq_sqrt (x := pr ..) ENNReal.toReal_nonneg, add_comm, add_comm (pr ..)] at b
    exact le_trans (by linarith) (add_le_add b le_rfl)
  · have e := pr_watch F c P fun r => Call.still r.1 ∧ Call.asks r.1 ∧ ¬ r.2.2 ∧ hit F c r.2.1 r.1
    refine le_trans (le_of_eq (congrArg _ rfl)) (e.trans_le ?_)
    refine unseen _ _ _ _ F ε δ₀ ok _ P _ δ fun a S w => ?_
    cases a with
    | ask x => exact le_trans (pr_mono _ fun u a => by exact ⟨a.2.2.2.1.1, a.2.2.2.1.2, a.2.2.2.2⟩) (hid.2 S w x)
    | «show» i => simpa [pr] using hid.1
    | tip k => simpa [pr] using hid.1
theorem simulated_root {S : System X fun _ => Y} [Fintype S.Out] [Nonempty S.Out] (Λ : Layout S ι) (C : S.Pub → Prop)
    (ok : Λ.F.Ok ε δ₀) (hid : Λ.F.Hidden (fun v => C (Λ.pub v)) δ) (fit : Λ.Fits) {A : S.Player Prop} {q d h : ℕ}
    (u : Plays Sum.isLeft q d h A) : S.real (.random fun _ => unif Y) (only C A) ≤ (2 * √(q * d * δ) +
      √(h * δ + (Env.random fun _ : X => unif Y).Pr ((Λ.sim.game fun _ => unif S.Out).run (only C A) ()))) ^ 2 + ε := by
  have := delays_root ok hid _ (fun r => C (Λ.pub r.2.2) ∧ r.1) (fun _ a => a.1) (Λ.counted u)
  rw [real_eq ok fit, Delay.ideal_eq ok fit]
  unfold only
  refine le_trans (le_of_eq ?_) (this.trans (le_of_eq ?_))
  · simp only [Family.real, random, on_calm fit C A (h := Λ.F.answer _) fun _ _ => rfl, ← _root_.map_bind, lazy_map, pr_map]
  · simp only [Family.ideal, random, on_calm fit C A (h := Λ.F.delayed _) fun _ _ => rfl, ← _root_.map_bind, lazy_map, pr_map]
end

variable {Q τ α β : Type} {R : Q → Type} {S : System Q R} (μ : S.Entry → PMF S.Out)
/-- Against drawn outputs a list of guesses wins with the chances left to its members, whoever answers the requests. -/
theorem probe_drawn {ε : ℝ≥0∞} (hμ : ∀ e y, μ e y ≤ ε) (G : (x : Q ⊕ S.Ask) → τ → PMF (Two R S.Reply x × τ)) (l : S.Log)
    (g : List (S.Entry × S.Out)) (s : S.Log × S.Drawn) (t : τ) :
    mean (lawWith G ((anyOf g (probe l)).serve (ah μ false) s) t) (fun w => ind w.1.1) ≤ (g.map (pot ε s.2.2)).sum := by
  induction g generalizing s t with
  | nil => simp [anyOf]
  | cons x g ih =>
    have step (u : Prop) (s t) : mean (lawWith G ((anyOf g (probe l)).serve (ah μ false) s) t) (fun w => ind (u ∨ w.1.1)) ≤
        ind u + (g.map (pot ε s.2.2)).sum :=
      (mean_mono _ fun w _ => ind_or_le _ _).trans (by rw [mean_add, mean_const]; exact add_le_add le_rfl (ih s t))
    by_cases f : Fresh l x.1
    · simp only [anyOf_cons, probe, if_pos f, serve_seq, serve_map, serve_call, ah_test, serve_pure, mean_lawWith_seq,
        mean_lawWith_map, mean_lawWith_pure, List.map_cons, List.sum_cons]
      refine mean_le _ fun y _ => ?_
      by_cases n : y.1 = none
      · simp only [n, or_true, if_true, mean_lawWith_pure]
        exact (step _ _ _).trans (add_le_add (by simp) le_rfl)
      · simp only [n, Bool.false_eq_true, or_self, if_false, mean_lawWith_map, lawWith_cell, mean_map]
        refine (mean_mono _ fun u _ => step _ _ _).trans ?_
        rw [mean_add, mean_list]
        refine add_le_add (le_trans (mean_mono _ fun u _ => ?_) (cell_pot μ hμ s.2.2 x.1 x))
          (List.sum_le_sum fun x' _ => cell_pot μ hμ s.2.2 x.1 x')
        simp [pot]
    · simp only [anyOf_cons, probe, if_neg f, serve_seq, serve_map, serve_call, ah_ask, serve_pure, mean_lawWith_seq,
        mean_lawWith_map, mean_lawWith_pure, List.map_cons, List.sum_cons]
      exact mean_le _ fun y _ => (step _ _ _).trans (add_le_add (by simp) le_rfl)
/-- A relay that keeps the log. -/
def logs (x : Q ⊕ S.Ask) (l : S.Log) : Prog _ (Two R S.Reply) (Two R S.Reply x × S.Log) := match x with
  | .inl x => (·, l) <$> call (R := Two R S.Reply) (.inl x)
  | .inr c => (fun r => (r, S.note c r l)) <$> call (R := Two R S.Reply) (.inr c)
theorem drawn_le {ε : ℝ≥0∞} (hμ : ∀ e y, μ e y ≤ ε) (G : (x : Q ⊕ S.Ask) → τ → PMF (Two R S.Reply x × τ)) (n A k t) :
    mean (lawWith G ((S.answers μ false).run ((S.checks n).run A) k) t) (fun w => ind w.1) ≤ n * ε := by
  have : (S.answers μ false).run ((S.checks n).run A) k = (A k).serve logs [] >>= fun r =>
      (anyOf (r.1.take n) (probe r.2)).serve (ah μ false) (r.2, ∅, fun _ => none) >>= fun w =>
        pure (w.1 ∧ ∀ e ∈ w.2.2.1, Fresh w.2.1 e) := by
    rw [run_run]
    refine abs_bind (fun l : S.Log => (l, l, ((∅, fun _ => none) : S.Drawn))) logs (nest (ch S) (ah μ false)) (fun x s => ?_) (A k) [] _
    cases x <;> simp only [logs, nest, ch, checks, ah_inl, ah_ask, serve_map, serve_call, Functor.map_map]
  rw [this]
  simp only [mean_lawWith_seq, mean_lawWith_pure]
  refine mean_le _ fun r _ => ((mean_mono _ fun w _ => ind_mono And.left).trans (probe_drawn μ hμ ..)).trans ?_
  refine (List.sum_le_card_nsmul _ ε fun x hx => ?_).trans ?_
  · obtain ⟨_, -, rfl⟩ := List.mem_map.1 hx; rfl
  · rw [nsmul_eq_mul]; gcongr; simp
/-- In each ideal game n guesses win with chance at most n ε. -/
theorem ideal_le (M : S.Sim) (E : Env Q R) {ε : ℝ} (h0 : 0 ≤ ε) (hμ : ∀ e, Core.Spread (μ e) ε) (C n A) :
    E.Pr ((M.game μ).run (only C ((S.answers μ true).run ((S.checks n).run A))) ()) ≤ n * ε := by
  rw [← answers_only, Core.Proof.ideal_eq, answers_only, Layer.run, pr_aside]
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) (mean_le _ fun s _ => ?_)
  simp only [mean_lawWith_seq, only]
  refine mean_le _ fun y _ => ?_
  rw [mean_lawWith_serve, mean_lawWith_map, ENNReal.ofReal_mul (Nat.cast_nonneg n), ENNReal.ofReal_natCast]
  refine le_trans (mean_mono _ fun w _ => ?_) (drawn_le μ (fun e y =>
    (ENNReal.le_ofReal_iff_toReal_le (PMF.apply_ne_top _ _) h0).2 (hμ e y)) _ n A _ _)
  exact (mean_lawWith_pure ..).trans_le (ind_mono And.right)
theorem keeps_pub (p : Prog _ (Two R S.Reply) α) (k s) (f : S.Pub → α × S.State → Prog Q R β) :
    (p.serve S.host (k, s) >>= fun r => f r.2.1 r) = p.serve S.host (k, s) >>= f k := by
  induction p generalizing s with
  | ret a => rfl
  | draw p c ih => exact congrArg (Prog.draw p) (funext fun b => ih b s)
  | ask x c ih =>
    rcases x with x | e | a | p <;>
      simp only [Prog.serve, ← bind_eq, host, LawfulMonad.bind_assoc, bind_map_left] <;> exact bind_congr fun r => ih _ _
/-- The game on guesses is the real game of the named reductions. -/
theorem chance_real {X : Type} {S : System X fun _ => Node} (μ : S.Entry → PMF S.Out) (E C n A) :
    S.chance E (predictsOn S C n) A = S.real E (only C ((S.answers μ true).run ((S.checks n).run A))) := by
  rw [← answers_only, System.real, ← test_eq, System.chance]
  refine congrArg _ ((bind_map_left _ _ _).trans (.trans (bind_congr fun y => ?_) (bind_map_left _ _ _).symm))
  have a := (run_run (S.checks n) { S.test μ true with first := fun _ : Unit => pure (y.1, (y.1, y.2, []), ∅, fun _ => none) } A ()).trans
    (abs_bind (fun s : S.State => (s.2.2, s, ((∅, fun _ => none) : S.Drawn))) S.host (nest (ch S) (S.tested μ true)) (fun x s => by
      rcases x with x | c
      · rfl
      · cases c <;> simp only [tested, host, note, nest, ch, checks, serve_map, serve_call, Functor.map_map]) (A y.1) (y.1, y.2, []) _)
  have b : (((S.checks n).run A y.1).serve (S.tested μ true) ((y.1, y.2, []), ∅, fun _ => none) >>= fun r =>
      pure (r.1 ∧ ∀ e ∈ r.2.2.1, Fresh r.2.1.2.2 e)) = (A y.1).serve S.host (y.1, y.2, []) >>= fun r => S.predicts n r.1 r.2 :=
    Eq.trans a (bind_congr (x := (A y.1).serve S.host (y.1, y.2, [])) fun r =>
      (probe_real (S := S) μ _ _ id (r.2, ∅, fun _ => none) (fun _ => id) nofun).trans (id_map _))
  refine (keeps_pub (A y.1) y.1 _ fun k r => (C k ∧ ·) <$> S.predicts n r.1 r.2).trans ?_
  rw [← _root_.map_bind, ← b, _root_.map_bind]
  show _ = ((C y.1 ∧ ·) <$> (S.checks n).run A y.1).serve (S.tested μ true) _ >>= _
  rw [serve_map]
  exact .symm ((bind_map_left _ _ _).trans (bind_congr fun r => congrArg pure (propext and_assoc)))
open Quantum Vrf.Hash.Delay
theorem plays_checks (n) {A : S.Player (List (S.Entry × S.Out))} {q d h : ℕ} (u : Plays Sum.isLeft q d h A) :
    Plays Sum.isLeft q d h ((S.checks n).run A) := by
  obtain ⟨B, c, e⟩ := u
  obtain ⟨w, s⟩ := ((hiddenIsUnpredictable Q R S n).2.2 B).2 q d h c
  obtain ⟨m, t⟩ := Lifting.trims _ _ _ _ _ _ _ q d _ True w
  rw [Nat.zero_add] at m t
  exact ⟨_, m, fun i => Prog.Same.trans (Prog.Same.right _ fun y =>
    Prog.Same.left (Prog.Same.serve (e y.1) _ _) _) (Prog.Same.trans (s i) (t i))⟩

variable {X ι : Type} {S : System X fun _ => Node}
theorem predictsOn_true : predictsOn S (fun _ => True) = S.predicts := by
  funext n l s; simp only [predictsOn, true_and]; exact id_map _
theorem unguessedOn_of [Fintype S.Out] [Nonempty S.Out] [Fintype ι] (Λ : Layout S ι) {ε δ₀ δ} (C) (ok : Λ.F.Ok ε δ₀)
    (hid : Λ.F.Hidden (fun v => C (Λ.pub v)) δ) (fit : Λ.Fits) : Unguessed S (predictsOn S C) δ ε := fun A g q d h u => by
  have c : (Fintype.card S.Out : ℝ) = 2 ^ 256 := by rw [← Fintype.card_congr Λ.out]; simp [Node]; norm_num
  rw [chance_real fun _ => unif S.Out]
  refine (simulated_root Λ C ok hid fit (plays_answers deltaHides S _ true (plays_checks g u))).trans ?_
  have := ideal_le (fun _ => unif S.Out) Λ.sim (rom X) (ε := 1 / 2 ^ 256) (by positivity)
    (fun _ _ => by rw [unif_apply, ← c]; simp) C g A
  rw [mul_one_div] at this
  gcongr; exact this
theorem unguessed_of [Fintype S.Out] [Nonempty S.Out] [Fintype ι] (Λ : Layout S ι) {ε δ} (ok : Λ.F.Ok ε δ) (fit : Λ.Fits) :
    Unguessed S S.predicts δ ε :=
  predictsOn_true ▸ unguessedOn_of Λ (fun _ => True) ok ⟨ok.nonneg, fun T w x => by simpa using ok.hidden T w x⟩ fit
theorem oneGuess_of {win} {ε ε' : ℝ} (h : Unguessed S win (1 / 2 ^ 128) ε) (l : ε ≤ ε') : OneGuess S (win 1) ε' := by
  refine ⟨fun A q u => (h A 1 0 0 q ((playsAll ..).1 A q u)).trans ?_, fun A q c u => (h _ 1 q q c ((playsAll ..).2 A q q c u)).trans ?_⟩
  · rw [show 2 * √((0 : ℕ) * (0 : ℕ) * (1 / 2 ^ 128) : ℝ) = 0 by simp, zero_add, Real.sq_sqrt (by positivity)]
    push_cast; linarith
  · rw [show (q : ℝ) * q * (1 / 2 ^ 128) = (q / 2 ^ 64) ^ 2 by ring, Real.sqrt_sq (by positivity)]
    have : √(c * (1 / 2 ^ 128) + (1 : ℕ) / 2 ^ 256 : ℝ) ≤ 2 * c / 2 ^ 64 + 1 / 2 ^ 128 := Real.sqrt_le_iff.2 ⟨by positivity, by
      have : (c : ℝ) ≤ c ^ 2 := by exact_mod_cast Nat.le_self_pow two_ne_zero c
      have : (0 : ℝ) ≤ c := c.cast_nonneg
      push_cast; nlinarith⟩
    refine add_le_add (pow_le_pow_left₀ (by positivity) (by linarith) 2) l
end Vrf.Hash.Secrecy
