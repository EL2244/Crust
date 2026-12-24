import Vrf.Core.Proof.Logs
import Vrf.Core.Proof.Lifts
/-! # Pseudorandomness gives unpredictability -/
noncomputable section
namespace Vrf.Core.Proof
open Classical Common Vrf.Core.System
open scoped ENNReal
variable {Q τ : Type} {R : Q → Type} {S : System Q R} (μ : S.Entry → PMF S.Out)

def ch (S : System Q R) : (x : Q ⊕ S.Ask) → S.Log → Prog _ S.Tests (Two R S.Reply x × S.Log) := (S.checks 0).host
def probe (l : S.Log) (g : S.Entry × S.Out) : Prog _ S.Tests Prop := if Fresh l g.1 then (· = some g.2) <$> call (R := S.Tests) (.inr (.inr g.1))
  else (fun _ => False) <$> call (R := S.Tests) (.inr (.inl (.output g.1)))
theorem anyOf_cons {α : Type} (a : α) (l : List α) (f : α → Prog Q R Prop) :
    anyOf (a :: l) f = f a >>= fun u => anyOf l f >>= fun w => pure (u ∨ w) := rfl
theorem checks_run (n b) (A) : (S.test μ b).run ((S.checks n).run A) () = S.start >>= fun y => (A y.1).serve S.host (y.1, y.2, []) >>= fun r =>
    (anyOf (r.1.take n) (probe r.2.2.2)).serve (S.tested μ b) (r.2, ∅, fun _ => none) >>= fun w =>
      pure (w.1 ∧ ∀ e ∈ w.2.2.1, Fresh w.2.1.2.2 e) := by
  rw [run_run]
  refine (bind_map_left _ _ _).trans (bind_congr fun y => ?_)
  refine abs_bind (fun s : S.State => (s.2.2, s, ((∅, fun _ => none) : S.Drawn))) S.host (nest (ch S) (S.tested μ b)) (fun x s => ?_)
    (A y.1) (y.1, y.2, []) _
  rcases x with x | c
  · rfl
  · cases c <;> simp only [tested, host, note, nest, ch, checks, serve_map, serve_call, Functor.map_map]
theorem probe_real (l : S.Log) (g : List (S.Entry × S.Out)) (post : Prop → Prop) (s : S.State × S.Drawn)
    (h : ∀ e, Fresh l e → Fresh s.1.2.2 e) (hC : ∀ e ∈ s.2.1, Fresh l e) :
    ((anyOf g (probe l)).serve (S.tested μ true) s >>= fun w => pure (post w.1 ∧ ∀ e ∈ w.2.2.1, Fresh w.2.1.2.2 e)) =
      post <$> anyOf g fun g => (fun y => Fresh l g.1 ∧ y = some g.2) <$> S.output s.1.1 g.1 s.1.2.1 := by
  induction g generalizing post s with
  | nil => exact congrArg Prog.ret (propext ⟨And.left, fun p => ⟨p, fun e m => h e (hC e m)⟩⟩)
  | cons x g ih =>
    by_cases f : Fresh l x.1
    · simp only [anyOf_cons, probe, if_pos f, serve_seq, serve_map, serve_call, tested, true_or, if_true, LawfulMonad.bind_assoc,
        bind_map_left, pure_bind, serve_pure, _root_.map_bind, map_pure, f, true_and]
      refine bind_congr fun y => (ih (fun w => post (y = some x.2 ∨ w)) (s.1, insert x.1 s.2.1, s.2.2) h fun e m => ?_).trans ?_
      · exact m.elim (· ▸ f) (hC e)
      · rw [← bind_pure_comp]
    · simp only [anyOf_cons, probe, if_false, serve_seq, serve_map, serve_call, tested, host, LawfulMonad.bind_assoc,
        bind_map_left, pure_bind, serve_pure, _root_.map_bind, map_pure, f, false_and]
      refine bind_congr fun y => (ih (fun w => post (False ∨ w)) ((s.1.1, s.1.2.1, ⟨.output x.1, y⟩ :: s.1.2.2), s.2)
        (fun e q => fresh_output.2 ⟨h e q, fun z => f (z ▸ q)⟩) hC).trans ?_
      rw [← bind_pure_comp]
/-- The chance left to a guess. -/
def pot (ε : ℝ≥0∞) (U : S.Entry → Option S.Out) (g : S.Entry × S.Out) : ℝ≥0∞ := (U g.1).elim ε fun u => ind (u = g.2)
theorem mean_list {α β : Type} (p : PMF α) (l : List β) (f : α → β → ℝ≥0∞) :
    mean p (fun a => (l.map (f a)).sum) = (l.map fun b => mean p fun a => f a b).sum := by
  induction l with
  | nil => simp
  | cons b l ih => simp [mean_add, ih]
theorem cell_pot {ε : ℝ≥0∞} (hμ : ∀ e y, μ e y ≤ ε) (U : S.Entry → Option S.Out) (e) (x : S.Entry × S.Out) :
    mean (cell (μ e) (U e)) (fun u => pot ε (Function.update U e (some u)) x) ≤ pot ε U x := by
  by_cases q : x.1 = e
  · subst q
    simp only [pot, Function.update_self, Option.elim, cell]
    cases U x.1
    · exact (mean_ind_eq _ _).le.trans (hμ _ _)
    · simp
  · simp [pot, q]
theorem probe_ideal {ε : ℝ≥0∞} (hμ : ∀ e y, μ e y ≤ ε) (G : (x : Q) → τ → PMF (R x × τ)) (l : S.Log) (g : List (S.Entry × S.Out))
    (s : S.State × S.Drawn) (t : τ) :
    mean (lawWith G ((anyOf g (probe l)).serve (S.tested μ false) s) t) (fun w => ind w.1.1) ≤ (g.map (pot ε s.2.2)).sum := by
  induction g generalizing s t with
  | nil => simp [anyOf]
  | cons x g ih =>
    have step (u : Prop) (s t) : mean (lawWith G ((anyOf g (probe l)).serve (S.tested μ false) s) t) (fun w => ind (u ∨ w.1.1)) ≤
        ind u + (g.map (pot ε s.2.2)).sum :=
      (mean_mono _ fun w _ => ind_or_le _ _).trans (by rw [mean_add, mean_const]; exact add_le_add le_rfl (ih s t))
    by_cases f : Fresh l x.1
    · simp only [anyOf_cons, probe, if_pos f, serve_seq, serve_map, serve_call, tested, serve_pure, mean_lawWith_seq, mean_lawWith_map,
        mean_lawWith_pure, List.map_cons, List.sum_cons]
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
    · simp only [anyOf_cons, probe, if_neg f, serve_seq, serve_map, serve_call, tested, host, serve_pure, mean_lawWith_seq,
        mean_lawWith_map, mean_lawWith_pure, List.map_cons, List.sum_cons]
      exact mean_le _ fun y _ => (step _ _ _).trans (add_le_add (by simp) le_rfl)
theorem ch_calls (m : Q ⊕ S.Ask ⊕ S.Entry → Bool) (x s) : Law.Calls m (ch S x s) (m (Sum.map id .inl x)).toNat := by
  cases x <;> exact calls_map_call _ _ le_rfl
theorem probe_calls (m : Q ⊕ S.Ask ⊕ S.Entry → Bool) {k} (l g) (h : ∀ e, (m (.inr (.inr e))).toNat ≤ k ∧ (m (.inr (.inl (.output e)))).toNat ≤ k) :
    Law.Calls m (probe l g) k := Hop.calls_ite (calls_map_call _ _ (h _).1) (calls_map_call _ _ (h _).2)
theorem ch_lifted (n) {o : Q ⊕ S.Ask → Bool} {a : Q ⊕ S.Ask ⊕ S.Entry → Bool} (e : ∀ x, o x = a (Sum.map id .inl x))
    (m : ∀ x, o x → S.mark x) (z : ∀ e, a (.inr (.inr e)) = false ∧ a (.inr (.inl (.output e))) = false) (A) :
    Lifted (S.checks n) o a 0 A := by
  refine lifted_free (c := S.checks n) (fun x s h => ?_) (fun _ => trivial)
    (fun x s h => calls_mono (ch_calls a x s) (by simpa [← e] using h))
    (fun r s => calls_anyOf (k := 0) _ fun g => probe_calls _ s g fun e => by simp [z e]) A
  have := m x h
  rcases x with x | _ | _ | p
  exacts [⟨call (R := S.Tests) (.inl x), plain_call ((e _).symm.trans h) le_rfl, rfl⟩, (nomatch this), (nomatch this),
    ⟨call (R := S.Tests) (.inr (.inl (.peek p))), plain_call ((e _).symm.trans h) le_rfl, rfl⟩]
theorem hiddenIsUnpredictable : Laws.HiddenIsUnpredictable := by
  refine fun Q R S n => ⟨fun μ ε E A h0 hμ => ?_, relays_of fun m _ => ⟨fun _ => trivial, ch_calls m, fun r s =>
    calls_mono (calls_anyOf _ fun g => probe_calls m s g fun _ => ⟨Bool.toNat_le _, Bool.toNat_le _⟩) (by simp)⟩, fun A =>
    ⟨ch_lifted n (by rintro (_ | _ | _ | _) <;> rfl) (fun _ => id) (fun _ => ⟨rfl, rfl⟩) A,
      ch_lifted n (by rintro (_ | _) <;> rfl) (by rintro (_ | _) h; exacts [rfl, (nomatch h)]) (fun _ => ⟨rfl, rfl⟩) A⟩⟩
  have real : (S.test μ true).run ((S.checks n).run A) () = (S.game (S.predicts n)).run A () := by
    rw [checks_run]
    refine .symm ((bind_map_left _ _ _).trans (bind_congr fun y => bind_congr fun r => .symm ?_))
    exact (probe_real μ _ _ id (r.2, ∅, fun _ => none) (fun _ => id) nofun).trans (id_map _)
  have ideal : E.Pr ((S.test μ false).run ((S.checks n).run A) ()) ≤ n * ε := by
    refine E.pr_le_ofReal (by positivity) ?_
    rw [checks_run, Env.law_true]
    simp only [mean_lawWith_seq, mean_lawWith_pure]
    refine mean_le _ fun s _ => mean_le _ fun y _ => mean_le _ fun r _ => ?_
    refine ((mean_mono _ fun w _ => ind_mono And.left).trans (probe_ideal μ (ε := .ofReal ε)
      (fun e y => (ENNReal.le_ofReal_iff_toReal_le (PMF.apply_ne_top _ _) h0).2 (hμ e y)) _ _ _ _ _)).trans ?_
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg n), ENNReal.ofReal_natCast]
    refine (List.sum_le_card_nsmul _ (.ofReal ε) fun x hx => ?_).trans ?_
    · obtain ⟨_, -, rfl⟩ := List.mem_map.1 hx; rfl
    · rw [nsmul_eq_mul]; gcongr; simp
  rw [pseudorandom, real, chance]; linarith
end Vrf.Core.Proof
