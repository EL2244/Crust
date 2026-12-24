import Vrf.Qrom.Proof.Normal.Untested
import Vrf.Qrom.Proof.Normal.Quiz
import Vrf.Qrom.Proof.Normal.Aside
/-! # Tests answered from kept values, and a guess tested by one call -/
noncomputable section
namespace Vrf.Qrom.Normal
open Classical Vrf.Core Function Vrf.Math
open Quantum (Still Mixture Tabled Code)
open Common hiding right
open scoped ENNReal
variable {Q : Type} {R : Q → Type}
section Stored
variable {S : Scheme Q R} {n : ℕ} {asked : Bool} (h : ∀ pk k x, NoDraw (S.eval pk k x)) (g : (x : Q) → R x)
/-- With no corruption an entry opens by a proof for its own input. -/
theorem opened_lasting {l : List (S.Act n × Bool)} (no : ∀ i, (.corrupt i, true) ∉ l) (c) :
    System.Opened (S := S.system (S.lasting n false asked)) l c ↔ ∃ a, (.prove c.1 c.2 a, true) ∈ l := by
  refine ⟨?_, fun ⟨a, m⟩ => ⟨l, List.suffix_refl _, .inr ⟨_, a, m, .inl rfl⟩⟩⟩
  rintro ⟨l', u, ⟨_, v, -⟩ | ⟨x, a, m, rfl | e⟩⟩
  exacts [(no _ ((v.trans u).subset (List.mem_cons_self ..))).elim, ⟨a, u.subset m⟩, e.elim]
/-- The kept values are those of the open entries, and the two logs tell one story. -/
structure Keeps (k s) (l : List (S.Act n × Bool)) (v : List ((Fin n × S.In) × Option S.Out))
    (m : (probed (scheme.valued S (S.lasting n false asked) h) false).Log) (m' : (S.system (S.lasting n false asked)).Log) : Prop where
  (acts : System.acts m = l) (acts' : System.acts m' = l) (no : ∀ i, (.corrupt i, true) ∉ l)
  (kept : ∀ c y, (c, y) ∈ v ↔ given (S := S.system (S.lasting n false asked)) g k c s = y ∧ ∃ a, (.prove c.1 c.2 a, true) ∈ l)
  (asked : ∀ c : Fin n × S.In, (¬ ∃ a, (.prove c.1 c.2 a, true) ∈ l) → ((∀ r, ⟨.output c, r⟩ ∉ m) ↔ ∀ r, ⟨.output c, r⟩ ∉ m'))
theorem stored_eq (defined) (B) (hd : ∀ pk k x, fixed g (Option.isSome <$> S.eval pk k x) = fixed g (defined pk x)) :
    let W := scheme.valued S (S.lasting n false asked) h; let T := S.system (S.lasting n false asked)
    fixed g (((probed W false).game (guesses W false)).run B ()) = fixed g ((T.game (T.predicts 1)).run ((stored S n asked h defined).run B) ()) := by
  intro W T
  refine (first_eq g (d := fixed g T.start) (fun y => (y.1, y.1, (y.2, []), [])) ((fixed_map ..).trans ((congrArg _ (fixed_map ..)).trans (PMF.map_comp ..))) _).trans
    (.trans (congrArg _ (funext fun y => ?_)) (first_eq g (d := fixed g T.start) (fun y => (y.1, y.1, y.2, [])) (fixed_map ..) _).symm)
  refine (fixed_seq ..).trans (.trans ?_ ((congrArg _ (serve_nest ..)).trans (fixed_seq ..)).symm)
  have ev (k : T.Pub) (c : T.Entry) (s : T.σ) : fixed g (T.output k c s) = .pure (given g k c s) := fixed_given W g k c s
  have ev' (k : T.Pub) (c : T.Entry) (s : T.σ) : fixed g (W.val k c s) = .pure (given g k c s) := ev k c s
  have same (k : T.Pub) (c : T.Entry) (s : T.σ) (j r) : given g k c (update s j ((s j).1, r)) = given g k c s := by
    refine congrArg (fun z => Hop.eval g (S.eval (k c.1) z c.2)) ?_
    by_cases e : c.1 = j
    · subst e; simp only [update_self]
    · simp only [update_of_ne e]
  refine run_eq (σ := (probed W false).State) (τ := (T.Pub × List (T.Entry × Option S.Out)) × T.State)
    (fun s u => s.1 = y.1 ∧ u = ((y.1, u.1.2), y.1, s.2.1.1, u.2.2.2) ∧ Keeps h g y.1 s.2.1.1 s.2.1.2 u.1.2 s.2.2 u.2.2.2) ?_ ?_ _
    ⟨rfl, rfl, rfl, rfl, by simp, by simp, by simp⟩
  · rintro c ⟨_, ⟨s, l⟩, m⟩ ⟨⟨_, v⟩, _, _, m'⟩ ⟨rfl, ⟨⟩, i⟩ F F' H
    dsimp only at i
    rcases c with x | c | (⟨j, x, a⟩ | j) | (p | c) | u
    all_goals try dsimp +instances only [Law.nest, stored, System.game, System.host]
    · simp only [left, right, via_call, via_bind, via_map, via_pure, via_via, via_ite, serve_map, fixed_map, PMF.bind_map, serve_call, serve_pure, Quantum.Borrow.past, fixed_up, fixed_call, serve_seq, serve_ite, fixed_seq, fixed_worth, fixed_given W, PMF.pure_map, PMF.pure_bind, fixed_pure, fixed_sample, comp_def, Option.elim_none, Option.elim_some, decide_eq_true_eq, PMF.bind_bind, PMF.map_bind, PMF.map_comp, point, spot, pure_bind, bind_map_left, Functor.map_map, fixed_up₂, Math.join]; dsimp only [System.host]; simp only [left, right, via_call, via_bind, via_map, via_pure, via_via, via_ite, serve_map, fixed_map, PMF.bind_map, serve_call, serve_pure, Quantum.Borrow.past, fixed_up, fixed_call, serve_seq, serve_ite, fixed_seq, fixed_worth, fixed_given W, PMF.pure_map, PMF.pure_bind, fixed_pure, fixed_sample, comp_def, Option.elim_none, Option.elim_some, decide_eq_true_eq, PMF.bind_bind, PMF.map_bind, PMF.map_comp, point, spot, pure_bind, bind_map_left, Functor.map_map, fixed_up₂, Math.join]; exact H _ _ _ ⟨rfl, rfl, i⟩
    · simp only [left, right, via_call, via_bind, via_map, via_pure, via_via, via_ite, serve_map, fixed_map, PMF.bind_map, serve_call, serve_pure, Quantum.Borrow.past, fixed_up, fixed_call, serve_seq, serve_ite, fixed_seq, fixed_worth, fixed_given W, PMF.pure_map, PMF.pure_bind, fixed_pure, fixed_sample, comp_def, Option.elim_none, Option.elim_some, decide_eq_true_eq, PMF.bind_bind, PMF.map_bind, PMF.map_comp, point, spot, pure_bind, bind_map_left, Functor.map_map, fixed_up₂, Math.join]; dsimp only [System.host]; simp only [left, right, via_call, via_bind, via_map, via_pure, via_via, via_ite, serve_map, fixed_map, PMF.bind_map, serve_call, serve_pure, Quantum.Borrow.past, fixed_up, fixed_call, serve_seq, serve_ite, fixed_seq, fixed_worth, fixed_given W, PMF.pure_map, PMF.pure_bind, fixed_pure, fixed_sample, comp_def, Option.elim_none, Option.elim_some, decide_eq_true_eq, PMF.bind_bind, PMF.map_bind, PMF.map_comp, point, spot, pure_bind, bind_map_left, Functor.map_map, fixed_up₂, Math.join]
      rw [ev, PMF.pure_bind]
      exact H _ _ _ ⟨rfl, rfl, i.acts, i.acts', i.no, i.kept, fun c n => by have := i.asked c n; simp [forall_and, this]⟩
    · simp only [left, right, via_call, via_bind, via_map, via_pure, via_via, via_ite, serve_map, fixed_map, PMF.bind_map, serve_call, serve_pure, Quantum.Borrow.past, fixed_up, fixed_call, serve_seq, serve_ite, fixed_seq, fixed_worth, fixed_given W, PMF.pure_map, PMF.pure_bind, fixed_pure, fixed_sample, comp_def, Option.elim_none, Option.elim_some, decide_eq_true_eq, PMF.bind_bind, PMF.map_bind, PMF.map_comp, point, spot, pure_bind, bind_map_left, Functor.map_map, fixed_up₂, Math.join]; dsimp only [System.host]; simp only [left, right, via_call, via_bind, via_map, via_pure, via_via, via_ite, serve_map, fixed_map, PMF.bind_map, serve_call, serve_pure, Quantum.Borrow.past, fixed_up, fixed_call, serve_seq, serve_ite, fixed_seq, fixed_worth, fixed_given W, PMF.pure_map, PMF.pure_bind, fixed_pure, fixed_sample, comp_def, Option.elim_none, Option.elim_some, decide_eq_true_eq, PMF.bind_bind, PMF.map_bind, PMF.map_comp, point, spot, pure_bind, bind_map_left, Functor.map_map, fixed_up₂, Math.join]
      refine .trans (congrArg _ (funext fun r => ?_)) ((congrArg (PMF.bind · _) (fixed_map ..)).trans (PMF.bind_map ..)).symm
      dsimp only [comp_def]
      cases d : r.1.1.isSome || asked
      · rw [if_neg Bool.false_ne_true, fixed_pure, PMF.pure_bind]
        exact H _ _ _ ⟨rfl, rfl, congrArg₂ _ (congrArg _ d) i.acts, congrArg₂ _ (congrArg _ d) i.acts', by dsimp only; simpa using i.no,
          by dsimp only; simpa [same] using i.kept, by dsimp only; simpa using i.asked⟩
      · rw [if_pos rfl, fixed_map, ev, PMF.pure_map, PMF.pure_bind]
        refine H _ _ _ ⟨rfl, rfl, congrArg₂ _ (congrArg _ d) i.acts, congrArg₂ _ (congrArg _ d) i.acts', by dsimp only; simpa using i.no,
          fun c w => ?_, fun c o => ?_⟩ <;> dsimp only at *
        · rw [List.mem_cons, i.kept, same, same]
          refine ⟨?_, fun ⟨e, b, u⟩ => (List.mem_cons.1 u).elim (fun u => .inl ?_) fun u => .inr ⟨e, b, u⟩⟩
          · rintro (⟨⟨⟩⟩ | ⟨e, b, u⟩)
            exacts [⟨rfl, a, List.mem_cons_self ..⟩, ⟨e, b, List.mem_cons_of_mem _ u⟩]
          · obtain ⟨c, c'⟩ := c; cases u; rw [← e]
        · have ne : c ≠ (j, x) := fun e => o ⟨a, e ▸ List.mem_cons_self ..⟩
          simpa [ne] using i.asked c fun ⟨b, u⟩ => o ⟨b, List.mem_cons_of_mem _ u⟩
    · simp only [left, right, via_call, via_bind, via_map, via_pure, via_via, via_ite, serve_map, fixed_map, PMF.bind_map, serve_call, serve_pure, Quantum.Borrow.past, fixed_up, fixed_call, serve_seq, serve_ite, fixed_seq, fixed_worth, fixed_given W, PMF.pure_map, PMF.pure_bind, fixed_pure, fixed_sample, comp_def, Option.elim_none, Option.elim_some, decide_eq_true_eq, PMF.bind_bind, PMF.map_bind, PMF.map_comp, point, spot, pure_bind, bind_map_left, Functor.map_map, fixed_up₂, Math.join]; dsimp only [System.host]; simp only [left, right, via_call, via_bind, via_map, via_pure, via_via, via_ite, serve_map, fixed_map, PMF.bind_map, serve_call, serve_pure, Quantum.Borrow.past, fixed_up, fixed_call, serve_seq, serve_ite, fixed_seq, fixed_worth, fixed_given W, PMF.pure_map, PMF.pure_bind, fixed_pure, fixed_sample, comp_def, Option.elim_none, Option.elim_some, decide_eq_true_eq, PMF.bind_bind, PMF.map_bind, PMF.map_comp, point, spot, pure_bind, bind_map_left, Functor.map_map, fixed_up₂, Math.join]
      erw [fixed_pure, PMF.pure_bind]
      exact H _ _ _ ⟨rfl, rfl, congrArg _ i.acts, congrArg _ i.acts', by dsimp only; simpa using i.no,
        by dsimp only; simpa using i.kept, by dsimp only; simpa using i.asked⟩
    · exact p.elim
    · rw [serve_map, host_left]; simp only [Functor.map_map]; rw [fixed_map g _ (defined _ _), ← hd _ (s c.1).1]; simp only [left, right, via_call, via_bind, via_map, via_pure, via_via, via_ite, serve_map, fixed_map, PMF.bind_map, serve_call, serve_pure, Quantum.Borrow.past, fixed_up, fixed_call, serve_seq, serve_ite, fixed_seq, fixed_worth, fixed_given W, PMF.pure_map, PMF.pure_bind, fixed_pure, fixed_sample, comp_def, Option.elim_none, Option.elim_some, decide_eq_true_eq, PMF.bind_bind, PMF.map_bind, PMF.map_comp, point, spot, pure_bind, bind_map_left, Functor.map_map, fixed_up₂, Math.join]
      exact H _ _ _ ⟨rfl, rfl, i⟩
    · simp only [left, right, via_call, via_bind, via_map, via_pure, via_via, via_ite, serve_map, fixed_map, PMF.bind_map, serve_call, serve_pure, Quantum.Borrow.past, fixed_up, fixed_call, serve_seq, serve_ite, fixed_seq, fixed_worth, fixed_given W, PMF.pure_map, PMF.pure_bind, fixed_pure, fixed_sample, comp_def, Option.elim_none, Option.elim_some, decide_eq_true_eq, PMF.bind_bind, PMF.map_bind, PMF.map_comp, point, spot, pure_bind, bind_map_left, Functor.map_map, fixed_up₂, Math.join]
      rw [ev', PMF.pure_bind, decide_eq_decide.2 ((i.kept ..).trans (and_congr_right' (opened_lasting i.no _).symm))]
      simp only [Bool.false_eq_true, false_and, false_or]
      exact H _ _ _ ⟨rfl, rfl, i⟩
  · rintro a ⟨_, ⟨s, l⟩, m⟩ ⟨⟨_, v⟩, _, _, m'⟩ ⟨rfl, ⟨⟩, i⟩
    rcases a with _ | a
    · rfl
    have o : System.Opened (System.acts m) a.1 ↔ ∃ b, (.prove a.1.1 a.1.2 b, true) ∈ l := by erw [i.acts]; exact opened_lasting i.no a.1
    have o' : System.Opened (System.acts m') a.1 ↔ ∃ b, (.prove a.1.1 a.1.2 b, true) ∈ l := by erw [i.acts']; exact opened_lasting i.no a.1
    have f : System.Fresh m a.1 ↔ System.Fresh m' a.1 :=
      (and_congr_left' (o.not.trans o'.not.symm)).trans (and_congr_right fun n => i.asked _ (mt o'.2 n))
    refine (fixed_map ..).trans (.trans ?_ (fixed_anyOf g (fun c => (fun z => System.Fresh m' c.1 ∧ z = some c.2) <$> T.output y.1 c.1 s)
      (fun c => System.Fresh m' c.1 ∧ given g y.1 c.1 s = some c.2) [a] fun c _ =>
      (fixed_map ..).trans ((congrArg _ (ev ..)).trans (PMF.pure_map ..))).symm)
    rw [ev', PMF.pure_map]; simp [f]
end Stored
theorem plain_left {Z α : Type} {V : Z → Type} {p : Prog Q R α} {k} (u : Law.Plain all p k) :
    Law.Plain Sum.isLeft (left p : Prog _ (Two R V) α) k := by
  induction p generalizing k with
  | ret a => trivial
  | draw l f ih => exact u.elim
  | ask x f ih => exact ⟨rfl, u.2.1, fun r => ih r (u.2.2 r)⟩
theorem stored_holds : Stored := fun Q R S n asked h defined => by
  refine ⟨fun E B hE hd => congrArg (fun q : PMF Prop => (q True).toReal) (mix_eq hE fun g => stored_eq h g defined B (hd g)), fun k hk => ?_⟩
  rintro (x | c | a | (p | c) | u) s hc
  · exact ⟨_, (show Law.Plain Sum.isLeft (left (call x)) 1 from ⟨rfl, one_pos, fun _ => trivial⟩).mono (le_max_right ..), rfl⟩
  · cases hc
  · cases hc
  · exact p.elim
  · exact ⟨_, (plain_left (hk ..)).mono (le_max_left ..), rfl⟩
  · exact ⟨pure _, trivial, rfl⟩
/-- Two points of a random table agree with chance at most γ. -/
theorem two_points {T Y : Type} {μ : PMF Y} {γ : ℝ} (hγ : Spread μ γ) {z z' : T} {P : Prop} (ne : P → z ≠ z') :
    mean (drawn μ (do let a ← call z; let b ← call z'; pure (a = b ∧ P))) ind ≤ .ofReal γ := by
  rw [drawn, Env.law_random]
  refine (congrArg (mean · ind) (lazy_ask_none _ rfl)).trans_le ((mean_bind ..).trans_le (mean_le _ fun a _ => ?_))
  by_cases q : z' = z
  · subst q
    exact (congrArg (mean · ind) (lazy_ask_some _ (update_self ..))).trans_le ((mean_pure ..).trans_le ((ind_neg fun u => ne u.2 rfl).trans_le zero_le))
  refine (congrArg (mean · ind) (lazy_ask_none _ (update_of_ne q ..))).trans_le ((mean_bind ..).trans_le ?_)
  refine (mean_mono _ fun b _ => (mean_pure ..).trans_le (ind_mono fun u => u.1.symm)).trans ((mean_ind_eq μ a).trans_le ?_)
  exact (ENNReal.le_ofReal_iff_toReal_le (PMF.apply_ne_top _ _) (ENNReal.toReal_nonneg.trans (hγ a))).2 (hγ a)
theorem tests : Tests := fun Q J Y En R S W cell name μ E hE e v γ hγ => by
  have g0 : 0 ≤ γ := ENNReal.toReal_nonneg.trans (hγ μ.support_nonempty.some)
  rw [world_pr, aside_left]
  refine pr_le_const hE g0 fun g => ENNReal.toReal_le_of_le_ofReal g0 ?_
  rw [fixed_seq, ← mean_ind_true, mean_bind]
  refine mean_le _ fun y _ => ?_
  rw [aside_drawn (T := J × S.Out) (μ := μ) (fun _ => id) injective_id (fun _ => PMF.map_id _) (p' := (given g y.1 (cell e) y.2).elim (pure False) fun w => do
    let a ← call (name y.1 e, w); let b ← call (name y.1 e, v y.1); pure (a = b ∧ w ≠ v y.1)) fun t => ?_]
  · cases given g y.1 (cell e) y.2 with
    | none => exact (congrArg (mean · ind) (Env.law_pure ..)).trans_le (by simp)
    | some w =>
      exact two_points hγ fun q => by simpa using q
  · dsimp only [outer]
    simp only [left, right, via_call, via_bind, via_map, via_pure, via_via, via_ite, serve_map, fixed_map, PMF.bind_map, serve_call, serve_pure, Quantum.Borrow.past, fixed_up, fixed_call, serve_seq, serve_ite, fixed_seq, fixed_worth, fixed_given W, PMF.pure_map, PMF.pure_bind, fixed_pure, fixed_sample, comp_def, Option.elim_none, Option.elim_some, decide_eq_true_eq, PMF.bind_bind, PMF.map_bind, PMF.map_comp, point, spot, pure_bind, bind_map_left, Functor.map_map, fixed_up₂, Math.join]
    cases given g y.1 (cell e) y.2 with
    | none => simp
    | some w =>
      simp only [left, right, via_call, via_bind, via_map, via_pure, via_via, via_ite, serve_map, fixed_map, PMF.bind_map, serve_call, serve_pure, Quantum.Borrow.past, fixed_up, fixed_call, serve_seq, serve_ite, fixed_seq, fixed_worth, fixed_given W, PMF.pure_map, PMF.pure_bind, fixed_pure, fixed_sample, comp_def, Option.elim_none, Option.elim_some, decide_eq_true_eq, PMF.bind_bind, PMF.map_bind, PMF.map_comp, point, spot, pure_bind, bind_map_left, Functor.map_map, fixed_up₂, Math.join]
      by_cases q : w = v y.1 <;> simp [q]
end Vrf.Qrom.Normal
