import Vrf.Qrom.Proof.Normal.Flag
/-! # The two worlds of pseudorandomness agree while challenged entries are fresh and no call names a value -/
noncomputable section
namespace Vrf.Qrom.Normal
open Classical Vrf.Core Function Vrf.Math
open Quantum (Still Mixture Tabled Code)
open Common hiding right
open scoped ENNReal
variable {Q J Y En α : Type} {R : Q → Type} {S : System Q R} (W : Valued S) (cell : En → S.Entry) (name : S.Pub → En → J)
  (g : (x : Q) → R x)
  (μ : PMF Y)
/-- The log after a request. -/
def note {T : System Q R} : (c : T.Ask) → T.Reply c → T.Log → T.Log
  | .peek _, _, l => l
  | c, r, l => ⟨c, r⟩ :: l
theorem fresh_note {T : System Q R} {c r} {l : T.Log} {e} (h : System.Fresh (note c r l) e) : System.Fresh l e := by
  rcases c with e | a | p
  · exact ⟨h.1, fun r m => h.2 r (List.mem_cons_of_mem _ m)⟩
  · exact ⟨fun ⟨l, a, o⟩ => h.1 ⟨l, a.trans (List.suffix_cons ..), o⟩, fun r m => h.2 r (List.mem_cons_of_mem _ m)⟩
  · exact h
abbrev Asked := St S × (hashed S Y cell name).Log × (hashed S Y cell name).Drawn
/-- The game of a tester on the tables. -/
def quiz (k : S.Pub) (real : Bool) : (c : _) → Asked cell name (Y := Y) →
    Prog _ (Tables (J × S.Out) En Y) ((hashed S Y cell name).Tests c × Asked cell name (Y := Y))
  | .inl x, s => (fun r => (r.1, r.2, s.2)) <$> canon Y W cell name g k True (.inl x) s.1
  | .inr (.inl c), s => (fun r => (r.1, r.2, note c r.1 s.2.1, s.2.2)) <$> canon Y W cell name g k True (.inr c) s.1
  | .inr (.inr e), s => if (given g k (cell e) s.1.1).isSome then
      if real then (fun y => (some y, s.1, s.2.1, insert e s.2.2.1, s.2.2.2)) <$> call (.inr e) else
        (fun u => (some u, s.1, s.2.1, insert e s.2.2.1, update s.2.2.2 e (some u))) <$> (s.2.2.2 e).elim (sample μ) pure
    else pure (none, s.1, s.2.1, insert e s.2.2.1, s.2.2.2)
def quizzed (real : Bool) (A : (hashed S Y cell name).Tester) (y : S.Pub × S.σ) :=
  (A y.1).serve (quiz W cell name g μ y.1 real) ((y.2, [], False), [], ∅, fun _ => none)
def Won (r : Prop × Asked cell name (Y := Y)) : Prop := r.1 ∧ ∀ e ∈ r.2.2.2.1, System.Fresh r.2.2.1 e
theorem test_eq (real : Bool) (A : (hashed S Y cell name).Tester) : ∃ x : _ → PMF Prop,
    fixed g (aside (fun _ => μ) (((hashed S Y cell name).test (fun _ => μ) real).run A ())) = (fixed g S.start).bind x ∧
      ∀ y, Injective (name y.1) → x y = drawn μ (Won cell name <$> quizzed W cell name g μ real A y) := by
  refine ⟨_, (congrArg (fun p => fixed g (aside _ p)) (bind_map_left ..)).trans ((congrArg _ (aside_left ..)).trans (fixed_seq ..)),
    fun y inj => real_drawn W cell name g μ y fun t => (fixed_seq ..).trans (.trans ?_ (fixed_seq ..).symm)⟩
  refine run_eq (σ := (hashed S Y cell name).State × (hashed S Y cell name).Drawn) (fun u s => u = ((y.1, s.1.1, s.2.1), s.2.2) ∧
    ∀ c, worth W g y.1 c s.1.1 = worth W g y.1 c y.2) ?_ (by rintro _ _ _ ⟨rfl, -⟩; rfl) _ ⟨rfl, fun _ => rfl⟩
  rintro c _ s ⟨rfl, i⟩ F F' H
  have at_name {e u} (v : given g y.1 (cell e) s.1.1 = some u) :
      spot (owner name y.1) (fun e => worth W g y.1 (cell e) y.2) (name y.1 e, u) = .inr e := by
    rw [spot, owner_name name inj e, Option.elim_some, if_pos ((i _).symm.trans (worth_of_given W g v))]
  generalize hf : spot (owner name y.1) (fun e => worth W g y.1 (cell e) y.2) = f at at_name
  rcases c with (x | z) | (e | a | p) | e
  all_goals dsimp only [System.test, System.tested, System.host, quiz, canon, outer, note]
  · simp only [left, right, via_call, via_bind, via_map, via_pure, via_via, via_ite, serve_map, fixed_map, PMF.bind_map, serve_call, serve_pure, Quantum.Borrow.past, fixed_up, fixed_call, serve_seq, serve_ite, fixed_seq, fixed_worth, fixed_given W, PMF.pure_map, PMF.pure_bind, fixed_pure, fixed_sample, comp_def, Option.elim_none, Option.elim_some, decide_eq_true_eq, PMF.bind_bind, PMF.map_bind, PMF.map_comp, point, spot, pure_bind, bind_map_left, Functor.map_map, fixed_up₂, Math.join]; exact H _ _ _ ⟨rfl, i⟩
  · rw [point_true W cell name g i, hf]; simp only [left, right, via_call, via_bind, via_map, via_pure, via_via, via_ite, serve_map, fixed_map, PMF.bind_map, serve_call, serve_pure, Quantum.Borrow.past, fixed_up, fixed_call, serve_seq, serve_ite, fixed_seq, fixed_worth, fixed_given W, PMF.pure_map, PMF.pure_bind, fixed_pure, fixed_sample, comp_def, Option.elim_none, Option.elim_some, decide_eq_true_eq, PMF.bind_bind, PMF.map_bind, PMF.map_comp, point, spot, pure_bind, bind_map_left, Functor.map_map, fixed_up₂, Math.join]; exact H _ _ _ ⟨rfl, i⟩
  · simp only [left, right, via_call, via_bind, via_map, via_pure, via_via, via_ite, serve_map, fixed_map, PMF.bind_map, serve_call, serve_pure, Quantum.Borrow.past, fixed_up, fixed_call, serve_seq, serve_ite, fixed_seq, fixed_worth, fixed_given W, PMF.pure_map, PMF.pure_bind, fixed_pure, fixed_sample, comp_def, Option.elim_none, Option.elim_some, decide_eq_true_eq, PMF.bind_bind, PMF.map_bind, PMF.map_comp, point, spot, pure_bind, bind_map_left, Functor.map_map, fixed_up₂, Math.join]
    cases v : given g y.1 (cell e) s.1.1 with
    | none => simp only [Option.isSome, Bool.false_eq_true, if_false]; simp only [left, right, via_call, via_bind, via_map, via_pure, via_via, via_ite, serve_map, fixed_map, PMF.bind_map, serve_call, serve_pure, Quantum.Borrow.past, fixed_up, fixed_call, serve_seq, serve_ite, fixed_seq, fixed_worth, fixed_given W, PMF.pure_map, PMF.pure_bind, fixed_pure, fixed_sample, comp_def, Option.elim_none, Option.elim_some, decide_eq_true_eq, PMF.bind_bind, PMF.map_bind, PMF.map_comp, point, spot, pure_bind, bind_map_left, Functor.map_map, fixed_up₂, Math.join]; exact H _ _ _ ⟨rfl, i⟩
    | some u => simp only [Option.isSome, if_true]; simp only [left, right, via_call, via_bind, via_map, via_pure, via_via, via_ite, serve_map, fixed_map, PMF.bind_map, serve_call, serve_pure, Quantum.Borrow.past, fixed_up, fixed_call, serve_seq, serve_ite, fixed_seq, fixed_worth, fixed_given W, PMF.pure_map, PMF.pure_bind, fixed_pure, fixed_sample, comp_def, Option.elim_none, Option.elim_some, decide_eq_true_eq, PMF.bind_bind, PMF.map_bind, PMF.map_comp, point, spot, pure_bind, bind_map_left, Functor.map_map, fixed_up₂, Math.join]; rw [at_name v]; exact H _ _ _ ⟨rfl, i⟩
  · simp only [left, right, via_call, via_bind, via_map, via_pure, via_via, via_ite, serve_map, fixed_map, PMF.bind_map, serve_call, serve_pure, Quantum.Borrow.past, fixed_up, fixed_call, serve_seq, serve_ite, fixed_seq, fixed_worth, fixed_given W, PMF.pure_map, PMF.pure_bind, fixed_pure, fixed_sample, comp_def, Option.elim_none, Option.elim_some, decide_eq_true_eq, PMF.bind_bind, PMF.map_bind, PMF.map_comp, point, spot, pure_bind, bind_map_left, Functor.map_map, fixed_up₂, Math.join]; exact bind_congr_support _ fun r hr => H _ _ _ ⟨rfl, fun c => (worth_act W g hr c).trans (i c)⟩
  · simp only [left, right, via_call, via_bind, via_map, via_pure, via_via, via_ite, serve_map, fixed_map, PMF.bind_map, serve_call, serve_pure, Quantum.Borrow.past, fixed_up, fixed_call, serve_seq, serve_ite, fixed_seq, fixed_worth, fixed_given W, PMF.pure_map, PMF.pure_bind, fixed_pure, fixed_sample, comp_def, Option.elim_none, Option.elim_some, decide_eq_true_eq, PMF.bind_bind, PMF.map_bind, PMF.map_comp, point, spot, pure_bind, bind_map_left, Functor.map_map, fixed_up₂, Math.join]; exact congrArg _ (funext fun r => H _ _ _ ⟨rfl, i⟩)
  · simp only [left, right, via_call, via_bind, via_map, via_pure, via_via, via_ite, serve_map, fixed_map, PMF.bind_map, serve_call, serve_pure, Quantum.Borrow.past, fixed_up, fixed_call, serve_seq, serve_ite, fixed_seq, fixed_worth, fixed_given W, PMF.pure_map, PMF.pure_bind, fixed_pure, fixed_sample, comp_def, Option.elim_none, Option.elim_some, decide_eq_true_eq, PMF.bind_bind, PMF.map_bind, PMF.map_comp, point, spot, pure_bind, bind_map_left, Functor.map_map, fixed_up₂, Math.join]
    cases v : given g y.1 (cell e) s.1.1 with
    | none => simp only [Option.isSome, Bool.false_eq_true, if_false]; simp only [left, right, via_call, via_bind, via_map, via_pure, via_via, via_ite, serve_map, fixed_map, PMF.bind_map, serve_call, serve_pure, Quantum.Borrow.past, fixed_up, fixed_call, serve_seq, serve_ite, fixed_seq, fixed_worth, fixed_given W, PMF.pure_map, PMF.pure_bind, fixed_pure, fixed_sample, comp_def, Option.elim_none, Option.elim_some, decide_eq_true_eq, PMF.bind_bind, PMF.map_bind, PMF.map_comp, point, spot, pure_bind, bind_map_left, Functor.map_map, fixed_up₂, Math.join]; simp only [or_true, if_true]; simp only [left, right, via_call, via_bind, via_map, via_pure, via_via, via_ite, serve_map, fixed_map, PMF.bind_map, serve_call, serve_pure, Quantum.Borrow.past, fixed_up, fixed_call, serve_seq, serve_ite, fixed_seq, fixed_worth, fixed_given W, PMF.pure_map, PMF.pure_bind, fixed_pure, fixed_sample, comp_def, Option.elim_none, Option.elim_some, decide_eq_true_eq, PMF.bind_bind, PMF.map_bind, PMF.map_comp, point, spot, pure_bind, bind_map_left, Functor.map_map, fixed_up₂, Math.join]; exact H _ _ _ ⟨rfl, i⟩
    | some u =>
      simp only [Option.isSome, if_true]; simp only [left, right, via_call, via_bind, via_map, via_pure, via_via, via_ite, serve_map, fixed_map, PMF.bind_map, serve_call, serve_pure, Quantum.Borrow.past, fixed_up, fixed_call, serve_seq, serve_ite, fixed_seq, fixed_worth, fixed_given W, PMF.pure_map, PMF.pure_bind, fixed_pure, fixed_sample, comp_def, Option.elim_none, Option.elim_some, decide_eq_true_eq, PMF.bind_bind, PMF.map_bind, PMF.map_comp, point, spot, pure_bind, bind_map_left, Functor.map_map, fixed_up₂, Math.join]; rw [at_name v]
      cases real <;> simp only [Bool.false_eq_true, reduceCtorEq, or_false, if_true, if_false]
      · cases s.2.2.2 e <;> simp only [left, right, via_call, via_bind, via_map, via_pure, via_via, via_ite, serve_map, fixed_map, PMF.bind_map, serve_call, serve_pure, Quantum.Borrow.past, fixed_up, fixed_call, serve_seq, serve_ite, fixed_seq, fixed_worth, fixed_given W, PMF.pure_map, PMF.pure_bind, fixed_pure, fixed_sample, comp_def, Option.elim_none, Option.elim_some, decide_eq_true_eq, PMF.bind_bind, PMF.map_bind, PMF.map_comp, point, spot, pure_bind, bind_map_left, Functor.map_map, fixed_up₂, Math.join]
        exacts [congrArg _ (funext fun r => H _ _ _ ⟨rfl, i⟩), H _ _ _ ⟨rfl, i⟩]
      · simp only [left, right, via_call, via_bind, via_map, via_pure, via_via, via_ite, serve_map, fixed_map, PMF.bind_map, serve_call, serve_pure, Quantum.Borrow.past, fixed_up, fixed_call, serve_seq, serve_ite, fixed_seq, fixed_worth, fixed_given W, PMF.pure_map, PMF.pure_bind, fixed_pure, fixed_sample, comp_def, Option.elim_none, Option.elim_some, decide_eq_true_eq, PMF.bind_bind, PMF.map_bind, PMF.map_comp, point, spot, pure_bind, bind_map_left, Functor.map_map, fixed_up₂, Math.join]; exact H _ _ _ ⟨rfl, i⟩
theorem quiz_flag (A : (hashed S Y cell name).Tester) (y t) : fixed t ((·.2.1.2.2) <$> quizzed W cell name g μ true A y) =
    fixed t ((·.2.2.2) <$> play W cell name g True (asked A) y) := by
  refine (fixed_seq ..).trans (.trans ?_ (congrArg (fun p => fixed t (_ <$> p)) (serve_via ..)).symm)
  refine .trans (run_eq (fun s u => u = s.1) ?_ (by rintro _ _ _ rfl; rfl) _ rfl) (fixed_seq ..).symm
  rintro c s _ rfl F F' H
  rcases c with x | c | e
  all_goals dsimp only [quiz]
  · simp only [left, right, via_call, via_bind, via_map, via_pure, via_via, via_ite, serve_map, fixed_map, PMF.bind_map, serve_call, serve_pure, Quantum.Borrow.past, fixed_up, fixed_call, serve_seq, serve_ite, fixed_seq, fixed_worth, fixed_given W, PMF.pure_map, PMF.pure_bind, fixed_pure, fixed_sample, comp_def, Option.elim_none, Option.elim_some, decide_eq_true_eq, PMF.bind_bind, PMF.map_bind, PMF.map_comp, point, spot, pure_bind, bind_map_left, Functor.map_map, fixed_up₂, Math.join]; exact congrArg _ (funext fun r => H _ _ _ rfl)
  · simp only [left, right, via_call, via_bind, via_map, via_pure, via_via, via_ite, serve_map, fixed_map, PMF.bind_map, serve_call, serve_pure, Quantum.Borrow.past, fixed_up, fixed_call, serve_seq, serve_ite, fixed_seq, fixed_worth, fixed_given W, PMF.pure_map, PMF.pure_bind, fixed_pure, fixed_sample, comp_def, Option.elim_none, Option.elim_some, decide_eq_true_eq, PMF.bind_bind, PMF.map_bind, PMF.map_comp, point, spot, pure_bind, bind_map_left, Functor.map_map, fixed_up₂, Math.join]; exact congrArg _ (funext fun r => H _ _ _ rfl)
  · simp only [left, right, via_call, via_bind, via_map, via_pure, via_via, via_ite, serve_map, fixed_map, PMF.bind_map, serve_call, serve_pure, Quantum.Borrow.past, fixed_up, fixed_call, serve_seq, serve_ite, fixed_seq, fixed_worth, fixed_given W, PMF.pure_map, PMF.pure_bind, fixed_pure, fixed_sample, comp_def, Option.elim_none, Option.elim_some, decide_eq_true_eq, PMF.bind_bind, PMF.map_bind, PMF.map_comp, point, spot, pure_bind, bind_map_left, Functor.map_map, fixed_up₂, Math.join]; dsimp only [canon]; split_ifs <;> simp only [left, right, via_call, via_bind, via_map, via_pure, via_via, via_ite, serve_map, fixed_map, PMF.bind_map, serve_call, serve_pure, Quantum.Borrow.past, fixed_up, fixed_call, serve_seq, serve_ite, fixed_seq, fixed_worth, fixed_given W, PMF.pure_map, PMF.pure_bind, fixed_pure, fixed_sample, comp_def, Option.elim_none, Option.elim_some, decide_eq_true_eq, PMF.bind_bind, PMF.map_bind, PMF.map_comp, point, spot, pure_bind, bind_map_left, Functor.map_map, fixed_up₂, Math.join] <;> exact H _ _ _ rfl

/-! ## A challenged entry is read from the table, or drawn apart -/
theorem mean_call {T : Type} [i : DecidableEq T] (z : T) (U : T → Option Y) (F : Y × (T → Option Y) → ℝ≥0∞) :
    mean (lawWith (ro fun _ => μ) (call z) U) F = mean ((U z).elim μ .pure) fun v => F (v, update U z (some v)) := by
  obtain rfl : i = fun a b => propDecidable (a = b) := Subsingleton.elim ..
  rw [lawWith_call]
  cases h : U z with
  | none => rw [ro_none _ h, mean_map]; rfl
  | some v => rw [ro_some _ h, Option.elim_some, mean_pure, mean_pure, ← h, update_eq_self]
theorem mean_kept {T : Type} (o : Option Y) (U : T → Option Y) (F : Y × (T → Option Y) → ℝ≥0∞) :
    mean (lawWith (ro fun _ => μ) (o.elim (sample μ) pure) U) F = mean (o.elim μ .pure) fun v => F (v, U) := by
  cases o
  exacts [mean_lawWith_sample .., by simp only [Option.elim_some, lawWith_pure, mean_pure]]
theorem drawn_served {T C σ : Type} {RC : C → Type} (h : (c : C) → σ → Prog T (fun _ => Y) (RC c × σ)) (p : Prog C RC α) (s) (f : α × σ → Prop) :
    drawn μ (f <$> p.serve h s) True = mean (lawWith (under (ro fun _ => μ) h) p (s, fun _ => none)) fun r => ind (f (r.1, r.2.1)) :=
  (Env.law_true ..).trans ((mean_pure ..).trans ((mean_lawWith_map ..).trans (mean_lawWith_serve ..)))
/-- run_le, where the two runs may also part for good, in states after which any end of the first is worth at most any end of the second. -/
theorem run_apart {C σ τ : Type} {RC : C → Type} {h : (x : C) → σ → PMF (RC x × σ)} {h' : (x : C) → τ → PMF (RC x × τ)}
    (Rel : σ → τ → Prop) (Dead Off : σ → Prop) (Off' : τ → Prop) (stay : ∀ x s, Dead s → ∀ r ∈ (h x s).support, Dead r.2)
    (off : ∀ x s, Off s → ∀ r ∈ (h x s).support, Off r.2) (off' : ∀ x s, Off' s → ∀ r ∈ (h' x s).support, Off' r.2)
    (step : ∀ x s t, Rel s t → ∀ F F' : _ → ℝ≥0∞, (∀ r s' t', Rel s' t' → F (r, s') ≤ F' (r, t')) →
      (∀ r s', Dead s' → F (r, s') = 0) → (∀ u v, Off u.2 → Off' v.2 → F u ≤ F' v) → mean (h x s) F ≤ mean (h' x t) F')
    {φ : α × σ → ℝ≥0∞} {φ' : α × τ → ℝ≥0∞} (zero : ∀ a s, Dead s → φ (a, s) = 0) (last : ∀ a s t, Rel s t → φ (a, s) ≤ φ' (a, t))
    (apart : ∀ u v, Off u.2 → Off' v.2 → φ u ≤ φ' v)
    (p : Prog C RC α) {s t} (i : Rel s t) : mean (lawWith h p s) φ ≤ mean (lawWith h' p t) φ' := by
  induction p generalizing s t with
  | ret a => simpa only [lawWith, mean_pure] using last a s t i
  | draw d k ih => simp only [lawWith, mean_bind]; exact mean_mono _ fun b _ => ih b i
  | ask x k ih =>
    simp only [lawWith, mean_bind]
    exact step x s t i _ _ (fun r s' t' j => ih r j) (fun r s' d =>
      nonpos_iff_eq_zero.1 (mean_le _ fun y hy => (zero y.1 y.2 (lawWith_inv stay _ d y hy)).le)) fun u v a b =>
      mean_le _ fun y hy => le_mean _ fun z hz => apart y z (lawWith_inv off _ a y hy) (lawWith_inv off' _ b z hz)
/-- Some challenged entry is no longer fresh, so no yes counts. -/
def Stale (s : Asked cell name (Y := Y)) : Prop := ∃ e ∈ s.2.2.1, ¬ System.Fresh s.2.1 e
theorem stale_at (k real e) (s : Asked cell name (Y := Y)) (h : ∃ c ∈ insert e s.2.2.1, ¬ System.Fresh s.2.1 c) :
    Leaves (fun r => Stale cell name r.2) (quiz W cell name g μ k real (.inr (.inr e)) s) := by
  dsimp only [quiz]; split_ifs
  exacts [Hop.leaves_map _ fun _ => h, Hop.leaves_map _ fun _ => h, h]
theorem stale_stays (k real c) (s : Asked cell name (Y := Y)) (h : Stale cell name s) :
    Leaves (fun r => Stale cell name r.2) (quiz W cell name g μ k real c s) := by
  obtain ⟨e, m, n⟩ := h
  rcases c with x | c | e
  exacts [Hop.leaves_map _ fun _ => ⟨e, m, n⟩, Hop.leaves_map _ fun r => ⟨e, m, mt fresh_note n⟩, stale_at W cell name g μ _ _ _ _ ⟨_, .inr m, n⟩]
theorem named_stays (k c) (s : Asked cell name (Y := Y)) (h : s.1.2.2) : Leaves (fun r => r.2.1.2.2) (quiz W cell name g μ k true c s) := by
  rcases c with (x | z) | (e | a | p) | e
  all_goals dsimp only [quiz, canon]
  · exact h
  · rw [Functor.map_map]; exact Hop.leaves_map _ fun _ => .inl h
  iterate 3 rw [Functor.map_map]; exact Hop.leaves_map _ fun r => h
  split_ifs
  exacts [Hop.leaves_map _ fun _ => h, by contradiction, h]
theorem under_leaves {T C σ : Type} {RC : C → Type} {h : (c : C) → σ → Prog T (fun _ => Y) (RC c × σ)} {P : σ → Prop} {c} {s : σ × _}
    (l : Leaves (fun r => P r.2) (h c s.1)) : ∀ r ∈ (under (ro fun _ => μ) h c s).support, P r.2.1 := fun r hr => by
  obtain ⟨u, hu, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  exact lawWith_leaves l _ u hu
/-- The table of the real world holds the drawn output at a challenged entry. -/
def Pair (s s' : Asked cell name (Y := Y) × ((J × S.Out) ⊕ En → Option Y)) : Prop :=
  s'.1.1 = s.1.1 ∧ s'.1.2.1 = s.1.2.1 ∧ s'.1.2.2.1 = s.1.2.2.1 ∧ s.1.1.2.1 = System.acts s.1.2.1 ∧ (∀ z, s.2 (.inl z) = s'.2 (.inl z)) ∧
  ∀ e, (e ∈ s.1.2.2.1 → s.2 (.inr e) = s'.1.2.2.2 e) ∧
    (e ∉ s.1.2.2.1 → s.2 (.inr e) = s'.2 (.inr e) ∧ s'.1.2.2.2 e = none ∧ (System.Fresh s.1.2.1 e → s.2 (.inr e) = none))
/-- For f the identity or negation: until a call names a value, a win, or a loss, in the real world is one in the other. -/
theorem quiz_le (f : Prop → Prop) (A : (hashed S Y cell name).Tester) (y) :
    drawn μ ((fun r => f (Won cell name r) ∧ ¬ r.2.1.2.2) <$> quizzed W cell name g μ true A y) True ≤
      drawn μ ((fun r => f (Won cell name r)) <$> quizzed W cell name g μ false A y) True := by
  rw [quizzed, quizzed, drawn_served, drawn_served]
  have lost {a s} (h : Stale cell name (Y := Y) s) : Won cell name (a, s) = False := eq_false fun w => h.elim fun e h => h.2 (w.2 e h.1)
  refine run_apart (Pair cell name) (·.1.1.2.2) (fun s => Stale cell name s.1) (fun s => Stale cell name s.1)
    (fun c s h => under_leaves μ (P := fun s : Asked cell name => s.1.2.2) (named_stays W cell name g μ _ c _ h))
    (fun c s h => under_leaves μ (stale_stays W cell name g μ _ _ c _ h)) (fun c s h => under_leaves μ (stale_stays W cell name g μ _ _ c _ h)) ?_
    (fun a s h => ind_neg fun w => w.2 h) ?_ (fun u v a b => by rw [lost a, lost b]; exact ind_mono And.left) _
    ⟨rfl, rfl, rfl, rfl, fun _ => rfl, fun e => ⟨False.elim, fun _ => ⟨rfl, rfl, fun _ => rfl⟩⟩⟩
  swap
  · rintro a ⟨⟨s, l, C, U⟩, T⟩ ⟨⟨_, _, _, U'⟩, T'⟩ ⟨rfl, rfl, rfl, -⟩; exact ind_mono And.left
  rintro c ⟨⟨⟨s, _, b⟩, l, C, U⟩, T⟩ ⟨⟨_, _, _, U'⟩, T'⟩ ⟨h₁, h₂, h₃, h₄, hz, he⟩ F F' H D O
  dsimp only at h₁ h₂ h₃ h₄ hz he
  obtain ⟨rfl, rfl, rfl, rfl⟩ := And.intro h₁.symm (And.intro h₂.symm (And.intro h₃.symm h₄))
  have more {c r s' m b'} (e : System.acts (note c r l) = m) :
      Pair cell name (((s', m, b'), note c r l, C, U), T) (((s', m, b'), note c r l, C, U'), T') :=
    ⟨rfl, rfl, rfl, e.symm, hz, fun e => ⟨(he e).1, fun n => ((he e).2 n).imp_right (And.imp_right fun f u => f (fresh_note u))⟩⟩
  have read {e v s' l'} (n : e ∉ C) (f : ¬ System.Fresh l' e) (old : ∀ c, System.Fresh l' c → System.Fresh l c) (a : s'.2.1 = System.acts l') :
      Pair cell name ((s', l', C, U), update T (.inr e) (some v)) ((s', l', C, U'), update T' (.inr e) (some v)) := by
    refine ⟨rfl, rfl, rfl, a, fun z => by simpa using hz z, fun c => ?_⟩
    by_cases q : c = e
    · subst q; exact ⟨fun m => absurd m n, fun _ => ⟨by simp, ((he c).2 n).2.1, fun u => absurd u f⟩⟩
    · simpa [q] using (⟨(he c).1, fun n => ((he c).2 n).imp_right (And.imp_right fun f u => f (old c u))⟩ : _ ∧ _)
  have dead {β : Type} {d : PMF β} {G : β → ℝ≥0∞} {x} (z : ∀ v, G v = 0) : mean d G ≤ x := mean_le _ fun v _ => (z v).le.trans zero_le
  rcases c with (x | z) | (e | a | p) | e
  all_goals simp only [under, mean_map]; dsimp only [quiz, canon]
  · simp only [map_pure, lawWith_pure, mean_pure]; exact H _ _ _ ⟨rfl, rfl, rfl, rfl, hz, he⟩
  · simp only [mean_lawWith_map, mean_call]
    by_cases n : New W cell name g y.1 (s, System.acts (S := hashed S Y cell name) l, b) z
    · exact dead fun _ => D _ _ (.inr n)
    have off (v b') : Pair cell name (((s, System.acts (S := hashed S Y cell name) l, b'), l, C, U), update T (.inl z) (some v)) (((s, System.acts (S := hashed S Y cell name) l, b'), l, C, U'), update T' (.inl z) (some v)) :=
      ⟨rfl, rfl, rfl, rfl, fun z' => by by_cases q : z' = z <;> simp [q, hz], fun e => by simpa using he e⟩
    cases o : owner name y.1 z.1 with
    | none => rw [point_none W cell name g o, hz]; exact mean_mono _ fun v _ => H _ _ _ (off ..)
    | some e =>
      rw [point_some W cell name g o]
      split_ifs with v
      · have f : ¬ System.Fresh l e := fun f => n ⟨e, o, v.1, f.1⟩
        by_cases m : e ∈ C
        · exact mean_le _ fun _ _ => le_mean _ fun _ _ => O _ _ ⟨e, m, f⟩ ⟨e, m, f⟩
        · rw [((he e).2 m).1]; exact mean_mono _ fun v _ => H _ _ _ (read m f (fun _ => id) rfl)
      · rw [hz]; exact mean_mono _ fun v _ => H _ _ _ (off ..)
  · have f (r) : ¬ System.Fresh (note (.output e) r l) e := fun f => f.2 r (List.mem_cons_self ..)
    split_ifs
    · simp only [mean_lawWith_map, mean_call]
      by_cases m : e ∈ C
      · exact mean_le _ fun _ _ => le_mean _ fun _ _ => O _ _ ⟨e, m, f _⟩ ⟨e, m, f _⟩
      · rw [((he e).2 m).1]; exact mean_mono _ fun v _ => H _ _ _ (read m (f _) (fun _ => fresh_note) rfl)
    · simp only [map_pure, lawWith_pure, mean_pure]; exact H _ _ _ (more rfl)
  · simp only [mean_lawWith_map, mean_lawWith_sample]; exact mean_mono _ fun v _ => H _ _ _ (more rfl)
  · simp only [mean_lawWith_map, mean_lawWith_sample]; exact mean_mono _ fun v _ => H _ _ _ (more rfl)
  by_cases f : System.Fresh l e
  swap
  · have st (real U) := stale_at W cell name g μ y.1 real e ((s, System.acts (S := hashed S Y cell name) l, b), l, C, U) ⟨e, .inl rfl, f⟩
    dsimp only [quiz] at st
    exact mean_le _ fun r hr => le_mean _ fun r' hr' => O _ _ (lawWith_leaves (st true U) _ r hr) (lawWith_leaves (st false U') _ r' hr')
  have same : T (.inr e) = U' e := by
    by_cases m : e ∈ C
    exacts [(he e).1 m, (((he e).2 m).2.2 f).trans ((he e).2 m).2.1.symm]
  have ask {T₁ U₁} (hs : T₁ (.inr e) = U₁ e) (a : ∀ c ≠ .inr e, T₁ c = T c) (a' : ∀ c ≠ e, U₁ c = U' c) :
      Pair cell name (((s, System.acts (S := hashed S Y cell name) l, b), l, insert e C, U), T₁) (((s, System.acts (S := hashed S Y cell name) l, b), l, insert e C, U₁), T') := by
    refine ⟨rfl, rfl, rfl, rfl, fun z => (a _ (by simp)).trans (hz z), fun c => ?_⟩
    by_cases q : c = e
    · subst q; exact ⟨fun _ => hs, fun n => absurd (.inl rfl) n⟩
    · simpa [q, a, a'] using he c
  simp only [if_true, Bool.false_eq_true, if_false]
  split_ifs
  · simp only [mean_lawWith_map, mean_call, mean_kept, same]
    exact mean_mono _ fun v _ => H _ _ _ (ask (by simp) (fun _ q => update_of_ne q ..) fun _ q => update_of_ne q ..)
  · simp only [map_pure, lawWith_pure, mean_pure]; exact H _ _ _ (ask same (fun _ _ => rfl) fun _ _ => rfl)
end Vrf.Qrom.Normal
