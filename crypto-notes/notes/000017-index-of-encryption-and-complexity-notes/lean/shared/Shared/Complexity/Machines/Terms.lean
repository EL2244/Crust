import Shared.Complexity.Machines.Commands
import Shared.Complexity.PolyTime.Machine.Compile

/-! Every term of the calculus is evaluated by a Turing machine, in time quadratic in the cost of the evaluation and in
space linear in the largest tree that occurs. -/

noncomputable section

namespace Complexity

open Stacks

/-- An evaluation in which no tree has more than `S` vertices. -/
inductive EvalIn (S : ℕ) : Term → Tree → Tree → Prop
  | id {x} : x.size ≤ S → EvalIn S .id x x
  | nil {x} : x.size ≤ S → EvalIn S .nil x .nil
  | fst {x} : x.size ≤ S → EvalIn S .fst x x.fst
  | snd {x} : x.size ≤ S → EvalIn S .snd x x.snd
  | pair {f g x y z} : EvalIn S f x y → EvalIn S g x z → (Tree.node y z).size ≤ S → EvalIn S (.pair f g) x (.node y z)
  | comp {f g x y z} : EvalIn S g x y → EvalIn S f y z → EvalIn S (.comp f g) x z
  | yes {c f g x b z} : EvalIn S c x b → b ≠ .nil → EvalIn S f x z → EvalIn S (.ite c f g) x z
  | no {c f g x z} : EvalIn S c x .nil → EvalIn S g x z → EvalIn S (.ite c f g) x z
  | done {c f x} : EvalIn S c x .nil → EvalIn S (.loop c f) x x
  | again {c f x b y z} : EvalIn S c x b → b ≠ .nil → EvalIn S f x y → EvalIn S (.loop c f) y z →
      EvalIn S (.loop c f) x z

theorem EvalIn.size_le {S t x y} (h : EvalIn S t x y) : x.size ≤ S ∧ y.size ≤ S := by
  induction h with
  | @nil x h => exact ⟨h, le_trans x.size_pos h⟩
  | @fst x h => exact ⟨h, x.size_fst_le.trans h⟩
  | @snd x h => exact ⟨h, x.size_snd_le.trans h⟩
  | _ => omega

theorem EvalIn.mono {S S' t x y} (h : EvalIn S t x y) (le : S ≤ S') : EvalIn S' t x y := by
  induction h with
  | id h => exact .id (h.trans le)
  | nil h => exact .nil (h.trans le)
  | fst h => exact .fst (h.trans le)
  | snd h => exact .snd (h.trans le)
  | pair _ _ h a b => exact .pair a b (h.trans le)
  | comp _ _ a b => exact .comp a b
  | yes _ ne _ a b => exact .yes a ne b
  | no _ _ a b => exact .no a b
  | done _ a => exact .done a
  | again _ ne _ _ a b c => exact .again a ne b c

/-- Space is at most time. -/
theorem Eval.evalIn {t x y m S} (h : Eval t x y m) (le : x.size + m ≤ S) : EvalIn S t x y := by
  induction h with
  | id => exact .id (by omega)
  | nil => exact .nil (by omega)
  | fst => exact .fst (by omega)
  | snd => exact .snd (by omega)
  | pair hf hg a b => exact .pair (a (by omega)) (b (by omega)) ((hf.pair hg).size_le.trans le)
  | comp hg _ a b => have := hg.size_le; exact .comp (a (by omega)) (b (by omega))
  | yes _ ne _ a b => exact .yes (a (by omega)) ne (b (by omega))
  | no _ _ a b => exact .no (a (by omega)) (b (by omega))
  | done _ a => exact .done (a (by omega))
  | again _ ne hf _ a b c => have := hf.size_le; exact .again (a (by omega)) ne (b (by omega)) (c (by omega))

/-- The room on the stack that a term needs for trees of size `S`. -/
def Term.room (S : ℕ) : Term → ℕ
  | .id | .nil | .fst | .snd => 40 * S
  | .pair f g | .comp f g | .loop f g => f.room S + g.room S
  | .ite c f g => c.room S + f.room S + g.room S

theorem Term.le_room (t : Term) (S : ℕ) : 40 * S ≤ t.room S := by induction t <;> simp only [room] <;> omega

theorem Term.room_eq (t : Term) (S : ℕ) : t.room S = t.room 1 * S := by
  induction t <;> simp only [room, Nat.add_mul] <;> omega

theorem Stacks.main_le {m c : List Bool} {n h : ℕ} (hm : m.length + n ≤ h) (hc : c.length + n ≤ h) :
    ∀ k, ((⟨m, [], [], c⟩ : St).get k).length + n ≤ h := by
  rintro ⟨_ | _, _ | _⟩ <;> simp only [St.get, List.length_nil] <;> omega

theorem Stacks.Run.runIn {c m s n h} (r : Run c ⟨m, [], [], []⟩ s n) (le : m.length + n ≤ h) :
    RunIn h c ⟨m, [], [], []⟩ s := .of_run r (main_le le (by simp only [List.length_nil]; omega))

local macro "room" : tactic =>
  `(tactic| ((try simp only [List.length_append, Tree.length_word, List.length_cons, List.length_nil, Tree.size]); omega))

theorem Stacks.runIn_test_yes {t f b R s h} (ne : b ≠ Tree.nil) (le : R.length + 11 * b.size ≤ h)
    (r : RunIn h t ⟨R, [], [], []⟩ s) : RunIn h (test t f) ⟨b.word ++ R, [], [], []⟩ s := by
  cases b with
  | nil => exact absurd rfl ne
  | node l r' =>
    simp only [Tree.size] at le
    exact .ite (l := l.word ++ (r'.word ++ R)) true (main_le (by room) (by room)) (by simp [St.get, Tree.word])
      (((run_drop l _).runIn (by room)).seq (((run_drop r' _).runIn (by room)).seq r))

theorem Stacks.runIn_test_no {t f R s h} (le : R.length + 2 ≤ h) (r : RunIn h f ⟨R, [], [], []⟩ s) :
    RunIn h (test t f) ⟨Tree.nil.word ++ R, [], [], []⟩ s := .ite false (main_le (by room) (by room)) rfl r

theorem EvalIn.on {S t x y} (ev : EvalIn S t x y) {h : ℕ} (R : List Bool) (le : R.length + t.room S ≤ h) :
    RunIn h t.code ⟨x.word ++ R, [], [], []⟩ ⟨y.word ++ R, [], [], []⟩ := by
  have pos : 0 < S := lt_of_lt_of_le x.size_pos ev.size_le.1
  induction ev generalizing R with
  | id => simp only [Term.room] at le; exact Run.skip.runIn (by room)
  | nil => simp only [Term.room] at le; exact ((run_drop ..).seq .push).runIn (by room)
  | @fst x hx =>
    simp only [Term.room] at le
    cases x with
    | nil => exact (Run.no (s := ⟨Tree.nil.word ++ R, [], [], []⟩) (k := M) rfl .push).runIn (by room)
    | node l r =>
      simp only [Tree.size] at hx
      refine Run.runIn (Run.yes (l := l.word ++ (r.word ++ R)) ?_ ((run_swap ..).seq (run_drop ..))) (by room)
      simp [St.get, Tree.word]
  | @snd x hx =>
    simp only [Term.room] at le
    cases x with
    | nil => exact (Run.no (s := ⟨Tree.nil.word ++ R, [], [], []⟩) (k := M) rfl .push).runIn (by room)
    | node l r =>
      simp only [Tree.size] at hx
      refine Run.runIn (Run.yes (l := l.word ++ (r.word ++ R)) ?_ (run_drop ..)) (by room)
      simp [St.get, Tree.word]
  | @pair f g x y z hf hg _ ihf ihg =>
    simp only [Term.room] at le
    have := hf.size_le; have := hg.size_le; have := f.le_room S; have := g.le_room S
    rw [Tree.word, List.cons_append, List.append_assoc]
    exact ((run_dup x R).runIn (by room)).seq ((ihg _ (by room)).seq (((run_swap z x R).runIn (by room)).seq
      ((ihf _ (by room)).seq (Run.runIn .push (by room)))))
  | comp _ _ ihg ihf => simp only [Term.room] at le; exact (ihg _ (by room)).seq (ihf _ (by room))
  | @yes c f g x b z hc ne _ ihc ihf =>
    simp only [Term.room] at le
    have := hc.size_le; have := f.le_room S
    exact ((run_dup x R).runIn (by room)).seq ((ihc _ (by room)).seq (runIn_test_yes ne (by room) (ihf _ (by room))))
  | @no c f g x z hc _ ihc ihg =>
    simp only [Term.room] at le
    have := hc.size_le; have := f.le_room S
    exact ((run_dup x R).runIn (by room)).seq ((ihc _ (by room)).seq (runIn_test_no (by room) (ihg _ (by room))))
  | @done c f x hc ihc =>
    simp only [Term.room] at le
    have := hc.size_le; have := f.le_room S
    exact .done (((run_dup x R).runIn (by room)).seq ((ihc _ (by room)).seq
      (runIn_test_no (by room) (Run.skip.runIn (by room))))) (main_le (by room) (by room)) rfl
  | @again c f x b y z hc ne _ _ ihc ihf ihl =>
    have rest := ihl R le
    simp only [Term.room] at le
    have := hc.size_le; have := f.le_room S
    exact .again (s₁ := ⟨x.word ++ R, [], [], [true]⟩) true (((run_dup x R).runIn (by room)).seq ((ihc _ (by room)).seq
      (runIn_test_yes ne (by room) (Run.runIn .push (by room))))) (main_le (by room) (by room)) rfl (ihf R (by room)) rest

theorem Tree.length_lt_size_ofBits (x : List Bool) : x.length < (Tree.ofBits x).size := by
  simpa [Tree.ofBits] using Tree.length_lt_size_ofList (x.map Tree.ofBool)

theorem Stacks.runIn_main {t : Term} {x y : List Bool} {S : ℕ} (ev : EvalIn S t (.ofBits x) (.ofBits y)) :
    RunIn (t.room S) (main t) ⟨[], [], x, []⟩ ⟨[], [], y, []⟩ := by
  have := ev.size_le; have := t.le_room S; have := Tree.length_lt_size_ofBits x; have := Tree.length_lt_size_ofBits y
  have r₁ := run_moveBA x [] [] []
  have r₂ := run_readAll x.reverse []
  have r₃ := ev.on (h := t.room S) [] (by simp)
  have r₄ := run_writeAll y []
  have r₅ := run_moveAB y.reverse [] [] []
  simp only [List.append_nil, List.reverse_reverse, List.length_reverse] at r₁ r₂ r₃ r₄ r₅
  refine .seq (.of_run r₁ ?_) (.seq (.of_run .push ?_) (.seq (.of_run r₂ ?_) (r₃.seq (.seq (.of_run r₄ ?_) (.of_run r₅ ?_)))))
  all_goals
    rintro ⟨_ | _, _ | _⟩ <;> simp only [St.get, St.set, List.length_nil, List.length_cons, List.length_reverse,
      Tree.length_word, show (Tree.ofBits []).size = 1 from rfl] <;> omega

/-- **The machine of a term.** Whenever the term turns the string `x` into the string `y`, so does the machine. -/
theorem Term.exists_machine (t : Term) : ∃ (T : TuringMachine) (c : ℕ),
    (∀ x y m, Eval t (.ofBits x) (.ofBits y) m → T.Outputs x y (1000 * (x.length + m + 1) ^ 2)) ∧
    ∀ x y S, EvalIn S t (.ofBits x) (.ofBits y) → (∃ n, T.Outputs x y n) ∧ T.UsesSpace x (c * S) := by
  obtain ⟨T, hT⟩ := (main t).exists_runBy
  refine ⟨T, t.room 1, fun x y m ev => ?_, fun x y S ev => ?_⟩
  · refine (hT.time (run_main (N := 4 * (x.length + m + 1)) ev (by omega))).mono ?_
    have := ev.size_le; have := Tree.size_ofBits_le x; have := Tree.length_lt_size_ofBits y
    have h₁ : m * (60 * (4 * (x.length + m + 1))) ≤ 240 * (x.length + m + 1) ^ 2 :=
      (Nat.mul_le_mul_right _ (show m ≤ x.length + m + 1 by omega)).trans_eq (by ring)
    have h₂ : x.length + m + 1 ≤ (x.length + m + 1) ^ 2 := Nat.le_self_pow (by decide) _
    omega
  · have := ev.size_le; have := t.le_room S; have := Tree.length_lt_size_ofBits x; have := Tree.length_lt_size_ofBits y
    exact t.room_eq S ▸ hT.space (runIn_main ev) (by omega) (by omega)

/-- The same for any trees, written in preorder. -/
theorem Term.exists_machine_word (t : Term) : ∃ T : TuringMachine,
    ∀ x y m, Eval t x y m → T.Outputs x.word y.word (200 * (x.size + m) ^ 2) := by
  obtain ⟨T, hT⟩ := (move B A ;; move A M ;; t.code ;; take true false ;; move A B).exists_runBy
  refine ⟨T, fun x y m ev => ?_⟩
  have r₁ := run_moveBA x.word [] [] []
  have r₂ := run_moveAM x.word.reverse [] [] []
  have r₃ := ev.on le_rfl []
  have r₄ := run_take true false y [] [] []
  have r₅ := run_moveAB y.word.reverse [] [] []
  simp only [sel, Bool.cond_true, Bool.cond_false, List.append_nil, List.reverse_reverse, List.length_reverse] at r₁ r₂ r₃ r₄ r₅
  refine (hT.time (r₁.seq (r₂.seq (r₃.seq (r₄.seq r₅))))).mono ?_
  have := ev.size_le; have := x.size_pos
  have h₁ : m * (60 * (x.size + m)) ≤ 60 * (x.size + m) ^ 2 :=
    (Nat.mul_le_mul_right _ (Nat.le_add_left m x.size)).trans_eq (by ring)
  have h₂ : x.size + m ≤ (x.size + m) ^ 2 := Nat.le_self_pow (by decide) _
  simp only [Tree.length_word]
  omega

/-- The machine of a loop that need not end. It halts if the loop ends, and if it halts, then the trees that the loop
passes through are bounded in size. -/
theorem Term.exists_loop_machine (init c f : Term) : ∃ T : TuringMachine,
    ∀ (x : List Bool) (σ : ℕ → Tree) (n : ℕ), (∃ m, Eval init (.ofBits x) (σ 0) m) →
      (∀ i < n, (∃ b m, Eval c (σ i) b m ∧ b ≠ .nil) ∧ ∃ m, Eval f (σ i) (σ (i + 1)) m) →
      ((∃ m, Eval c (σ n) .nil m) → ∃ t, T.Outputs x [] t) ∧ ∀ y t, T.Outputs x y t → (σ n).size ≤ t := by
  let body : Cmd := .loop (dup ;; c.code ;; test (.push C true) drop) C f.code .skip
  obtain ⟨T, hT⟩ := ((move B A ;; .push M false ;; readAll ;; init.code) ;; body).exists_runBy
  refine ⟨T, fun x σ n ⟨m, ev⟩ go => ?_⟩
  have r₁ := run_moveBA x [] [] []
  have r₂ := run_readAll x.reverse []
  have r₃ := ev.on le_rfl []
  simp only [List.append_nil, List.reverse_reverse] at r₁ r₂
  rw [List.append_nil] at r₃
  have start := r₁.seq (.seq (.push (k := M) (b := false)) (r₂.seq r₃))
  let st (i : ℕ) : St := ⟨(σ i).word ++ [], [], [], []⟩
  have rest (j i) (h : i + j = n) : Visits body (st i) (st n) ∧
      ((∃ m, Eval c (σ n) .nil m) → ∃ t, Run body (st i) ⟨[], [], [], []⟩ t) := by
    induction j generalizing i with
    | zero =>
      obtain rfl : i = n := h
      exact ⟨.here, fun ⟨m, stop⟩ =>
        ⟨_, .done ((run_dup ..).seq ((stop.on le_rfl _).seq (run_test_no (run_drop ..)))) rfl⟩⟩
    | succ j ih =>
      obtain ⟨⟨b, _, hc, ne⟩, _, hf⟩ := go i (by omega)
      obtain ⟨v, r⟩ := ih (i + 1) (by omega)
      have test := (run_dup (σ i) []).seq ((hc.on le_rfl _).seq (run_test_yes (f := drop) ne (.push (k := C) (b := true))))
      exact ⟨.again test rfl (hf.on le_rfl []) v, fun stop =>
        let ⟨_, r⟩ := r stop
        ⟨_, .again true test rfl (hf.on le_rfl []) r⟩⟩
  obtain ⟨v, r⟩ := rest n 0 (by omega)
  exact ⟨fun stop => let ⟨_, r⟩ := r stop; ⟨_, hT.time (start.seq r)⟩, fun y t o => by
    simpa [st, Tree.length_word] using hT.visits (.right start v) o⟩

end Complexity
