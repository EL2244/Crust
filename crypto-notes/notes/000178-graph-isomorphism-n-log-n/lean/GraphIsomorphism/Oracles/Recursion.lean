import GraphIsomorphism.Oracles.Loops

/-!
# Recursion

Suppose that every problem can be solved for less than its price, if all the others can be had at their prices. Then
every problem can be solved at its price. This rule takes the place of counting the nodes of a recursion tree (Lemma
11.8).

The machine behind it keeps a table of solved problems. It starts from the given problem and follows the missing
answers, which get cheaper and cheaper, to a problem that it can solve. It enters that one in the table and starts
again.
-/

noncomputable section

namespace GraphIsomorphism

open Complexity Finset

namespace Recursion

variable {T : Type} [DecidableEq T] {f : T → Tree}

/-- A problem with its solution. -/
abbrev Solved (f : T → Tree) : Type := Σ q, {t // t = f q}

/- An attempt at a problem names a question to the outer oracle, or names another problem, or gives the solution. -/
variable (attempt : ∀ q, List (Solved f) → (Tree ⊕ T) ⊕ {t // t = f q}) (root : T)

/-- One step of the machine, whose state is the table and the problem at hand. -/
def advance (s : List (Solved f) × T) : List (Solved f) × T :=
  (attempt s.2 s.1).elim (fun x => x.elim (fun _ => s) fun q => (s.1, q))
    fun t => if s.2 = root then s else (⟨s.2, t⟩ :: s.1, root)

/-- What the machine reports when it has stopped. -/
def outcome (s : List (Solved f) × T) : Tree ⊕ Tree :=
  (attempt s.2 s.1).elim (fun x => .inl (x.elim (fun t => t) fun _ => .nil)) fun t => .inr t.1

theorem length_advance (n : ℕ) : ((advance attempt root)^[n] ([], root)).1.length ≤ n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    generalize (advance attempt root)^[n] ([], root) = s at ih
    unfold advance
    rcases attempt s.2 s.1 with (_ | _) | _
    · exact Nat.le_succ_of_le ih
    · exact Nat.le_succ_of_le ih
    · rw [Sum.elim_inr]
      split
      exacts [Nat.le_succ_of_le ih, Nat.succ_le_succ ih]

/-- The machine stays inside a set `R` that is closed under calls. So it soon stops, with the solution or with a
question to the outer oracle. -/
theorem outcome_advance {R : Finset T} {price : T → ℕ} {b : ℕ} {Good : Tree → Prop} (le : ∀ q, price q ≤ b)
    (inner : ∀ q ∈ R, ∀ table q', attempt q table = .inl (.inr q') →
      q' ∈ R ∧ price q' < price q ∧ ∀ k ∈ table, k.1 ≠ q')
    (outer : ∀ q ∈ R, ∀ table t, attempt q table = .inl (.inl t) → Good t) (hroot : root ∈ R) (n : ℕ) :
    ∀ s : List (Solved f) × T, s.2 ∈ R → (∀ k ∈ s.1, k.1 ≠ s.2 ∧ k.1 ≠ root) →
      #{q ∈ R | ∀ k ∈ s.1, k.1 ≠ q} * (b + 1) + price s.2 < n →
      outcome attempt ((advance attempt root)^[n] s) = .inr (f root) ∨
        ∃ t, Good t ∧ outcome attempt ((advance attempt root)^[n] s) = .inl t := by
  induction n with
  | zero => exact fun _ _ _ h => absurd h (Nat.not_lt_zero _)
  | succ n ih =>
    intro s mem new lt
    rcases h : attempt s.2 s.1 with (t | q) | t
    · rw [Function.iterate_fixed (by simp [advance, h])]
      exact .inr ⟨t, outer _ mem _ _ h, by simp [outcome, h]⟩
    · obtain ⟨mem', cheaper, new'⟩ := inner _ mem _ _ h
      rw [Function.iterate_succ_apply, show advance attempt root s = (s.1, q) by simp [advance, h]]
      exact ih _ mem' (fun k hk => ⟨new' k hk, (new k hk).2⟩) (by dsimp only; omega)
    · by_cases done : s.2 = root
      · rw [Function.iterate_fixed (by rw [advance, h, Sum.elim_inr, ite_eq_left done])]
        exact .inl (by rw [outcome, h, Sum.elim_inr, t.2, done])
      rw [Function.iterate_succ_apply,
        show advance attempt root s = (⟨s.2, t⟩ :: s.1, root) by rw [advance, h, Sum.elim_inr, ite_eq_right done]]
      refine ih _ hroot (List.forall_mem_cons.2 ⟨⟨done, done⟩, fun k hk => ⟨(new k hk).2, (new k hk).2⟩⟩) ?_
      have fewer : #{q ∈ R | ∀ k ∈ (⟨s.2, t⟩ :: s.1 : List (Solved f)), k.1 ≠ q} < #{q ∈ R | ∀ k ∈ s.1, k.1 ≠ q} :=
        card_lt_card ⟨fun q hq => mem_filter.2 ((mem_filter.1 hq).imp_right fun h => (List.forall_mem_cons.1 h).2),
          fun sub => (mem_filter.1 (sub (mem_filter.2 ⟨mem, fun k hk => (new k hk).1⟩))).2 _ List.mem_cons_self rfl⟩
      have step := Nat.mul_le_mul_right (b + 1) fewer
      have := le root
      rw [Nat.succ_mul] at step
      dsimp only
      omega

/-- Everything that a problem calls, directly or not, has a total price below that of the problem. Problems are counted
at the price one here, and questions to the outer oracle at their own prices. -/
theorem exists_closed {own : Tree → ℕ} {price : T → ℕ} {needs : T → Finset (Tree ⊕ T)}
    (cheaper : ∀ q, ∑ x ∈ needs q, x.elim own price < price q) (x : Tree ⊕ T) :
    ∃ R : Finset (Tree ⊕ T), x ∈ R ∧ (∀ q, .inr q ∈ R → needs q ⊆ R) ∧
      ∑ y ∈ R, y.elim own (fun _ => 1) ≤ x.elim own price := by
  induction h : x.elim own price using Nat.strongRecOn generalizing x with
  | ind n ih =>
    subst h
    obtain t | q := x
    · exact ⟨{.inl t}, by simp, by simp, by simp⟩
    choose! R mem closed le using fun x (hx : x ∈ needs q) =>
      ih _ ((single_le_sum (fun _ _ => Nat.zero_le _) hx).trans_lt (cheaper q)) x rfl
    refine ⟨{.inr q} ∪ (needs q).sup R, by simp, fun q' hq => Subset.trans ?_ subset_union_right,
      (sum_union_le ..).trans ?_⟩
    · obtain h | h := mem_union.1 hq
      · cases mem_singleton.1 h
        exact fun x hx => mem_sup.2 ⟨x, hx, mem x hx⟩
      · obtain ⟨x, hx, h⟩ := mem_sup.1 h
        exact (closed x hx _ h).trans (le_sup hx)
    · rw [sum_singleton, Sum.elim_inr, Nat.one_add_le_iff]
      exact ((apply_sup_le_sum (f := fun R : Finset (Tree ⊕ T) => ∑ y ∈ R, y.elim own fun _ => 1) sum_empty
        (sum_union_le ..) _).trans (sum_le_sum le)).trans_lt (cheaper q)

/-- The oracle `O`, which now also solves the problems. -/
def withSolver [Coded T] (O : Oracle) (f : T → Tree) (cost : T → ℕ) : Oracle where
  allowed := {t | ∃ x : Tree ⊕ T, enc x = t ∧ ∀ q, x = .inl q → q ∈ O.allowed}
  answer := Function.extend (enc : Tree ⊕ T → Tree) (Sum.elim O.answer f) id
  price := Function.extend (enc : Tree ⊕ T → Tree) (Sum.elim O.price cost) fun _ => 0

omit [DecidableEq T] in
theorem withSolver_enc [Coded T] (O : Oracle) (f : T → Tree) (price : T → ℕ) (x : Tree ⊕ T) :
    (withSolver O f price).answer (enc x) = x.elim O.answer f ∧
      (withSolver O f price).price (enc x) = x.elim O.price price :=
  ⟨enc_injective.extend_apply .., enc_injective.extend_apply (Sum.elim O.price price) (fun _ => 0) x⟩

section
variable {α : Type} {O : α → Oracle} {e : α → Tree} {T : α → Type} [∀ a, Coded (T a)] {f : ∀ a, T a → Tree}

/-- The machine runs in polynomial time. -/
theorem ptime_outcome [∀ a, DecidableEq (T a)] {root : ∀ a, T a} {n : α → ℕ}
    {attempt : ∀ a q, List (Solved (f a)) → (Tree ⊕ T a) ⊕ {t // t = f a q}} (hT : Bounded e T)
    (small : Bounded e fun a => Solved (f a)) (hroot : PTime e root) (hn : PTime e n)
    (h : PTime (ext e fun a => List (Solved (f a)) × T a) fun p => attempt p.1 p.2.2 p.2.1) :
    PTime e fun a => outcome (attempt a) ((advance (attempt a) (root a))^[n a] ([], root a)) := by
  obtain ⟨b, hb, le⟩ := (small.list hn.pbound).prod hT
  have step : PTime (ext e fun a => List (Solved (f a)) × T a) fun p => advance (attempt p.1) (root p.1) p.2 :=
    h.sumElim (by ptime) (by ptime)
  have last : PTime (ext e fun a => List (Solved (f a)) × T a) fun p => outcome (attempt p.1) p.2 :=
    h.sumElim (by ptime) (by ptime)
  exact PTime.subst (f := fun a => outcome (attempt a)) last
    (.iterate_of_small (f := fun a => advance (attempt a) (root a)) step hn (.pair .nil hroot) hb fun a i hi =>
      le a (⟨_, (length_advance (attempt a) (root a) i).trans hi⟩, _))

/-- The rule, for solutions that are given by their codes. -/
theorem of_withSolver {price : ∀ a, T a → ℕ} {b : α → ℕ} (hT : Bounded e T) (small : Bounded e fun a => Solved (f a))
    (hb : PTime e b) (le : ∀ a q, price a q ≤ b a) (pos : ∀ a q, 0 < price a q)
    (h : Computes (fun p => withSolver (O p.1) (f p.1) (price p.1)) (ext e T) (fun p => price p.1 p.2 - 1)
      fun p => f p.1 p.2) :
    Computes (fun p => O p.1) (ext e T) (fun p => price p.1 p.2) fun p => f p.1 p.2 := by
  classical
  obtain ⟨A, hA, leads⟩ := h
  choose needed ok cost spec using leads
  let all (a) (asked : List Tree) (table : List (Solved (f a))) : List Tree :=
    asked.map (fun t => enc (.inl t : Tree ⊕ T a)) ++ table.map fun k => enc (.inr k.1 : Tree ⊕ T a)
  let needs (a) (q : T a) : Finset (Tree ⊕ T a) := (needed ⟨a, q⟩).preimage enc enc_injective.injOn
  -- Read each question of an attempt as an outer question or a problem.
  have ex (a asked q table) : ∃ r : (Tree ⊕ T a) ⊕ {t // t = f a q}, enc r = enc (A ⟨a, q⟩ (all a asked table)) ∧
      ∀ x, r = .inl x → x ∈ needs a q ∧ enc x ∉ all a asked table ∧ ∀ t, x = .inl t → t ∈ (O a).allowed := by
    obtain h | ⟨t, mem, new, h⟩ := spec ⟨a, q⟩ (all a asked table)
    · exact ⟨.inr ⟨_, rfl⟩, by rw [h]; rfl, nofun⟩
    · obtain ⟨x, rfl, allowed⟩ := ok _ t mem
      exact ⟨.inl x, by rw [h]; rfl, fun _ eq => Sum.inl.inj eq ▸ ⟨mem_preimage.2 mem, new, allowed⟩⟩
  choose attempt same names using ex
  refine ⟨fun p asked => outcome (attempt p.1 asked)
    ((advance (attempt p.1 asked) p.2)^[(b p.1 + 1) * (b p.1 + 1)] ([], p.2)), ?_, fun ⟨a, root⟩ => ?_⟩
  · have base : PTree (withTable (fun p => O p.1) (ext e T)) fun p => e p.1.1 := PTree.self.fst.fst
    refine ptime_outcome (attempt := fun p : (Σ a, T a) × List Tree => attempt p.1.1 p.2) (hT.pull _ base)
      (small.pull _ base) PTree.self.fst.snd ((hb.succ.mulNat hb.succ).pull _ base) ?_
    let E := ext (withTable (fun p => O p.1) (ext e T)) fun p => List (Solved (f p.1.1)) × T p.1.1
    have given : PTime E fun p => (O p.1.1.1).table p.1.2 := PTree.self.fst.snd
    have outer : PTime E fun p => ((O p.1.1.1).table p.1.2).map fun r => (Complexity.Tree.node .nil r.1, r.2) :=
      PTime.map given (((PTree.const .nil).node PTree.self.snd.fst).node PTree.self.snd.snd)
    have inner : PTime E fun p => p.2.1.map fun k => (enc (.inr k.1 : Tree ⊕ T p.1.1.1), k.2.1) :=
      PTime.map PTime.var.fst (((PTree.const _).node PTree.self.snd.fst).node PTree.self.snd.snd)
    have table : PTime E fun p => (withSolver (O p.1.1.1) (f p.1.1.1) (price p.1.1.1)).table (all _ p.1.2 p.2.1) :=
      (outer.append inner).congr fun p => by
        simp only [Oracle.table, all, List.map_append, List.map_map]
        congr 1 <;> refine List.map_congr_left fun k _ => Prod.ext rfl ((withSolver_enc _ _ (price _) _).1.trans ?_)
        exacts [rfl, k.2.2.symm]
    exact PTree.congr (hA.pull (e' := E) (fun p => (⟨p.1.1.1, p.2.2⟩, all _ p.1.2 p.2.1))
      ((PTree.self.fst.fst.fst.node PTree.self.snd.snd).node table)) fun p => same ..
  obtain ⟨R, mem, closed, total⟩ := exists_closed (own := (O a).price) (price := price a) (needs := needs a)
    (fun q => by
      refine Nat.lt_of_le_sub_one (pos a q) (le_trans ?_ (cost ⟨a, q⟩))
      refine le_trans ?_ (sum_le_sum_of_subset (s := (needs a q).image enc)
        (image_subset_iff.2 fun _ => mem_preimage.1))
      rw [sum_image fun _ _ _ _ h => enc_injective h]
      exact sum_le_sum fun x _ => (withSolver_enc ..).2.ge) (.inr root)
  rw [sum_sum_eq_sum_toLeft_add_sum_toRight] at total
  replace total : ∑ t ∈ R.toLeft, (O a).price t + #R.toRight ≤ price a root := by simpa using total
  refine ⟨{t ∈ R.toLeft | t ∈ (O a).allowed}, fun t ht => (mem_filter.1 ht).2,
    (sum_le_sum_of_subset (filter_subset ..)).trans (Nat.le_of_add_right_le total), fun asked => ?_⟩
  refine (outcome_advance (attempt a asked) root (R := R.toRight)
    (Good := fun t => t ∈ {t ∈ R.toLeft | t ∈ (O a).allowed} ∧ t ∉ asked) (le a) ?_ ?_ (mem_toRight.2 mem) _ ([], root)
    (mem_toRight.2 mem) nofun ?_).imp_right fun ⟨t, good, h⟩ => ⟨t, good.1, good.2, h⟩
  · intro q hq table q' h
    obtain ⟨need, new, -⟩ := names _ _ _ _ _ h
    refine ⟨mem_toRight.2 (closed q (mem_toRight.1 hq) need), Nat.lt_of_le_sub_one (pos a q) ?_, fun k hk eq =>
      new (List.mem_append_right _ (List.mem_map.2 ⟨k, hk, by rw [eq]⟩))⟩
    exact (withSolver_enc (O a) (f a) (price a) (.inr q')).2.ge.trans
      ((single_le_sum (fun _ _ => Nat.zero_le _) (mem_preimage.1 need)).trans (cost ⟨a, q⟩))
  · intro q hq table t h
    obtain ⟨need, new, allowed⟩ := names _ _ _ _ _ h
    exact ⟨mem_filter.2 ⟨mem_toLeft.2 (closed q (mem_toRight.1 hq) need), allowed t rfl⟩,
      fun h => new (List.mem_append_left _ (List.mem_map.2 ⟨t, h, rfl⟩))⟩
  · have few : #R.toRight ≤ b a := (Nat.le_of_add_left_le total).trans (le a root)
    rw [Nat.succ_mul (b a)]
    exact Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_right _ ((card_filter_le ..).trans few))
      (Nat.lt_succ_of_le (le a root))

end

end Recursion

/-- A single question. -/
theorem Computes.ask {α : Type} {O : α → Oracle} {e q : α → Tree} (hq : PTime e q) (ok : ∀ a, q a ∈ (O a).allowed) :
    Computes O e (fun a => (O a).price (q a)) fun a => (O a).answer (q a) := by
  refine ⟨fun a asked => (((O a).table asked).find? fun r => r.1 = q a).elim (.inl (q a)) fun r => .inr r.2, ?_,
    fun a => ⟨{q a}, by simpa using ok a, by simp, fun asked => ?_⟩⟩
  · have : PTime (withTable O e) fun p => (O p.1).table p.2 := PTree.self.snd
    have : PTime (withTable O e) fun p => q p.1 := hq.pull _ PTree.self.fst
    ptime
  · induction asked with
    | nil => simp [Oracle.table]
    | cons t asked ih =>
      by_cases h : t = q a
      · simp [Oracle.table, h]
      · simpa [Oracle.table, h, Ne.symm h] using ih

/-- **Recursion.** To solve every problem of some kind at its price, it is enough to solve it for less, with a
subroutine that solves every such problem at its price. -/
theorem Computes.recursion {α : Type} {O : α → Oracle} {e : α → Tree} {Q : α → Type} [∀ a, Coded (Q a)]
    {kind : ∀ a, Q a → Prop} {β : With kind → Type} [∀ p, Coded (β p)] {f : ∀ p, β p} {price : With kind → ℕ}
    {b : α → ℕ} (problems : Small e kind) (solutions : PSize (fun p : With kind => e p.1.1) f) (time : PBound e b)
    (le : ∀ p, price p ≤ b p.1.1) (pos : ∀ p, 0 < price p)
    (step : ∀ O' : α → Oracle, (∀ a, (O' a).Extends (O a)) →
      Computes (fun p => O' p.1.1) (sub (ext e Q) fun p => kind p.1 p.2) price f →
      Computes (fun p => O' p.1.1) (sub (ext e Q) fun p => kind p.1 p.2) (fun p => price p - 1) f) :
    Computes (fun p => O p.1.1) (sub (ext e Q) fun p => kind p.1 p.2) price f := by
  let T (a : α) := {q // kind a q}
  let at' (a) (q : T a) : With kind := ⟨⟨a, q.1⟩, q.2⟩
  let O' (a) := Recursion.withSolver (O a) (fun q => enc (f (at' a q))) fun q => price (at' a q)
  let question (p : With kind) : Tree := enc (.inr ⟨p.1.2, p.2⟩ : Tree ⊕ T p.1.1)
  have ask : Computes (fun p => O' p.1.1) (sub (ext e Q) fun p => kind p.1 p.2) price f := by
    have spec (p : With kind) := Recursion.withSolver_enc (O p.1.1) (fun q => enc (f (at' p.1.1 q)))
      (fun q => price (at' p.1.1 q)) (.inr ⟨p.1.2, p.2⟩)
    have hq : PTime (sub (ext e Q) fun p => kind p.1 p.2) question := (PTree.const _).node PTree.self.snd
    have ask := Computes.ask (O := fun p : With kind => O' p.1.1) hq fun p => ⟨.inr ⟨p.1.2, p.2⟩, rfl, nofun⟩
    exact .recode (ask.mono fun p => (spec p).2.le) fun p => (spec p).1.symm
  have cheaper := step O' (fun a q => ⟨fun h => ⟨.inl q, rfl, fun _ eq => Sum.inl.inj eq ▸ h⟩,
    Recursion.withSolver_enc (T := T a) _ _ _ (.inl q)⟩) ask
  obtain ⟨b', hb', le'⟩ := time.exists_ptime
  have small : Bounded e fun a => Recursion.Solved fun q => enc (f (at' a q)) := by
    obtain ⟨k, hk, le⟩ := problems
    obtain ⟨c, hc⟩ := solutions
    refine ⟨_, (hk.add ((PBound.size.add (.const 1)).pow c)).add (.const 1), ?_⟩
    rintro a ⟨q, _, rfl⟩
    exact Nat.succ_le_succ (Nat.add_le_add (le a q) (hc (at' a q)))
  exact ((Recursion.of_withSolver (O := O) (price := fun a q => price (at' a q)) problems small hb'
    (fun a q => (le _).trans (le' a)) (fun _ _ => pos _)
    ((cheaper.pull (fun p : Σ a, T a => at' p.1 p.2) .self).recode fun _ => rfl)).pull
      (fun p : With kind => ⟨p.1.1, p.1.2, p.2⟩) .self).recode fun _ => rfl

end GraphIsomorphism
