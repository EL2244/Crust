import QueryTrace
open Finset QueryDatabase
namespace FeedForward

/-- The rules of Section A. An input of H has a class, and a challenge input has none. A pointer is a class with
a digest. An input has at most two pointers of one class, and an input of H has none of its own class. -/
structure Rules (Y X Cl Dg : Type*) [Fintype X] [DecidableEq Cl] where
  (cls : Y → Option Cl) (ptr : Y → Finset (Cl × Dg)) (dig : X → Dg) (η : ℝ)
  (two : ∀ y c, ((ptr y).filter fun p => p.1 = c).card ≤ 2)
  (low : ∀ y c, cls y = some c → ∀ p ∈ ptr y, p.1 ≠ c)
  (unif : ∀ d, Dens (fun x => dig x = d) η) (η0 : 0 ≤ η)

variable {Y X Cl Dg : Type*} [Fintype X] [DecidableEq Cl] [DecidableEq Y] (R : Rules Y X Cl Dg)
namespace Rules

/-- The input y links to the entry at z. -/
def Link (D : Y → Option X) (y z : Y) : Prop := ∃ c x, R.cls z = some c ∧ D z = some x ∧ (c, R.dig x) ∈ R.ptr y

open Classical in
/-- The entries reached from y by following links. -/
noncomputable def closure (D : Y → Option X) (y : Y) : Y → Option X :=
  fun z => if Relation.TransGen (R.Link D) y z then D z else none

/-- Two entries of one class with one digest. -/
def Collision (D : Y → Option X) : Prop :=
  ∃ y z c x x', y ≠ z ∧ R.cls y = some c ∧ R.cls z = some c ∧ D y = some x ∧ D z = some x' ∧ R.dig x = R.dig x'

/-- An edge: challenge inputs as its support, and a predicate that reads their answers and closures. -/
structure Edge where
  (supp : Set Y) (chal : ∀ y ∈ supp, R.cls y = none) (pred : (supp → X × (Y → Option X)) → Prop)

variable {R}
def Edge.Holds (e : R.Edge) (D : Y → Option X) : Prop :=
  ∃ a : e.supp → X, (∀ y : e.supp, D y = some (a y)) ∧ e.pred fun y => (a y, R.closure D y)

def Bad (E : Set R.Edge) (D : Y → Option X) : Prop := R.Collision D ∨ ∃ e ∈ E, e.Holds D

/-- The answer x at y equals the digest of an entry of its class, or the content of a pointer of its class. -/
def Target (D : Y → Option X) (y : Y) (x : X) : Prop :=
  ∃ c, R.cls y = some c ∧ ∃ z x', D z = some x' ∧ (R.cls z = some c ∧ R.dig x' = R.dig x ∨ (c, R.dig x) ∈ R.ptr z)

/-- A new entry that hits no target changes the closure of no entry. -/
theorem closure_update {D : Y → Option X} {y x} (hy : D y = none) (h : ¬ R.Target D y x) {w} (hw : (D w).isSome) :
    R.closure (Function.update D y (some x)) w = R.closure D w := by
  have ne : ∀ {z x'}, D z = some x' → z ≠ y := fun hz e => by simp [e, hy] at hz
  have back : ∀ {u z}, (D u).isSome → R.Link (Function.update D y (some x)) u z → R.Link D u z := by
    rintro u z hu ⟨c, x', h1, h2, h3⟩
    by_cases e : z = y
    · subst e
      obtain ⟨xu, hxu⟩ := Option.isSome_iff_exists.mp hu
      obtain rfl : x = x' := by simpa using h2
      exact absurd ⟨c, h1, u, xu, hxu, .inr h3⟩ h
    · exact ⟨c, x', h1, by simpa [Function.update_of_ne e] using h2, h3⟩
  have some : ∀ {u z}, R.Link D u z → (D z).isSome := fun ⟨_, _, _, h2, _⟩ => by simp [h2]
  have last : ∀ {z}, Relation.TransGen (R.Link D) w z → (D z).isSome := fun t => by
    cases t with
    | single l => exact some l
    | tail _ l => exact some l
  have iff : ∀ z, Relation.TransGen (R.Link (Function.update D y (.some x))) w z ↔
      Relation.TransGen (R.Link D) w z := by
    have forth : ∀ {u z}, R.Link D u z → R.Link (Function.update D y (.some x)) u z :=
      fun ⟨c, x', h1, h2, h3⟩ => ⟨c, x', h1, by rw [Function.update_of_ne (ne h2), h2], h3⟩
    refine fun z => ⟨fun t => ?_, fun t => ?_⟩
    · induction t with
      | single l => exact .single (back hw l)
      | tail _ l ih => exact ih.tail (back (last ih) l)
    · induction t with
      | single l => exact .single (forth l)
      | tail _ l ih => exact ih.tail (forth l)
  funext z
  by_cases t : Relation.TransGen (R.Link D) w z
  · obtain ⟨x', hx⟩ := Option.isSome_iff_exists.mp (last t)
    rw [closure, closure, if_pos t, if_pos ((iff z).mpr t), Function.update_of_ne (ne hx)]
  · rw [closure, closure, if_neg t, if_neg fun a => t ((iff z).mp a)]

/-- A new entry that hits no target keeps a bad database bad. -/
theorem Bad.update {E : Set R.Edge} {D y x} (hy : D y = none) (h : ¬ R.Target D y x) (b : Bad E D) :
    Bad E (Function.update D y (some x)) := by
  have keep : ∀ {z x'}, D z = some x' → Function.update D y (some x) z = some x' := fun hz => by
    rw [Function.update_of_ne (fun e => by simp [e, hy] at hz), hz]
  rcases b with ⟨u, z, c, a, a', n, h1, h2, h3, h4, h5⟩ | ⟨e, he, a, ha, hp⟩
  · exact .inl ⟨u, z, c, a, a', n, h1, h2, keep h3, keep h4, h5⟩
  · refine .inr ⟨e, he, a, fun u => keep (ha u), ?_⟩
    rwa [funext fun u : e.supp => congrArg (a u, ·) (closure_update hy h (by simp [ha u]))]

/-- A new entry of H that hits no target keeps a good database good. -/
theorem Bad.of_update {E : Set R.Edge} {D y x c} (hc : R.cls y = some c) (hy : D y = none) (h : ¬ R.Target D y x)
    (b : Bad E (Function.update D y (some x))) : Bad E D := by
  rcases b with ⟨u, z, c', a, a', n, h1, h2, h3, h4, h5⟩ | ⟨e, he, a, ha, hp⟩
  · by_cases e : u = y
    · subst e
      rw [Function.update_of_ne n.symm] at h4
      obtain rfl : x = a := by simpa using h3
      exact absurd ⟨c', h1, z, a', h4, .inl ⟨h2, h5.symm⟩⟩ h
    rw [Function.update_of_ne e] at h3
    by_cases e' : z = y
    · subst e'
      obtain rfl : x = a' := by simpa using h4
      exact absurd ⟨c', h2, u, a, h3, .inl ⟨h1, h5⟩⟩ h
    rw [Function.update_of_ne e'] at h4
    exact .inl ⟨u, z, c', a, a', n, h1, h2, h3, h4, h5⟩
  · have old : ∀ u : e.supp, D u = some (a u) := fun u => by
      rw [← ha u, Function.update_of_ne fun e' => by simpa [e', hc] using e.chal u u.2]
    refine .inr ⟨e, he, a, old, ?_⟩
    rwa [funext fun u : e.supp => congrArg (a u, ·) (closure_update hy h (by simp [old u]))] at hp

variable [Fintype Y]
/-- Each entry offers at most two targets. -/
theorem target_dens (D : Y → Option X) (y : Y) {t : ℕ} (ht : size D ≤ t) : Dens (R.Target D y) (2 * t * R.η) := by
  classical
  have h0 := R.η0
  cases hc : R.cls y with
  | none => exact Dens.none (fun x ⟨c, h, _⟩ => by simp [hc] at h) (by positivity)
  | some c =>
    refine (Dens.union (univ.filter fun z => (D z).isSome) (e := 2 * R.η) (fun z x => ∃ x', D z = some x' ∧
      (R.cls z = some c ∧ R.dig x' = R.dig x ∨ (c, R.dig x) ∈ R.ptr z)) fun z hz => ?_).mono ?_ ?_
    · obtain ⟨x', hx⟩ := Option.isSome_iff_exists.mp (mem_filter.mp hz).2
      by_cases e : R.cls z = some c
      · refine (R.unif (R.dig x')).mono ?_ (by linarith)
        rintro x ⟨a, ha, ⟨-, h⟩ | h⟩
        · rw [← h, Option.some_inj.mp (ha.symm.trans hx)]
        · exact absurd rfl (R.low z c e _ h)
      · refine (Dens.union ((R.ptr z).filter fun p => p.1 = c) _ fun p _ => R.unif p.2).mono ?_ ?_
        · rintro x ⟨a, -, ⟨h, -⟩ | h⟩
          exacts [absurd h e, ⟨_, mem_filter.mpr ⟨h, rfl⟩, rfl⟩]
        · have : (((R.ptr z).filter fun p => p.1 = c).card : ℝ) ≤ 2 := by exact_mod_cast R.two z c
          gcongr
    · rintro x ⟨c', h, z, x', h1, h2⟩
      obtain rfl : c = c' := by simpa [hc] using h
      exact ⟨z, by simp [h1], x', h1, h2⟩
    · have : ((univ.filter fun z => (D z).isSome).card : ℝ) ≤ t := by exact_mod_cast ht
      nlinarith

/-- δ(t) bounds the probability that a new challenge input makes a good database of at most t entries bad. -/
def Density (E : Set R.Edge) (δ : ℕ → ℝ) : Prop :=
  ∀ D y t, size D ≤ t → ¬ Bad E D → D y = none → R.cls y = none →
    Dens (fun x => Bad E (Function.update D y (some x))) (δ t)

omit [Fintype Y] in
/-- Nothing links to a challenge input, so a new one changes no closure, its own included. -/
theorem closure_challenge {D : Y → Option X} {y x} (hc : R.cls y = none) (w) :
    R.closure (Function.update D y (some x)) w = R.closure D w := by
  have ne : ∀ {z c}, R.cls z = some c → z ≠ y := fun h e => by simp [e, hc] at h
  have : R.Link (Function.update D y (some x)) = R.Link D := by
    funext u z
    exact propext ⟨fun ⟨c, a, h1, h2, h3⟩ => ⟨c, a, h1, by rwa [Function.update_of_ne (ne h1)] at h2, h3⟩,
      fun ⟨c, a, h1, h2, h3⟩ => ⟨c, a, h1, by rwa [Function.update_of_ne (ne h1)], h3⟩⟩
  funext z
  by_cases t : Relation.TransGen (R.Link D) w z
  · obtain ⟨c, -, h, -⟩ : ∃ c a, R.cls z = some c ∧ D z = some a := by
      rcases t with ⟨c, a, h1, h2, -⟩ | ⟨-, c, a, h1, h2, -⟩ <;> exact ⟨c, a, h1, h2⟩
    rw [closure, closure, this, Function.update_of_ne (ne h)]
  · rw [closure, closure, this, if_neg t, if_neg t]

/-- The edges with one input each: the answer at y is lucky, given the closure of y. -/
def luckyEdges (lucky : Y → (Y → Option X) → X → Prop) : Set R.Edge :=
  {e | ∃ (y : Y) (hy : R.cls y = none), e = ⟨{y}, by simpa, fun v => lucky y (v ⟨y, rfl⟩).2 (v ⟨y, rfl⟩).1⟩}

/-- Such edges have the density of their lucky answers. -/
theorem density_lucky (lucky : Y → (Y → Option X) → X → Prop) (δ : ℝ) (h : ∀ y cl, Dens (lucky y cl) δ) :
    Density (R := R) (luckyEdges lucky) fun _ => δ := by
  refine fun D y _ _ g hy hc => (h y (R.closure D y)).mono ?_ le_rfl
  rintro x (⟨u, z, c, a, a', n, h1, h2, h3, h4, h5⟩ | ⟨_, ⟨u, hu, rfl⟩, a, ha, hp⟩)
  · rw [Function.update_of_ne fun e => by simp [e, hc] at h1] at h3
    rw [Function.update_of_ne fun e => by simp [e, hc] at h2] at h4
    exact absurd (.inl ⟨u, z, c, a, a', n, h1, h2, h3, h4, h5⟩) g
  · simp only [closure_challenge hc] at hp
    by_cases e : u = y
    · subst e
      rwa [show a ⟨u, rfl⟩ = x by simpa using (ha ⟨u, rfl⟩).symm] at hp
    · refine absurd (.inr ⟨_, ⟨u, hu, rfl⟩, a, ?_, hp⟩) g
      intro w
      rw [← ha w, Function.update_of_ne fun e' => e (w.2.symm.trans e')]

/-- The first flip probability of Lemma 1: good turns bad. -/
theorem good_to_bad {E : Set R.Edge} {δ} (hδ : Density E δ) {D y t} (ht : size D ≤ t) (g : ¬ Bad E D)
    (hy : D y = none) : Dens (fun x => Bad E (Function.update D y (some x))) (max (δ t) (2 * t * R.η)) := by
  cases hc : R.cls y with
  | none => exact (hδ D y t ht g hy hc).mono (fun _ h => h) (le_max_left _ _)
  | some c =>
    exact (target_dens D y ht).mono (fun x b => by_contra fun h => g (b.of_update hc hy h)) (le_max_right _ _)

/-- The second flip probability: bad turns good. -/
theorem bad_to_good {E : Set R.Edge} {D y t} (ht : size D ≤ t) (b : Bad E D) (hy : D y = none) :
    Dens (fun x => ¬ Bad E (Function.update D y (some x))) (2 * t * R.η) :=
  (target_dens D y ht).mono (fun _ g => by_contra fun h => g (b.update hy h)) le_rfl

omit [Fintype X] in
theorem size_lg (l : List (Y × X)) : size (lg l) ≤ l.length := by
  induction l with
  | nil => simp [size, lg]
  | cons p l ih => exact (size_update _ _ _).trans (Nat.succ_le_succ ih)

/-- Lemma 1(a). The tree T makes the adversary's queries and then the verifier's, so that its final database
contains the verifier's pairs. -/
theorem database_classical {E : Set R.Edge} {δ} (hδ : Density E δ) (empty : ¬ Bad E fun _ => none)
    (Win : List (Y × X) → Prop) (hW : ∀ l, Win l → Bad E (lg l)) (Q : ℕ) (T : DT Y X) (hQ : T.depthLE Q) :
    PrLe T Win (∑ t ∈ range Q, max (δ t) (2 * t * R.η)) := by
  have h0 := R.η0
  have := tr_lemma (fun l => Bad E (lg l)) (fun t => max (δ t) (2 * t * R.η))
    (fun t => le_max_of_le_right (by positivity)) Q empty (fun l y g hy => good_to_bad hδ (size_lg l) g hy)
    (fun l y x g hy => by simpa [lg, ← hy] using g) T hQ
  rw [prLe_iff] at *
  exact this.mono (fun G => hW _) le_rfl

variable (R) in
/-- The event E₀: some new answer hit a target. The last clause, a repeated query with another answer, does not
occur in a run. -/
def Early : List (Y × X) → Prop
  | [] => False
  | p :: l => Early l ∨ lg l p.1 = none ∧ R.Target (lg l) p.1 p.2 ∨ ∃ x, lg l p.1 = some x ∧ x ≠ p.2

/-- Lemma 1(c), the probability. -/
theorem early_bound (Q : ℕ) (T : DT Y X) (hQ : T.depthLE Q) : PrLe T R.Early (Q ^ 2 * R.η) := by
  have h0 := R.η0
  have := tr_lemma R.Early (fun t => 2 * t * R.η) (fun t => by positivity) Q (by simp [Early])
    (fun l y g hy => (target_dens (lg l) y (size_lg l)).mono (fun x h => by simpa [Early, g, hy] using h) le_rfl)
    (fun l y x g hy => by simp [Early, g, hy]) T hQ
  rw [prLe_iff] at *
  refine this.mono (fun _ h => h) ?_
  clear this hQ
  induction Q with
  | zero => simp
  | succ n ih => rw [sum_range_succ]; push_cast; nlinarith

omit [Fintype Y] in
/-- Lemma 1(c), the consequence: outside E₀ the closure of a query never changes after the query. -/
theorem closure_frozen (l l' : List (Y × X)) (h : ¬ R.Early (l' ++ l)) {w} (hw : (lg l w).isSome) :
    (lg (l' ++ l) w).isSome ∧ R.closure (lg (l' ++ l)) w = R.closure (lg l) w := by
  induction l' with
  | nil => exact ⟨hw, rfl⟩
  | cons p l' ih =>
    simp only [List.cons_append, Early, not_or, not_and, not_exists, not_not] at h
    obtain ⟨a, b⟩ := ih h.1
    simp only [List.cons_append, lg]
    cases e : lg (l' ++ l) p.1 with
    | none =>
      refine ⟨?_, (closure_update e (h.2.1 e) a).trans b⟩
      rwa [Function.update_of_ne fun e' => by simp [e', e] at a]
    | some x => rw [← h.2.2 x e, ← e, Function.update_eq_self]; exact ⟨a, b⟩
end Rules

/-- The rules hold for a binary tree of depth n with a challenge on its root. An input of H is a level with two
digests, which point to the level below; those of the lowest level are the leaves. -/
noncomputable def merkle (n : ℕ) (Dg : Type) [Fintype Dg] [DecidableEq Dg] [Nonempty Dg] :
    Rules ((Fin n × Dg × Dg) ⊕ Dg) Dg ℕ Dg where
  cls := Sum.elim (fun y => some (y.1 + 1)) fun _ => none
  ptr := Sum.elim (fun y => {(y.1.1, y.2.1), (y.1.1, y.2.2)}) fun r => {(n, r)}
  dig := id
  η := 1 / Fintype.card Dg
  two := by
    rintro (y | r) c
    · exact (card_filter_le _ _).trans card_le_two
    · exact (card_filter_le _ _).trans (by simp)
  low := by
    rintro (y | r) c h p hp
    · simp only [Sum.elim_inl, Option.some_inj, mem_insert, mem_singleton] at h hp
      rcases hp with rfl | rfl <;> simp [← h]
    · simp at h
  unif := dens_id
  η0 := by positivity
end FeedForward
#print axioms FeedForward.Rules.density_lucky
#print axioms FeedForward.Rules.good_to_bad
#print axioms FeedForward.Rules.bad_to_good
#print axioms FeedForward.Rules.database_classical
#print axioms FeedForward.Rules.early_bound
#print axioms FeedForward.Rules.closure_frozen
