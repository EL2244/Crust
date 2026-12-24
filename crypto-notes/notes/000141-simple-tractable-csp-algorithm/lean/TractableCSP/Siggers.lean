import TractableCSP.Siggers.Walks
import TractableCSP.Polymorphisms

/-!
# A Taylor polymorphism of arity 4 (for Remark 5.3)

The explicit bound on the level uses a theorem that the paper cites, of Siggers and of Kearnes, Marković and McKenzie: a
finite Taylor algebra has a term with s(a, r, e, a) = s(r, a, r, e). It follows from the loop lemma of Barto, Kozik and
Niven, which we prove as Barto and Kozik do. An aperiodic graph without a loop stays aperiodic on some proper subalgebra: on
an absorbing one if there is any, and otherwise on a class of the congruence from the absorption theorem.
-/

namespace TractableCSP
open Function Classical
variable {ℓ m : ℕ} {A X : Type} [Alg ℓ A] {E : A → A → Prop} {t : Term ℓ X}

/-- The graph is aperiodic on some proper subalgebra. -/
def Descends (E : A → A → Prop) : Prop := ∃ C : Set A, Closed C ∧ C ≠ Set.univ ∧ Aperiodic (EdgesInto E C)

/-- An aperiodic graph descends, unless there are walks of one length between all pairs of vertices. -/
theorem Aperiodic.descends_or_mixes (closed : Closed₂ E) : Aperiodic E → Descends E ∨ ∃ m, ∀ a b, Walk E (m + 1) a b := by
  intro ⟨a, n, short, long⟩
  let m := n * n + n + 1
  let C := {c | Walk E m a c ∧ Walk E m c a}
  by_cases all : C = Set.univ
  · rw [Set.eq_univ_iff_forall] at all
    exact .inr ⟨m + (n * n + n), fun b c => (all b).2.append (all c).1⟩
  -- Both closed walks lie in C, since any part of them can be lengthened at a.
  have stays {k} (cycle : Walk E k a a) (le : k ≤ n + 1) : Walk (EdgesInto E C) k a a :=
    cycle.into fun i j c sum _ first second =>
      ⟨(by omega : m - i + i = m) ▸ (short.of_large long (by omega)).append first,
        (by omega : j + (m - j) = m) ▸ second.append (short.of_large long (by omega))⟩
  refine .inl ⟨C, fun x mem => ⟨(closed.walk m).neighbors a x fun i => (mem i).1, ?_⟩, all,
    a, n, stays short n.le_succ, stays long le_rfl⟩
  simpa using closed.walk m x (fun _ => a) fun i => (mem i).2

/-! ## With absorption -/

/-- The vertices with an edge into an absorbing set form an absorbing set. Repeating this, we come to a proper absorbing set
into which every vertex has an edge. -/
theorem exists_absorbing_target (closed : Closed₂ E) (mixes : ∀ a b, Walk E (m + 1) a b) (absorption : HasAbsorbing A t) :
    ∃ C, Absorbing t C ∧ C ≠ Set.univ ∧ ∀ a, ∃ b, EdgesInto E C a b := by
  have before {C : Set A} (absorbing : Absorbing t C) : Absorbing t {a | ∃ b, EdgesInto E C a b} := by
    have best (a : A) : ∃ b, E a b ∧ ((∃ b, EdgesInto E C a b) → b ∈ C) := by
      by_cases into : ∃ b, EdgesInto E C a b
      · exact into.imp fun _ h => ⟨h.1, fun _ => h.2⟩
      · exact (exists_first_edge (mixes a a)).imp fun _ h => ⟨h.1, fun h' => (into h').elim⟩
    choose next edge inside using best
    exact ⟨fun x mem => ⟨_, closed _ _ fun i => edge (x i), absorbing.closed _ fun i => inside _ (mem i)⟩, fun x atMostOne =>
      ⟨_, closed.realize t fun i => edge (x i), absorbing.absorbs _ (atMostOne.anti fun i => mt (inside _))⟩⟩
  obtain ⟨C, absorbing, ⟨c, mem⟩, proper⟩ := absorption
  obtain ⟨n, reaches⟩ : ∃ n, ∀ a, ∃ c ∈ C, Walk E n a c := ⟨_, fun a => ⟨c, mem, mixes a c⟩⟩
  clear mem
  induction n generalizing C with
  | zero => exact (proper (Set.eq_univ_of_forall (by simpa [Walk] using reaches))).elim
  | succ n ih =>
    by_cases all : ∀ a, ∃ b, EdgesInto E C a b
    · exact ⟨C, absorbing, proper, all⟩
    · exact ih _ (before absorbing) (mt Set.eq_univ_iff_forall.1 all) fun a =>
        let ⟨c, mem, b, start, edge⟩ := reaches a; ⟨b, ⟨c, edge, mem⟩, start⟩

/-- If a and b lie on cycles inside an absorbing set, then a walk from a to b can be moved into that set. The arguments of
the term make the journey one at a time, while the others wait on the cycles. -/
theorem Absorbing.walk [Finite X] {C : Set A} (absorbing : Absorbing t C) (closed : Closed₂ E) {n : ℕ} {a b : A}
    (cycle_a : Walk (EdgesInto E C) n a a) (cycle_b : Walk (EdgesInto E C) n b b) (journey : Walk E n a b) :
    ∃ k, Walk (EdgesInto E C) (n * k) a b := by
  have := Fintype.ofFinite X
  suffices ∀ T : Finset X, ∃ k, Walk (EdgesInto E C) (n * k) a (t.realize fun i => if i ∈ T then b else a) by
    simpa using this Finset.univ
  intro T
  induction T using Finset.induction with
  | empty => exact ⟨0, by simp [Walk]⟩
  | insert j T new ih =>
    obtain ⟨k, start⟩ := ih
    have moves (i : X) : Walk (fun a b => E a b ∧ (b ∉ C → i = j)) n (if i ∈ T then b else a)
        (if i ∈ insert j T then b else a) := by
      by_cases same : i = j
      · simpa [same, new] using journey
      · have waits : Walk (EdgesInto E C) n (if i ∈ T then b else a) (if i ∈ insert j T then b else a) := by
          by_cases arrived : i ∈ T <;> simpa [same, arrived]
        exact waits.map id fun _ _ edge => ⟨edge.1, fun outside => (outside edge.2).elim⟩
    exact ⟨k + 1, start.append ((Walk.pi moves).map t.realize fun x y edges => ⟨closed.realize t fun i => (edges i).1,
      absorbing.absorbs y fun i hi i' hi' => ((edges i).2 hi).trans ((edges i').2 hi').symm⟩)⟩

variable [Finite A] [Nonempty A]

theorem descends_of_absorption [Finite X] (closed : Closed₂ E) (mixes : ∀ a b, Walk E (m + 1) a b)
    (absorption : HasAbsorbing A t) : Descends E := by
  obtain ⟨C, absorbing, proper, target⟩ := exists_absorbing_target closed mixes absorption
  choose next edge using target
  -- Take a cycle in C through b, and walk from the next vertex back to b in a multiple of its length.
  obtain ⟨b, k, period⟩ := exists_periodic next (m + 1)
  have cycle {a} (period : next^[k + (m + 1)] a = a) : Walk (EdgesInto E C) (k + (m + 1)) a a := by
    simpa only [period] using walk_iterate (a := a) (fun _ => edge _) (k + (m + 1))
  obtain ⟨j, back⟩ := absorbing.walk closed (a := next b) (cycle (by rw [← iterate_succ_apply, iterate_succ_apply', period]))
    (cycle period) ((walk_iterate (fun _ => (edge _).1) k).append (mixes _ b))
  exact ⟨C, absorbing.closed, proper, b, _, (cycle period).repeat j, add_comm 1 _ ▸ (walk_one.2 (edge b)).append back⟩

/-! ## Without absorption -/

theorem descends_of_no_absorption (closed : Closed₂ E) (mixes : ∀ a b, Walk E (m + 1) a b) (least : ¬ ∀ a b, Walk E m a b)
    (transitive : IsTransitive t A) (none : ¬ HasAbsorbing A t) : Descends E := by
  -- The pairs of vertices that can meet after m steps lie in a proper congruence θ.
  have onto (a : A) : ∃ c, Walk E m a c := (mixes a a).imp fun _ h => h.1
  obtain ⟨θ, congruence, proper, meet⟩ := absorption_theorem transitive none none (closed.walk m) onto
    (fun a => (exists_first_edge (mixes a a)).imp fun _ h => h.2) least
  -- Every vertex has an edge into its own class, because it can reach in m + 1 steps what it can reach in m.
  have stay (a : A) : ∃ b, E a b ∧ θ a b :=
    let ⟨c, walk⟩ := onto a
    (exists_first_edge (mixes a c)).imp fun b h => ⟨h.1, meet a b ⟨c, walk, h.2⟩⟩
  choose next edge related using stay
  -- So some class contains a cycle.
  obtain ⟨b, k, period⟩ := exists_periodic next m
  have inside (i : ℕ) : θ b (next^[i] b) := by
    induction i with
    | zero => exact congruence.refl b
    | succ i ih => rw [iterate_succ_apply']; exact congruence.trans ih (related _)
  have along (i n : ℕ) : Walk (EdgesInto E {c | θ b c}) n (next^[i] b) (next^[n + i] b) := by
    rw [iterate_add_apply]
    exact walk_iterate (E := EdgesInto E {c | θ b c})
      (fun j => ⟨edge _, congruence.trans (iterate_add_apply next j i b ▸ inside (j + i)) (related _)⟩) n
  have along' (i n : ℕ) : Walk E n (next^[i] b) (next^[n + i] b) := (along i n).map id fun _ _ h => h.1
  -- Replace m of its edges by a detour of m + 1. Each vertex of the detour can meet one of the cycle after m steps.
  have detour : Walk (EdgesInto E {c | θ b c}) (m + 1) b (next^[m] b) := (mixes _ _).into fun i j c sum positive _ rest => by
    obtain ⟨n, rfl⟩ : ∃ n, m = j + n := ⟨i - 1, by omega⟩
    exact congruence.trans (inside n) (meet _ _ ⟨_, along' n (j + n), add_comm n (j + n) ▸ rest.append (along' (j + n) n)⟩)
  refine ⟨_, congruence.closed.neighbors b, fun all => proper fun a a' => ?_, b, k + m, ?_, ?_⟩
  · rw [Set.eq_univ_iff_forall] at all
    exact congruence.trans (congruence.symm (all a)) (all a')
  · simpa [period] using along 0 (k + m)
  · simpa only [period, show m + 1 + k = k + m + 1 by omega] using detour.append (along m k)

/-! ## The loop lemma, and the term -/

/-- **The loop lemma.** On a finite Taylor algebra, an aperiodic graph that is closed under w has a loop. -/
theorem loop_lemma (A : Type) [Alg ℓ A] [Finite A] (taylor : TaylorAlg A) (E : A → A → Prop) (closed : Closed₂ E)
    (aperiodic : Aperiodic E) : ∃ a, E a a := by
  induction size : Nat.card A using Nat.strong_induction_on generalizing A with
  | _ n ih =>
  have : Nonempty A := aperiodic.nonempty
  have smaller : Descends E → ∃ a, E a a := fun ⟨C, closedC, proper, aperiodic⟩ => by
    obtain ⟨c, outside⟩ := (Set.ne_univ_iff_exists_notMem C).1 proper
    obtain ⟨a, loop⟩ := ih _ (size ▸ Finite.card_subtype_lt outside) (Subalg.of C closedC) (taylor.subalg _)
      (fun a b => E a b) (fun _ _ => closed _ _) aperiodic.induced rfl
    exact ⟨a, loop⟩
  obtain descends | ⟨m, mixes⟩ := aperiodic.descends_or_mixes closed
  · exact smaller descends
  by_cases absorption : ∃ (X : Type) (_ : Finite X) (t : Term ℓ X), HasAbsorbing A t
  · obtain ⟨X, _, t, absorption⟩ := absorption
    exact smaller (descends_of_absorption closed mixes absorption)
  have none {X : Type} [Finite X] (t : Term ℓ X) : ¬ HasAbsorbing A t := fun h => absorption ⟨X, ‹_›, t, h⟩
  -- Lower m as far as possible. If it reaches zero, then all edges are present.
  induction m with
  | zero => exact ⟨this.some, walk_one.1 (mixes _ _)⟩
  | succ m lower =>
    by_cases least : ∀ a b, Walk E (m + 1) a b
    · exact lower least
    · exact smaller (descends_of_no_absorption closed mixes least (tree_transitive taylor none) (none _))

omit [Nonempty A] in
/-- **Siggers's term.** A finite Taylor algebra has a term with s(a, r, e, a) = s(r, a, r, e). -/
theorem exists_siggers_term (taylor : TaylorAlg A) : ∃ s : Term ℓ (Fin 4), ∀ x : Fin 3 → A,
    s.realize (fun i => x (![0, 1, 2, 0] i)) = s.realize fun i => x (![1, 0, 1, 2] i) := by
  -- On the algebra of all maps from A³ to A, take the graph that is generated by the edges a → r, r → a, e → r and a → e.
  let projection (j : Fin 3) (x : Fin 3 → A) : A := x j
  let E (f g : (Fin 3 → A) → A) := ∃ s : Term ℓ (Fin 4),
    s.realize (fun i => projection (![0, 1, 2, 0] i)) = f ∧ s.realize (fun i => projection (![1, 0, 1, 2] i)) = g
  have closed : Closed₂ E := fun f g edges => by
    choose s tail head using edges
    exact ⟨.app s, congrArg w (funext tail), congrArg w (funext head)⟩
  have edge (i : Fin 4) : Walk E 1 (projection (![0, 1, 2, 0] i)) (projection (![1, 0, 1, 2] i)) :=
    walk_one.2 ⟨.var i, rfl, rfl⟩
  -- It has the cycles a → r → a and a → e → r → a. A loop is the identity that we want.
  obtain ⟨f, s, tail, head⟩ := loop_lemma _ taylor.power E closed
    ⟨projection 0, 2, (edge 0).append (edge 1), ((edge 3).append (edge 2)).append (edge 1)⟩
  exact ⟨s, fun x => by simpa only [Term.realize_apply] using congrFun (tail.trans head.symm) x⟩

/-- **A language with a Taylor polymorphism has one of arity 4.** -/
theorem Tractable.exists_arity_four {D : Type} {Γ : ConstraintLanguage D} [Finite D] (tractable : Tractable Γ) :
    ∃ s : (Fin 4 → D) → D, IsPolymorphism Γ s ∧ IsTaylor s := by
  obtain ⟨ℓ, w₀, polymorphism, taylor⟩ := tractable
  obtain ⟨A, _, _, ⟨e⟩⟩ := exists_taylorRetract polymorphism taylor
  obtain ⟨s, identity⟩ := exists_siggers_term e.taylor
  -- The two sides of the identity differ in every position. Call the variable on the left x, and the other two y.
  have siggers : IsTaylor fun x : Fin 4 → A => s.realize x := ⟨by decide, fun i =>
    let v : Fin 3 := ![0, 1, 2, 0] i
    ⟨fun j => ![0, 1, 2, 0] j == v, fun j => ![1, 0, 1, 2] j == v, beq_self_eq_true v, by fin_cases i <;> rfl,
      fun x y => identity fun u => if u == v then x else y⟩⟩
  refine ⟨_, fun i tuples mem => ?_, siggers.comp e.retract e.val⟩
  simpa using (e.closed i).realize s (x := fun m j => e.retract (tuples m j)) fun m => e.preserves i _ (mem m)

end TractableCSP
