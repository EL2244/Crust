import GraphIsomorphism.Groups.Tame
import GraphIsomorphism.Luks.OneNode
import GraphIsomorphism.Oracles.Recursion

/-!
# Luks's recursion with an oracle

Since every node can be solved for less than its price, the rule for recursion solves them all (`running`). The scale
and `Λ` start at `O(log n)`, the latter by Theorem 6.2, so that no price exceeds `d ^ O(log n)` queries. The recursion
divides the window down to single rows. With rows of one point, this is Theorem 11.2 for ordinary strings, together with
the count of Section 13.
-/

noncomputable section

namespace GraphIsomorphism.Luks

open Complexity Equiv PermGroups Pointwise

/-- The factor `d ^ O(log n)` by which the recursion multiplies the price of a query. -/
def factor (c d n : ℕ) : ℕ := (d ^ lg n) ^ (12 * (c + 8))

/-- The highest rate times the highest weight. -/
theorem le_factor {A Ω : Type} [Group A] [Finite A] [MulAction A Ω] [Fintype Ω] (schreier : Schreier) {c d n u : ℕ}
    (two : 2 ≤ d) (size : Fintype.card Ω ≤ n) {G : Subgroup A} {W : Finset Ω} :
    u * (d ^ 3 * (d ^ (c + 8)) ^ (7 * lg (Fintype.card Ω))) * weight (d ^ (c + 8)) G W ≤ u * factor c d n := by
  have pos : 0 < d := by omega
  rw [Nat.mul_assoc]
  refine Nat.mul_le_mul_left u (le_trans (b := factor c d (Fintype.card Ω)) ?_
    (Nat.pow_le_pow_left (Nat.pow_le_pow_right pos (lg_mono size)) _))
  refine (Nat.mul_le_mul_left _ ((weight_le schreier (Nat.pow_pos pos) le_rfl).trans
    (Nat.mul_le_mul_right _ (le_pow_lg two _)))).trans ?_
  simp only [factor, lg, ← pow_mul, ← pow_add]
  exact Nat.pow_le_pow_right pos (by grind)

theorem two_le_factor {c d n : ℕ} (two : 2 ≤ d) : 2 ≤ factor c d n :=
  two.trans ((Nat.le_self_pow (lg_pos n).ne' d).trans (Nat.le_self_pow (by omega) _))

open Classical in
/-- The same instance with short letters: each letter is replaced by the set of its positions in the first string. -/
def _root_.GraphIsomorphism.Instance.rename {V Ω L : Type} [Fintype Ω] (I : Instance V Ω L) : Instance V Ω (Finset Ω) :=
  ⟨I.group, I.window, fun p => ({q | I.x q = I.x p} : Finset Ω), fun p => ({q | I.x q = I.y p} : Finset Ω)⟩

theorem solution_rename {V Ω L : Type} [Fintype Ω] [MulAction (Perm V) Ω] (I : Instance V Ω L) :
    I.solution = I.rename.solution :=
  Set.ext fun g => and_congr_right fun _ => forall₂_congr fun p _ => ⟨fun eq => by ext; simp [Instance.rename, eq],
    fun eq => Eq.symm (by simpa [Instance.rename] using Finset.ext_iff.1 eq p)⟩

variable {α : Type} {O : α → Oracle} {e : α → Tree} {V Ω L : α → Type} [∀ a, Coded (V a)] [∀ a, Fintype (V a)]
  [∀ a, DecidableEq (V a)] [∀ a, Coded (Ω a)] [∀ a, Fintype (Ω a)] [∀ a, DecidableEq (Ω a)]
  [∀ a, MulAction (Perm (V a)) (Ω a)] [∀ a, Coded (L a)] {I : ∀ a, Instance (V a) (Ω a) (L a)} {c : ℕ}
  {d n t query : α → ℕ}

/-- The resources of a run: time `d ^ O(log n)`, and an oracle for queries on at most `t` points. -/
structure Resources (O : α → Oracle) (e : α → Tree) (d n t query : α → ℕ) : Prop where
  ptime : PTime e d
  two : ∀ a, 2 ≤ d a
  time : PBound e fun a => d a ^ lg (n a)
  oracle : Answers O e t query
  price : PBound e query

theorem Resources.pull (h : Resources O e d n t query) {α' : Type} {e' : α' → Tree} (φ : α' → α)
    (hφ : PTree e' fun a => e (φ a)) :
    Resources (fun a => O (φ a)) e' (fun a => d (φ a)) (fun a => n (φ a)) (fun a => t (φ a)) fun a => query (φ a) :=
  ⟨h.ptime.pull φ hφ, fun _ => h.two _, h.time.pull φ hφ, h.oracle.pull φ hφ, h.price.pull φ hφ⟩

/-- A node can be written down in polynomial space. -/
theorem small_nodes (eff : Effective e V Ω L) (R : ∀ a, Run (Perm (V a)) (Ω a)) :
    Small e fun a (s : Instance (V a) (Ω a) (L a) × List (Labels (Ω a))) => IsNode (R a) s.1.group s.1.window s.2 :=
  have hΩ := eff.positions
  (eff.bounded.prod (Bounded.list (n := fun a => 2 * lg (Fintype.card (Ω a)))
    (.pi hΩ ((Bounded.finset hΩ).pull _ ptree_ext)) (PTime.pbound (by polytime)))).of_codes
    (fun _ s => (s.1.1, ⟨s.1.2, Nat.le_of_add_right_le s.2.short⟩)) fun _ _ => rfl

/-- **Every node can be solved at its price**, if the groups on the blocks are tame and thin, and an instance within one
row can be solved at the price of a query. This takes the place of Lemma 11.8. -/
theorem running (schreier : Schreier) {R : ∀ a, Run (Perm (V a)) (Ω a)} (res : Resources O e d n t query)
    (eff : Effective e V Ω L) (size : ∀ a, Fintype.card (Ω a) ≤ n a)
    (top : ∀ a G W f rest, Admitted (R a) G W (f :: rest) →
      Tame c (d a) (n a) (induced G (blocks W f)) ∧ thickness (induced G (blocks W f)) ≤ t a)
    (leaves : Solves O e (fun a (J : Instance (V a) (Ω a) (L a)) => Admitted (R a) J.group J.window [])
      fun a _ => query a) :
    Running O e L R c d t query := by
  have ⟨hd, two, _, oracle, _⟩ := res
  have pos (a) : 0 < d a := Nat.zero_lt_of_lt (two a)
  have time := res.time.of_le fun a => Nat.pow_le_pow_right (pos a) (lg_mono (size a))
  let Node := With fun a (s : Instance (V a) (Ω a) (L a) × List (Labels (Ω a))) => IsNode (R a) s.1.group s.1.window s.2
  have solutions : PSize (fun p : Node => e p.1.1) fun p => p.1.2.1.solution := by
    obtain ⟨b, hb, le⟩ := Bounded.cosets eff.points
    exact PBound.of_le (hb.pull (fun p : Node => p.1.1) .self) fun p => le _ ⟨_, isCoset_isos p.2.invariant⟩
  have affordable (p : Node) :
      price c (d p.1.1) (query p.1.1 + 1) p.1.2.1 p.1.2.2 ≤ (query p.1.1 + 1) * factor c (d p.1.1) (n p.1.1) :=
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (rate_le (two _) (Nat.pow_pos (pos _)) p.2.scale_le))).trans
      (le_factor schreier (two _) (size _))
  refine ⟨eff, two, time, oracle, Computes.recursion (b := fun a => (query a + 1) * factor c (d a) (n a))
    (small_nodes eff R) solutions ((res.price.add (.const 1)).mul (res.time.pow _)) affordable
    (fun p => Nat.zero_lt_of_lt (lt_price (pos _) p.2.nonempty)) fun O' more nodes => ?_⟩
  refine .branch (fun p => p.1.2.2 = []) (by polytime) ?_ ?_
  · -- With an empty chain, the window lies within a row.
    have leaf := leaves.call (fun p : {p : Node // p.1.2.2 = []} => p.1.1.1) (fun p => p.1.1.2.1)
      (e' := sub (sub (ext e _) _) _) PTree.self.fst (by polytime) fun p => by
        have h := p.1.2.toAdmitted
        rwa [p.2] at h
    exact (leaf.extend fun _ => more _).mono fun p => Nat.le_sub_one_of_lt (lt_price (pos _) p.1.2.nonempty)
  · have run : Running O' e L R c d t query := ⟨eff, two, time, oracle.extend more, nodes⟩
    exact Running.node (run.pull (fun p : {p : Node // ¬p.1.2.2 = []} => p.1.1.1) (by input)) schreier
      (I := fun p => p.1.1.2.1) (chain := fun p => p.1.1.2.2) (by polytime) (by polytime) (by polytime)
      (fun p => p.1.2) (fun p => p.2) fun _ _ _ h => (top _ _ _ _ _ h).imp_left (·.mono le_rfl le_rfl (pos _) (size _))

/-- **Algorithm 11.6.** Let the action on the rows be determined by the action on a set `D`, and let instances within
one row be solved at the price of a query. Then only the group on `D` has to be tame and thin. -/
theorem down_to_rows (schreier : Schreier) {Y : α → Type} [∀ a, MulAction (Perm (V a)) (Y a)] {D : ∀ a, Finset (Y a)}
    {row : ∀ a, Labels (Ω a)} (res : Resources O e d n t query) (hΩ : Listed e Ω) (act : PAct e V Ω) (hI : PTime e I)
    (hrow : PTime e row) (size : ∀ a, Fintype.card (Ω a) ≤ n a) (inv : ∀ a, Invariant (I a).group (I a).window)
    (invD : ∀ a, Invariant (I a).group (D a)) (respects : ∀ a, Respects (I a).group (I a).window (row a))
    (still : ∀ a, ∀ g ∈ fixing (I a).group (D a), ∀ p ∈ (I a).window, row a (g • p) = row a p)
    (tame : ∀ a, Tame c (d a) (n a) (induced (I a).group (D a)))
    (thin : ∀ a, thickness (induced (I a).group (D a)) ≤ t a)
    (leaves : Solves O e (fun a (J : Instance (V a) (Ω a) (Finset (Ω a))) =>
      Admitted ⟨(I a).group, (I a).window, row a, fixingSubgroup _ (D a : Set (Y a))⟩ J.group J.window [])
      fun a _ => query a) :
    Computes O e (fun a => (query a + 1) * factor c (d a) (n a)) fun a => (I a).solution := by
  let R (a) : Run (Perm (V a)) (Ω a) := ⟨(I a).group, (I a).window, row a, fixingSubgroup _ (D a : Set (Y a))⟩
  have hV : Listed e V := PTime.points (C := fun a => ((I a).group : Set (Perm (V a)))) (PTree.fst hI)
  -- The groups on the blocks are sections of the group on `D`.
  have run : Running O e (fun a => Finset (Ω a)) R c d t query := by
    refine running schreier res ⟨hV, hΩ, act, .finset hΩ⟩ size (fun a G W f _ h => ?_) leaves
    have s : IsSection (induced G (blocks W f)) (induced (I a).group (D a)) :=
      isSection_induced_induced h.cut.le (invD a) fun _ hg => (mem_fixing.1 (h.still_mem_kernel hg.1 hg.2)).2
    exact ⟨s.tame (tame a), s.thickness_le.trans (thin a)⟩
  have start (a) : Admitted (R a) (I a).group (I a).window [row a] :=
    .start (R := R a) (inv a) (respects a) fun g hg h => still a g ⟨hg, h⟩
  have solved := run.orbits (I := fun a => (I a).rename) (by polytime) (hrow.cons .nil) start fun a =>
    rateAtMost_of_scale (res.two a) (run.pos a (c + 8)) fun p hp =>
      ((start a).mono .refl ((inv a).orb_subset hp) invariant_orb).scale_le
  exact (solved.mono fun a => le_factor schreier (res.two a) (size a)).congr fun a => solution_rename _

/-- **Theorem 11.2, for ordinary strings**, with the count of Section 13. An instance costs as much as `d ^ O(log n)`
queries, and none of them is larger than the thickness of the group. -/
theorem strings (schreier : Schreier) (res : Resources O e d n t query) (hΩ : Listed e Ω) (act : PAct e V Ω)
    (hI : PTime e I) (size : ∀ a, Fintype.card (Ω a) ≤ n a) (inv : ∀ a, Invariant (I a).group (I a).window)
    (tame : ∀ a, Tame c (d a) (n a) (I a).group) (thin : ∀ a, thickness (I a).group ≤ t a) :
    Computes O e (fun a => (query a + 1) * factor c (d a) (n a)) fun a => (I a).solution := by
  refine down_to_rows schreier (D := fun a => (I a).window) (row := fun _ p => {p}) res hΩ act hI (by polytime) size
    inv inv (fun _ _ _ _ _ _ _ eq => by rw [Finset.singleton_inj.1 eq])
    (fun _ _ hg p hp => by rw [(mem_fixing.1 hg).2 p hp]) (fun a => (isSection_induced ..).tame (tame a))
    (fun a => (isSection_induced ..).thickness_le.trans (thin a)) (PTime.computes (ptime_solution_of_fixed ?_ ?_))
  · polytime
  · -- A row is a single point, so it only remains to compare two letters.
    exact fun p g hg q hq => Finset.singleton_inj.1 (p.2.rows _ (p.2.invariant g hg q hq) q hq nofun)

end GraphIsomorphism.Luks
