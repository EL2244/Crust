import GraphIsomorphism.Strings.Basic
import Shared.Complexity.PermGroups.Stabilizers

/-! Luks's two ways of dividing an instance: the chain rule, and descent to a subgroup. -/

noncomputable section

namespace GraphIsomorphism

open Complexity Equiv PermGroups Pointwise

namespace Instance

variable {V Ω L : Type} [MulAction (Perm V) Ω] [Coded Ω] [Fintype Ω] [DecidableEq Ω] (I : Instance V Ω L)

/-- The orbit of the first point of the window. -/
def firstOrbit : Finset Ω := (sorted I.window).head?.elim ∅ fun p => orb I.group p

/-- What remains to be solved when the solution on the first orbit is the coset `g H`. -/
def rest (g : Perm V) (H : Subgroup (Perm V)) : Instance V Ω L :=
  ⟨H, I.window \ I.firstOrbit, I.x, fun p => I.y (g • p)⟩

/-- The instance on the first orbit. -/
def first : Instance V Ω L := ⟨I.group, I.firstOrbit, I.x, I.y⟩

/-- Part of the window has been read, which leaves the instance `J`, shifted by `g`. -/
structure Leaves (g : Perm V) (J : Instance V Ω L) : Prop where
  cut : CutByString I.window ⊤ I.group J.group
  subset : J.window ⊆ I.window
  invariant : Invariant J.group J.window
  eq : I.solution = g • J.solution

variable {I} {J : Instance V Ω L} {g h : Perm V}

omit [DecidableEq Ω] in
theorem exists_firstOrbit (ne : I.window ≠ ∅) : ∃ p ∈ I.window, I.firstOrbit = orb I.group p := by
  obtain ⟨q, hq⟩ := Finset.nonempty_iff_ne_empty.2 ne
  obtain ⟨p, l, eq⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_mem (mem_sorted.2 hq))
  exact ⟨p, mem_sorted.1 (eq ▸ List.mem_cons_self), by rw [firstOrbit, eq]; rfl⟩

omit [Coded Ω] [Fintype Ω] [DecidableEq Ω] in
theorem Leaves.solution_of_empty (left : I.Leaves g J) (empty : J.window = ∅) :
    g • (J.group : Set (Perm V)) = I.solution := by
  rw [left.eq, solution, empty, isos_empty]

omit [DecidableEq Ω] in
theorem Leaves.firstOrbit_subset (left : I.Leaves g J) (ne : J.window ≠ ∅) : J.firstOrbit ⊆ J.window :=
  let ⟨_, hp, eq⟩ := exists_firstOrbit ne
  eq.le.trans (left.invariant.orb_subset hp)

omit [DecidableEq Ω] in
theorem Leaves.solution_eq_empty (left : I.Leaves g J) (ne : J.window ≠ ∅) (none : ¬J.first.solution.Nonempty) :
    I.solution = ∅ := Set.eq_empty_of_forall_notMem fun _ mem =>
  have mem := mem_smul_iff.1 (left.eq.le mem)
  none ⟨_, mem.1, fun p hp => mem.2 p (left.firstOrbit_subset ne hp)⟩

theorem Leaves.next (left : I.Leaves g J) (ne : J.window ≠ ∅) (mem : h ∈ J.first.solution) :
    I.Leaves (g * h) (J.rest h (groupOf J.first.solution)) := by
  have part := left.firstOrbit_subset ne
  obtain ⟨p, -, orbit⟩ := exists_firstOrbit ne
  have inv : Invariant J.group J.firstOrbit := orbit ▸ invariant_orb
  have coset := isos_eq_smul_aut (x := J.x) (y := J.y) inv mem
  rw [show J.first.solution = _ from coset, groupOf_smul, groupOf_coe]
  refine ⟨left.cut.trans (.aut inv (part.trans left.subset)), Finset.sdiff_subset.trans left.subset,
    (left.invariant.sdiff inv).mono aut_le, ?_⟩
  rw [left.eq, solution, ← isos_isos part, coset, isos_smul, ← mul_smul]
  rfl

end Instance

variable {α : Type} {O : α → Oracle} {e : α → Tree} {V Ω L : α → Type} [∀ a, Coded (V a)] [∀ a, Fintype (V a)]
  [∀ a, DecidableEq (V a)] [∀ a, Coded (Ω a)] [∀ a, Fintype (Ω a)] [∀ a, DecidableEq (Ω a)]
  [∀ a, MulAction (Perm (V a)) (Ω a)] [∀ a, Coded (L a)] {I : ∀ a, Instance (V a) (Ω a) (L a)}

omit [∀ a, DecidableEq (Ω a)] in
theorem Effective.bounded (h : Effective e V Ω L) : Bounded e fun a => Instance (V a) (Ω a) (L a) :=
  have strings : Bounded e fun a => Ω a → L a := .pi h.positions (h.letters.pull _ ptree_ext)
  ((Bounded.subgroups h.points).prod ((Bounded.finset h.positions).prod (strings.prod strings))).of_codes
    (fun _ I => (I.group, I.window, I.x, I.y)) fun _ _ => rfl

omit [∀ a, DecidableEq (Ω a)] in
/-- If the group moves no point of the window, it only remains to compare letters. -/
theorem ptime_solution_of_fixed (hI : PTime e I) (fixed : ∀ a, ∀ g ∈ (I a).group, ∀ p ∈ (I a).window, g • p = p) :
    PTime e fun a => (I a).solution := by
  classical
  have hV : Listed e V := PTime.points (C := fun a => ((I a).group : Set (Perm (V a)))) (PTree.fst hI)
  refine PTime.congr
    (f := fun a => if ∀ p ∈ (I a).window, (I a).y p = (I a).x p then ((I a).group : Set (Perm (V a))) else ∅)
    (by polytime) fun a => Set.ext fun g => ?_
  have : g ∈ (I a).solution ↔ g ∈ (I a).group ∧ ∀ p ∈ (I a).window, (I a).y p = (I a).x p :=
    and_congr_right fun hg => forall₂_congr fun p hp => by rw [fixed a g hg p hp]
  split
  next same => exact this.trans (and_iff_left same)
  next differ => exact iff_of_false (fun h => differ (this.1 h).2) id

/-- **The chain rule.** An instance is solved one orbit at a time. Each point of the window is paid for once. -/
theorem chain_rule {u : ∀ a, Ω a → ℕ} (eff : Effective e V Ω L) (hI : PTime e I)
    (inv : ∀ a, Invariant (I a).group (I a).window)
    (orbits : Solves O e (fun a (J : Instance (V a) (Ω a) (L a)) => CutByString (I a).window ⊤ (I a).group J.group ∧
      ∃ p ∈ (I a).window, J.window = orb J.group p) fun a J => ∑ p ∈ J.window, u a p) :
    Computes O e (fun a => ∑ p ∈ (I a).window, u a p) fun a => (I a).solution := by
  classical
  have ⟨hV, hΩ, act, _⟩ := eff
  refine Finds.computes (P := fun a C => C = (I a).solution) (Finds.loop
    (fun a (s : Perm (V a) × Instance (V a) (Ω a) (L a)) => (I a).Leaves s.1 s.2)
    (fun _ s => s.2.window.card) (fun a s => ∑ p ∈ s.2.window, u a p) (fun a => (1, I a))
    (fun s => ∑ p ∈ s.1.2.2.window ∩ s.1.2.2.firstOrbit, u s.1.1 p)
    ((Bounded.permutations hV).prod eff.bounded).subtype (by polytime) (fun a => ⟨.refl, le_rfl, inv a, by simp⟩)
    (PTime.pbound (by polytime)) (fun _ => Finset.sum_le_sum_of_subset Finset.inter_subset_left) ?_) fun _ _ h => h
  refine .branch (fun s => s.1.2.2.window = ∅) (by polytime) ?_ ?_
  · exact ⟨fun s => .inr (s.1.1.2.1 • (s.1.1.2.2.group : Set (Perm (V s.1.1.1)))), PTime.computes (by polytime),
      fun s => s.1.2.solution_of_empty s.2⟩
  let Busy :=
    {s : With fun a (s : Perm (V a) × Instance (V a) (Ω a) (L a)) => (I a).Leaves s.1 s.2 // ¬s.1.2.2.window = ∅}
  refine Finds.map (β := fun s : Busy => Set (Perm (V s.1.1.1))) (P := fun s C => C = s.1.1.2.2.first.solution)
    (g := fun s C => if C.Nonempty then .inl (s.1.1.2.1 * pick C, s.1.1.2.2.rest (pick C) (groupOf C)) else .inr ∅)
    ⟨_, Computes.mono (orbits.call (fun s : Busy => s.1.1.1) (fun s => s.1.1.2.2.first) PTree.self.fst (by polytime)
      fun s => ⟨s.1.2.cut, (Instance.exists_firstOrbit s.2).imp fun _ h => ⟨s.1.2.subset h.1, h.2⟩⟩)
      fun s => Finset.sum_le_sum_of_subset (Finset.subset_inter (s.1.2.firstOrbit_subset s.2) le_rfl), fun _ => rfl⟩
    (by polytime) ?_
  rintro ⟨⟨⟨a, g, J⟩, left⟩, ne⟩ _ rfl
  have part : J.firstOrbit ⊆ J.window := left.firstOrbit_subset ne
  obtain ⟨p, -, first⟩ := Instance.exists_firstOrbit (I := J) ne
  dsimp only
  split
  next some =>
    refine ⟨left.next ne (pick_mem some), Finset.card_lt_card (Finset.sdiff_ssubset part ⟨p, first ▸ mem_orb_self⟩), ?_⟩
    rw [Finset.inter_eq_right.2 part, Nat.add_comm]
    exact (Finset.sum_sdiff part).le
  next none => exact (left.solution_eq_empty ne none).symm

/-- A coset is put together from pieces that cover it. Each piece may come with more elements of the coset. -/
theorem Computes.of_pieces {ι : α → Type} [∀ a, Coded (ι a)] {s : ∀ a, Finset (ι a)} {C : ∀ a, Set (Perm (V a))}
    {c : α → ℕ} (piece : ∀ a, ι a → Perm (V a) → Prop) (hV : Listed e V) (hs : PTime e s) (coset : ∀ a, IsCoset (C a))
    (cover : ∀ a, ∀ g ∈ C a, ∃ i ∈ s a, piece a i g)
    (h : Finds (fun p => O p.1.1) (sub (ext e ι) fun p => p.2 ∈ s p.1) (fun p => c p.1.1)
      fun p (D : Set (Perm (V p.1.1))) => D ⊆ C p.1.1 ∧ ∀ g ∈ C p.1.1, piece p.1.1 p.1.2 g → g ∈ D) :
    Computes O e (fun a => (s a).card * c a) C := by
  refine ((Finds.each (c := fun a _ => c a) (P := fun a i D => D ⊆ C a ∧ ∀ g ∈ C a, piece a i g → g ∈ D) hs h).andThen
    (c' := fun _ => 0) (PTime.computes ?_)).mono fun a => by simp
  refine .of_union (s := fun p => (Finset.univ : Finset {i // i ∈ s p.1.1})) (fun p i => p.1.2 i) (by polytime)
    (by polytime) (by polytime) (fun p => coset _) fun p g => ⟨fun hg => ?_, fun ⟨i, _, hg⟩ => (p.2 i).1 hg⟩
  obtain ⟨i, hi, mem⟩ := cover _ g hg
  exact ⟨⟨i, hi⟩, Finset.mem_univ _, (p.2 _).2 g hg mem⟩

omit [∀ a, DecidableEq (Ω a)] in
/-- **Descent to a subgroup.** The price is multiplied by the index. -/
theorem descent {H : ∀ a, Subgroup (Perm (V a))} {n c : α → ℕ} (eff : Effective e V Ω L) (hI : PTime e I)
    (hH : PTime e H) (inv : ∀ a, Invariant (I a).group (I a).window) (le : ∀ a, H a ≤ (I a).group) (time : PBound e n)
    (index : ∀ a, (H a).relIndex (I a).group ≤ n a)
    (each : Computes (fun p => O p.1) (ext e fun a => Ω a → L a) (fun p => c p.1)
      fun p => Instance.solution ⟨H p.1, (I p.1).window, (I p.1).x, p.2⟩) :
    Computes O e (fun a => n a * c a) fun a => (I a).solution := by
  have ⟨hV, hΩ, act, _⟩ := eff
  obtain ⟨T, hT, spec⟩ := PTime.exists_transversal (e := e) (G := fun a => (I a).group) (H := H) (by polytime)
    (by polytime) (time.of_le index)
  refine (Computes.of_pieces (c := c) (fun a t g => t⁻¹ * g ∈ H a) hV hT (fun a => isCoset_isos (inv a))
    (fun a g hg => (spec a).covers g hg.1) ?_).mono fun a =>
      Nat.mul_le_mul_right _ ((spec a).card_eq.trans_le (index a))
  refine ⟨_, (each.pull (fun p : With fun a t => t ∈ T a => ⟨p.1.1, fun q => (I p.1.1).y (p.1.2 • q)⟩) (by input)).map
    (g := fun p C => p.1.2 • C) (by polytime), fun ⟨⟨a, t⟩, ht⟩ => ?_⟩
  simp only [Instance.solution, ← isos_smul]
  exact ⟨fun g hg => ⟨by simpa using (I a).group.mul_mem ((spec a).mem t ht) (le a (mem_smul_iff.1 hg.1)), hg.2⟩,
    fun g hg mem => ⟨mem_smul_iff.2 mem, hg.2⟩⟩

end GraphIsomorphism
