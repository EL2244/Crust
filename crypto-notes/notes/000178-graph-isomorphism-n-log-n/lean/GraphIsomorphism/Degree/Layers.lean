import GraphIsomorphism.Groups.Gamma
import GraphIsomorphism.Strings.Basic
import Shared.Complexity.PermGroups.Components

/-!
# A graph of bounded degree, layer by layer

Starting from a root, we read the rows of the adjacency matrix for larger and larger balls. The vertices that have not
been reached can be permuted freely, so the group is of Young type. On the vertices that have been reached it is in
`Γ_d`. With Theorem 11.2 at hand, the labels on the edges that the paper introduces are not needed.
-/

noncomputable section

namespace GraphIsomorphism.Degree

open Equiv Finset PermGroups Pointwise Relation

variable {V : Type} [Fintype V] [DecidableEq V] (X Y : V → V → Bool) (v v' : V)

/-- The permutations that map `v` to `v'`, and the rows `D` of the matrix `X` to equal rows of `Y`. -/
def rooted (D : Finset V) : Set (Perm V) := {g | g v = v' ∧ ∀ a ∈ D, ∀ b, Y (g a) (g b) = X a b}

/-- The vertices that have been reached when the rows `D` have been read. -/
def reached (D : Finset V) : Finset V := {b | b = v ∨ b ∈ D ∨ ∃ a ∈ D, X a b = true}

open Classical in
/-- The connected component of `v`. -/
def component : Finset V := {b | ReflTransGen (fun a b => X a b = true) v b}

/-- The rows `D` have been read, and the candidates form the coset `g H`. -/
structure Layer (d : ℕ) (D : Finset V) (g : Perm V) (H : Subgroup (Perm V)) : Prop where
  eq : rooted X Y v v' D = g • (H : Set (Perm V))
  subset : D ⊆ component X v
  invariant : Invariant H (reached X v D)
  free : ∀ a ∉ reached X v D, ∀ b ∉ reached X v D, swap a b ∈ H
  gamma : InGamma d (induced H (reached X v D))

/-- The instance that reads the next rows. -/
def nextRows (D : Finset V) (g : Perm V) (H : Subgroup (Perm V)) : Instance V (V × V) Bool :=
  ⟨H, reached X v D ×ˢ univ, fun p => X p.1 p.2, fun p => Y (g p.1) (g p.2)⟩

variable {X Y v v'} {d : ℕ} {D : Finset V} {g h : Perm V} {H : Subgroup (Perm V)} {a b : V}

theorem mem_reached : b ∈ reached X v D ↔ b = v ∨ b ∈ D ∨ ∃ a ∈ D, X a b = true := mem_filter_univ b

theorem subset_reached : D ⊆ reached X v D := fun _ h => mem_reached.2 (.inr (.inl h))

omit [DecidableEq V] in
theorem mem_component : b ∈ component X v ↔ ReflTransGen (fun a b => X a b = true) v b := by simp [component]

theorem layer_start (pos : 1 ≤ d) : Layer X Y v v' d ∅ (swap v v') (fixing ⊤ {v}) := by
  have eq : reached X v ∅ = {v} := by ext; simp [mem_reached]
  refine ⟨Set.ext fun g => ?_, empty_subset _, ?_, ?_, inGamma_of_degree_le _ ?_⟩
  · simp [rooted, mem_smul_iff, mem_fixing, Perm.smul_def, swap_apply_eq_iff]
  · exact eq ▸ fun g hg p hp => by rwa [(mem_fixing.1 hg).2 p hp]
  · simp only [eq, mem_singleton, mem_fixing, forall_eq]
    exact fun a ha b hb => ⟨trivial, swap_apply_of_ne_of_ne (Ne.symm ha) (Ne.symm hb)⟩
  · rwa [Nat.card_eq_finsetCard, eq]

theorem Layer.reached_subset (L : Layer X Y v v' d D g H) : reached X v D ⊆ component X v := fun b hb => by
  obtain rfl | hb | ⟨a, ha, edge⟩ := mem_reached.1 hb
  exacts [mem_component.2 .refl, L.subset hb, mem_component.2 ((mem_component.1 (L.subset ha)).tail edge)]

theorem Layer.rooted_next (L : Layer X Y v v' d D g H) :
    rooted X Y v v' (reached X v D) = g • (nextRows X Y v D g H).solution := by
  refine Eq.trans ?_ (isos_smul (y := fun p : V × V => Y p.1 p.2))
  change _ = isos (g • (H : Set (Perm V))) _ _ _
  rw [← L.eq]
  exact Set.ext fun k =>
    ⟨fun h => ⟨⟨h.1, fun a ha => h.2 a (subset_reached ha)⟩, fun p hp => h.2 _ (mem_product.1 hp).1 _⟩,
    fun h => ⟨h.1.1, fun a ha b => h.2 (a, b) (mem_product.2 ⟨ha, mem_univ b⟩)⟩⟩

/-- The new group is again in `Γ_d`: its kernel on the old vertices only permutes neighbors of the same vertex. -/
theorem Layer.next (L : Layer X Y v v' d D g H) (pos : 1 ≤ d) (degree : ∀ a, #{b | X a b = true} ≤ d)
    (mem : h ∈ (nextRows X Y v D g H).solution) :
    Layer X Y v v' d (reached X v D) (g * h) (groupOf (nextRows X Y v D g H).solution) := by
  have coset : (nextRows X Y v D g H).solution = _ :=
    isos_eq_smul_aut (x := fun p : V × V => X p.1 p.2) L.invariant.rows mem
  have root : v ∈ reached X v D := mem_reached.2 (.inl rfl)
  have iff {k : Perm V} : k ∈ groupOf (nextRows X Y v D g H).solution ↔
      k ∈ H ∧ ∀ a ∈ reached X v D, ∀ b, X (k a) (k b) = X a b := by
    rw [coset, groupOf_smul, groupOf_coe]
    exact (mem_aut L.invariant.rows).trans <| and_congr_right fun _ =>
      ⟨fun h a ha b => h (a, b) (mem_product.2 ⟨ha, mem_univ b⟩), fun h p hp => h _ (mem_product.1 hp).1 _⟩
  have le : groupOf (nextRows X Y v D g H).solution ≤ H := fun _ h => (iff.1 h).1
  have split {b} (hb : b ∈ reached X v (reached X v D)) : b ∈ reached X v D ∨ ∃ a ∈ reached X v D, X a b = true :=
    (mem_reached.1 hb).elim (fun eq => .inl (eq ▸ root)) id
  have inv : Invariant (groupOf (nextRows X Y v D g H).solution) (reached X v (reached X v D)) := fun k hk b hb =>
    mem_reached.2 (.inr ((split hb).imp (L.invariant k (le hk) b) fun ⟨a, ha, edge⟩ =>
      ⟨_, L.invariant k (le hk) a ha, ((iff.1 hk).2 a ha b).trans edge⟩))
  refine ⟨by rw [L.rooted_next, coset, groupOf_smul, groupOf_coe, mul_smul], L.reached_subset, inv, fun a ha b hb => ?_,
    (madeOf_induced inv (L.invariant.mono le)).inGamma (inGamma_induced_of_card_orb_le fun b hb => ?_)
      ((isSection_induced_of_subset le L.invariant le_rfl).inGamma L.gamma)⟩
  · refine iff.2 ⟨L.free a (mt (subset_reached ·) ha) b (mt (subset_reached ·) hb), fun p hp q => ?_⟩
    have far {a} (ha : a ∉ reached X v (reached X v D)) : p ≠ a ∧ X p a = false :=
      ⟨fun eq => ha (subset_reached (eq ▸ hp)),
        Bool.eq_false_of_ne_true fun e => ha (mem_reached.2 (.inr (.inr ⟨p, hp, e⟩)))⟩
    rw [swap_apply_of_ne_of_ne (far ha).1 (far hb).1, swap_apply_def]
    split_ifs with eq eq
    exacts [by rw [eq, (far ha).2, (far hb).2], by rw [eq, (far ha).2, (far hb).2], rfl]
  obtain old | ⟨a, ha, edge⟩ := split hb
  · refine (card_le_card (t := {b}) fun q hq => ?_).trans pos
    obtain ⟨k, hk, rfl⟩ := mem_orb.1 hq
    exact mem_singleton.2 ((mem_fixing.1 hk).2 b old)
  · refine (card_le_card fun q hq => (mem_filter_univ _).2 ?_).trans (degree a)
    obtain ⟨k, hk, rfl⟩ := mem_orb.1 hq
    exact (congrArg (X · _) ((mem_fixing.1 hk).2 a ha)).symm.trans (((iff.1 hk.1).2 a ha b).trans edge)

theorem Layer.eq_component (L : Layer X Y v v' d D g H) (closed : reached X v D = D) : D = component X v := by
  refine Subset.antisymm L.subset fun b hb => ?_
  replace hb := mem_component.1 hb
  induction hb with
  | refl => exact closed.le (mem_reached.2 (.inl rfl))
  | tail _ edge ih => exact closed.le (mem_reached.2 (.inr (.inr ⟨_, ih, edge⟩)))

/-! ## From components to the whole graph -/

/-- The permutations that map the subgraph of `X` on `c` onto the subgraph of `Y` on `c'`. -/
def matched (X Y : V → V → Bool) (c c' : Finset V) : Set (Perm V) :=
  {g | g • c = c' ∧ ∀ a ∈ c, ∀ b ∈ c, Y (g a) (g b) = X a b}

omit [Fintype V] in
theorem isLocal_matched : IsLocal (matched X Y) where
  smul_eq h := h.1
  congr hg same := ⟨(image_congr fun a ha => same a ha).trans hg.1, fun a ha b hb => by
    rw [same a ha, same b hb, hg.2 a ha b hb]⟩
  trans {c d c' d' f g h} hf hg hh := by
    have eq : (g⁻¹ * h) • c = d := by rw [mul_smul, hh.1, ← hg.1, inv_smul_smul]
    have mem {a} (ha : a ∈ c) : (g⁻¹ * h) a ∈ d := eq ▸ (smul_mem_smul_finset_iff (g⁻¹ * h)).2 ha
    refine ⟨by rw [mul_assoc, mul_smul, eq, hf.1], fun a ha b hb => (hf.2 _ (mem ha) _ (mem hb)).trans ?_⟩
    rw [← hg.2 _ (mem ha) _ (mem hb), ← hh.2 a ha b hb]
    simp

theorem smul_component (h : g ∈ rooted X Y v v' (component X v)) : g • component X v = component Y v' := by
  refine Subset.antisymm (image_subset_iff.2 fun b hb => mem_component.2 ?_) fun b hb => ?_ <;>
    replace hb := mem_component.1 hb
  · induction hb with
    | refl => exact h.1 ▸ .refl
    | tail path edge ih => exact ih.tail ((h.2 _ (mem_component.2 path) _).trans edge)
  · induction hb with
    | refl => exact mem_smul_finset.2 ⟨v, mem_component.2 .refl, h.1⟩
    | @tail _ b _ edge ih =>
      obtain ⟨a, ha, rfl⟩ := mem_smul_finset.1 ih
      obtain ⟨b, rfl⟩ := g.surjective b
      exact mem_smul_finset.2 ⟨b, mem_component.2 ((mem_component.1 ha).tail ((h.2 a ha b).symm.trans edge)), rfl⟩

omit [DecidableEq V] in
theorem component_eq (symm : ∀ a b, X a b = X b a) (h : b ∈ component X a) : component X b = component X a := by
  replace h := mem_component.1 h
  induction h with
  | refl => rfl
  | tail _ edge ih =>
    refine Eq.trans (Finset.ext fun _ => ?_) ih
    rw [mem_component, mem_component]
    exact ⟨.head edge, .head ((symm ..).trans edge)⟩

/-- An isomorphism between two components maps the root somewhere. -/
theorem mem_matched_iff (symm : ∀ a b, Y a b = Y b a) {w : V} : g ∈ matched X Y (component X v) (component Y w) ↔
    ∃ v' ∈ component Y w, g ∈ rooted X Y v v' (component X v) := by
  refine ⟨fun h => ?_,
    fun ⟨v', mem, h⟩ => ⟨(smul_component h).trans (component_eq symm mem), fun a ha b _ => h.2 a ha b⟩⟩
  have iff {a} : g a ∈ component Y w ↔ a ∈ component X v := h.1 ▸ smul_mem_smul_finset_iff g
  refine ⟨g v, iff.2 (mem_component.2 .refl), rfl, fun a ha b => Bool.eq_iff_iff.2 ⟨fun edge => ?_, fun edge => ?_⟩⟩
  · exact (h.2 a ha b (iff.1 (mem_component.2 ((mem_component.1 (iff.2 ha)).tail edge)))).symm.trans edge
  · exact (h.2 a ha b (mem_component.2 ((mem_component.1 ha).tail edge))).trans edge

/-- The set of components. -/
def components (X : V → V → Bool) : Finset (Finset V) := univ.image fun v => component X v

theorem mem_componentwise_iff (symm : ∀ a b, Y a b = Y b a) :
    g ∈ componentwise (components X) (components Y) (matched X Y) ↔ ∀ a b, Y (g a) (g b) = X a b := by
  refine forall_mem_image.trans ⟨fun h a => ?_, fun h a _ => ⟨_, mem_image_of_mem _ (mem_univ (g a)),
    (mem_matched_iff symm).2 ⟨_, mem_component.2 .refl, rfl, fun a _ => h a⟩⟩⟩
  obtain ⟨_, mem, h⟩ := h (mem_univ a)
  obtain ⟨w, -, rfl⟩ := mem_image.1 mem
  obtain ⟨_, -, h⟩ := (mem_matched_iff symm).1 h
  exact h.2 a (mem_component.2 .refl)

end GraphIsomorphism.Degree
