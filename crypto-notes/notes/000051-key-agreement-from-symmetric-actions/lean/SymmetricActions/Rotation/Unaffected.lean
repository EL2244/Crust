import SymmetricActions.Rotation.Model

/-! # Two points that cause no loss separately cause none together (Lemma 10.10)

Suppose that `p` and `v` lose some clusters together. Holding `v` still, move these clusters to new places; this takes `p` to
some `p'`. Once `p` is held still, `v` alone causes a loss, so by induction on the number of such losses, `p` and `p'` together
lose all that `p'` and `v` do. Symmetrically they lose all that `p` and `v` do. So the loss has grown, and it cannot grow
forever. -/

noncomputable section
namespace SymmetricActions.Model
open Equiv Filter Finset

variable {r : ℕ} (M : Model r) {B B' E F : Finset ℕ} {p p' v u d : ℕ} {σ : Perm ℕ}

theorem finite_lost (F : Finset ℕ) : {u | ¬M.Keeps F u}.Finite :=
  eventually_cofinite.1 (Nat.cofinite_eq_atTop ▸ (M.mostSurvive F).keeps)

/-- The clusters that are lost when `F` is held still. -/
def lost (F : Finset ℕ) : Finset ℕ := (M.finite_lost F).toFinset

theorem mem_lost : u ∈ M.lost F ↔ ¬M.Keeps F u := Set.Finite.mem_toFinset _

theorem lost_mono (h : B ⊆ B') : M.lost B ⊆ M.lost B' := fun _ hu =>
  M.mem_lost.2 fun keeps => M.mem_lost.1 hu (keeps.anti h)

/-- The point `v` causes `d` losses in succession over subsets of `B` (Definition 10.8). -/
def Causes (v d : ℕ) (B : Finset ℕ) : Prop :=
  ∃ (S : ℕ → Finset ℕ) (u : ℕ → ℕ), Monotone S ∧ (∀ i, S i ⊆ B) ∧
    ∀ i < d, u i ∉ M.lost (S i) ∧ u i ∈ M.lost (insert v (S i)) ∧ ∀ j < d, u i = u j → i = j

theorem causes_zero : M.Causes v 0 B := ⟨fun _ => B, id, monotone_const, fun _ => subset_rfl, nofun⟩

variable {M}

theorem Causes.mono (h : M.Causes v d B) (sub : B ⊆ B') : M.Causes v d B' :=
  let ⟨S, u, grows, within, h⟩ := h
  ⟨S, u, grows, fun i => (within i).trans sub, h⟩

theorem Causes.lt (h : M.Causes v d B) : d < r := by
  by_contra! deep
  obtain ⟨S, u, grows, within, h⟩ := h
  obtain ⟨i, keeps⟩ := (M.mostSurvive B).keeps_some (S := fun i => S i) (u := fun i => u i) v (fun _ _ le => grows le)
    (fun _ => within _) (fun i j eq => Fin.ext ((h i (by omega)).2.2 j (by omega) eq))
    fun i => not_not.1 (mt M.mem_lost.2 (h i (by omega)).1)
  exact M.mem_lost.1 (h i (by omega)).2.1 keeps

theorem Causes.succ (h : M.Causes v d B) (sub : B ⊆ B') (before : u ∉ M.lost B') (after : u ∈ M.lost (insert v B'))
    (new : u ∉ M.lost (insert v B)) : M.Causes v (d + 1) B' := by
  obtain ⟨S, w, grows, within, h⟩ := h
  have old (i) (hi : i < d) : w i ≠ u := fun eq => new (eq ▸ M.lost_mono (insert_subset_insert v (within i)) (h i hi).2.1)
  refine ⟨fun i => if i < d then S i else B', fun i => if i < d then w i else u, fun i j le => ?_, fun i => ?_, by grind⟩
  · dsimp only
    split_ifs
    exacts [grows le, (within i).trans sub, by omega, le_rfl]
  · dsimp only
    split_ifs
    exacts [(within i).trans sub, subset_rfl]

variable (M)

/-- One more point loses fewer than `r` clusters. -/
theorem card_loss_lt (h : M.lost B ⊆ E) (v : ℕ) : (M.lost (insert v B) \ E).card < r := by
  by_contra! many
  let u (i : Fin r) := (M.lost (insert v B) \ E).equivFin.symm (i.castLE many)
  obtain ⟨i, keeps⟩ := (M.mostSurvive B).keeps_some (S := fun _ => B) (u := fun i => u i) v monotone_const (fun _ => subset_rfl)
    (Subtype.val_injective.comp ((Equiv.injective _).comp (Fin.castLE_injective _)))
    fun i => not_not.1 fun gone => (mem_sdiff.1 (u i).2).2 (h (M.mem_lost.2 gone))
  exact M.mem_lost.1 (mem_sdiff.1 (u i).2).1 keeps

/-- Clusters that are not lost can be moved far away, while the other clusters below `N` stay. -/
theorem exists_move_away (N : ℕ) (Δ : Finset ℕ) (h : ∀ u ∈ Δ, u < N ∧ u ∉ M.lost F) :
    ∃ σ ∈ M.moves F, ∀ u < N, if u ∈ Δ then N ≤ σ u else σ u = u := by
  induction Δ using Finset.induction_on with
  | empty => exact ⟨1, one_mem _, by simp⟩
  | insert a Δ new ih =>
    obtain ⟨σ, hσ, away⟩ := ih fun u hu => h u (mem_insert_of_mem hu)
    obtain ⟨lt, kept⟩ := h a (mem_insert_self ..)
    obtain ⟨K, far⟩ := eventually_atTop.1 ((M.mostSurvive F).keeps.and (M.finitary hσ))
    obtain ⟨keeps, fixed⟩ := far (K + N) (by omega)
    refine ⟨σ * cycle a (K + N) (K + N + 1), mul_mem hσ ((M.mostSurvive F).cycle_mem (not_not.1 (mt M.mem_lost.2 kept)) keeps
      (far _ (by omega)).1 (by omega)), fun u hu => ?_⟩
    rw [Perm.mul_apply, cycle_apply (by omega) (by omega) (by omega)]
    have := away u hu
    clear far away h ih
    grind

/-! ## A symmetry that holds `B` still and takes `p` to `p'` carries losses along -/

theorem keeps_of_arrow {π : Finset (ℕ × ℕ)} (h : M.Arrow σ π) (onto : ∀ q ∈ B', ∃ p ∈ B, (p, q) ∈ π) (keeps : M.Keeps B u) :
    M.Keeps B' (σ u) := fun N => by
  obtain ⟨K, fixed⟩ := eventually_atTop.1 (M.finitary h)
  obtain ⟨g, hg, far⟩ := keeps (N + K)
  have : M.Arrow (σ * g) (π.filter (·.1 ∈ B)) := M.mul hg h (by simp +contextual)
  refine ⟨σ * g * σ⁻¹, M.quotient h this (by simp only [mem_diag, mem_filter]; grind), ?_⟩
  rw [Perm.mul_apply, Perm.mul_apply, show σ⁻¹ (σ u) = u from σ.symm_apply_apply u, fixed _ (by omega)]
  omega

theorem lost_of_arrow {π : Finset (ℕ × ℕ)} (h : M.Arrow σ π) (into : ∀ p ∈ B, ∃ q ∈ B', (p, q) ∈ π)
    (onto : ∀ q ∈ B', ∃ p ∈ B, (p, q) ∈ π) : σ u ∈ M.lost B' ↔ u ∈ M.lost B := by
  rw [mem_lost, mem_lost, not_iff_not]
  exact ⟨fun keeps => σ.symm_apply_apply u ▸
    M.keeps_of_arrow (M.inv (τ := π.image Prod.swap) h (by simp)) (by simpa using into) keeps, M.keeps_of_arrow h onto⟩

theorem lost_transport (h : M.Arrow σ (insert (p, p') (still B))) (sub : F ⊆ B) (u : ℕ) :
    σ u ∈ M.lost (insert p' F) ↔ u ∈ M.lost (insert p F) := by
  have same {q} (hq : q ∈ F) : (q, q) ∈ insert (p, p') (still B) := by simp [sub hq]
  apply M.lost_of_arrow h <;> rw [forall_mem_insert] <;>
    exact ⟨⟨_, mem_insert_self .., mem_insert_self ..⟩, fun q hq => ⟨q, mem_insert_of_mem hq, same hq⟩⟩

theorem Causes.transport {M : Model r} (h : M.Causes p d B) (arrow : M.Arrow σ (insert (p, p') (still B'))) (sub : B ⊆ B') :
    M.Causes p' d B := by
  obtain ⟨S, u, grows, within, h⟩ := h
  refine ⟨S, σ ∘ u, grows, within, fun i hi => ?_⟩
  have sub := (within i).trans sub
  have same : σ (u i) ∈ M.lost (S i) ↔ u i ∈ M.lost (S i) := by
    apply M.lost_of_arrow arrow <;> exact fun q hq => ⟨q, hq, by simp [sub hq]⟩
  simpa only [Function.comp_apply, same, M.lost_transport arrow sub, σ.injective.eq_iff] using h i hi

/-! ## The induction -/

/-- Over `B`, neither `p` nor `v` loses a cluster outside `E`. Before that, they have caused `j` losses between them. -/
def Harmless (j : ℕ) (B E : Finset ℕ) (p v : ℕ) : Prop :=
  M.lost (insert p B) ⊆ E ∧ M.lost (insert v B) ⊆ E ∧ ∃ d d', j ≤ d + d' ∧ M.Causes p d B ∧ M.Causes v d' B

/-- The clusters outside `E` that they lose together. -/
def loss (B E : Finset ℕ) (p v : ℕ) : Finset ℕ := M.lost (insert v (insert p B)) \ E

theorem loss_comm : M.loss B E p v = M.loss B E v p := by rw [loss, loss, insert_comm]

variable {M} {j d' : ℕ}

/-- If `p` and `v` lose anything, hold `p` still. Then `v` has caused one more loss, so it adds nothing to the loss of `p'`. -/
theorem loss_subset (ih : ∀ B E p v, M.Harmless (j + 1) B E p v → M.loss B E p v = ∅) (hp : M.lost (insert p B) ⊆ E)
    (h : M.Harmless j B E p' v) (some : (M.loss B E p v).Nonempty) (apart : Disjoint (M.loss B E p' v) (M.loss B E p v)) :
    M.loss B E p' v ⊆ M.loss B E p p' := fun x hx => by
  obtain ⟨-, hv, d, d', le, causes, causes'⟩ := h
  obtain ⟨u, hu⟩ := some
  obtain ⟨gone, out⟩ := mem_sdiff.1 hu
  have none := ih (insert p B) (M.lost (insert p' (insert p B)) ∪ M.lost (insert v (insert p B))) p' v
    ⟨subset_union_left, subset_union_right, d, d' + 1, by omega, causes.mono (subset_insert ..),
      causes'.succ (subset_insert ..) (mt (@hp u) out) gone (mt (@hv u) out)⟩
  obtain ⟨gone, out⟩ := mem_sdiff.1 hx
  exact mem_sdiff.2 ⟨(mem_union.1 (sdiff_eq_empty_iff_subset.1 none
    (M.lost_mono (by grind only [subset_iff, mem_insert]) gone))).resolve_right
    fun h => disjoint_left.1 apart hx (mem_sdiff.2 ⟨h, out⟩), out⟩

/-- A pair that loses something gives a pair that loses more. -/
theorem exists_larger_loss (ih : ∀ B E p v, M.Harmless (j + 1) B E p v → M.loss B E p v = ∅) (h : M.Harmless j B E p v)
    (some : (M.loss B E p v).Nonempty) :
    ∃ q q', M.Harmless j B E q q' ∧ (M.loss B E p v).card < (M.loss B E q q').card := by
  obtain ⟨hp, hv, d, d', le, causes, causes'⟩ := h
  wlog deeper : d' ≤ d generalizing p v d d'
  · rw [loss_comm] at some ⊢
    exact this some hv hp d' d (by omega) causes' causes (by omega)
  obtain ⟨N, below⟩ := (E ∪ M.loss B E p v).exists_nat_subset_range
  obtain ⟨σ, hσ, away⟩ := M.exists_move_away (F := insert v B) N (M.loss B E p v) fun u hu =>
    ⟨mem_range.1 (below (mem_union_right _ hu)), mt (@hv u) (mem_sdiff.1 hu).2⟩
  obtain ⟨p', arrow⟩ := M.extend hσ p
  have stay {u} (hu : u ∈ E) : σ u = u := by
    simpa [loss, hu] using away u (mem_range.1 (below (mem_union_left _ hu)))
  have keep (u) : σ u ∈ E ↔ u ∈ E := ⟨fun h => σ.injective (stay h) ▸ h, fun h => (stay h).symm ▸ h⟩
  have moved (u) : σ u ∈ M.loss B E p' v ↔ u ∈ M.loss B E p v := by
    rw [loss, loss, Finset.mem_sdiff, Finset.mem_sdiff, keep, insert_comm v, insert_comm v, M.lost_transport arrow subset_rfl]
  have hp' : M.lost (insert p' B) ⊆ E := σ.surjective.forall.2 fun u hu =>
    (keep u).2 (hp ((M.lost_transport arrow (subset_insert ..) u).1 hu))
  have apart : Disjoint (M.loss B E p' v) (M.loss B E p v) := disjoint_left.2 <| σ.surjective.forall.2 fun u hu hu' => by
    have far := away u (mem_range.1 (below (mem_union_right _ ((moved u).1 hu))))
    rw [ite_eq_left ((moved u).1 hu)] at far
    exact (mem_range.1 (below (mem_union_right _ hu'))).not_ge far
  have copy := causes.transport arrow (subset_insert ..)
  obtain ⟨u, hu⟩ := some
  have new := loss_subset ih hp ⟨hp', hv, d, d', le, copy, causes'⟩ ⟨u, hu⟩ apart ((moved u).2 hu)
  have old := loss_subset ih hp' ⟨hp, hv, d, d', le, causes, causes'⟩ ⟨σ u, (moved u).2 hu⟩ apart.symm
  rw [M.loss_comm (p := p') (v := p)] at old
  exact ⟨p, p', ⟨hp, hp', d, d, by omega, causes, copy⟩,
    card_lt_card ⟨old, fun sub => disjoint_left.1 apart ((moved u).2 hu) (sub new)⟩⟩

theorem Harmless.loss_eq_empty (h : M.Harmless j B E p v) : M.loss B E p v = ∅ := by
  induction left : 2 * r - j generalizing j B E p v with
  | zero =>
    obtain ⟨-, -, d, d', le, causes, causes'⟩ := h
    have := causes.lt
    have := causes'.lt
    omega
  | succ k ih =>
    by_contra some
    have grows (t : ℕ) : ∃ q q', M.Harmless j B E q q' ∧ t < (M.loss B E q q').card := by
      induction t with
      | zero => exact ⟨p, v, h, card_pos.2 (nonempty_iff_ne_empty.2 some)⟩
      | succ t before =>
        obtain ⟨q, q', h, lt⟩ := before
        obtain ⟨q, q', h, lt'⟩ := exists_larger_loss (fun _ _ _ _ h => ih h (by omega)) h (card_pos.1 (by omega))
        exact ⟨q, q', h, by omega⟩
    obtain ⟨q, q', h, lt⟩ := grows r
    exact lt.asymm (M.card_loss_lt h.1 q')

/-- **Two points together.** If all the clusters survive `p` and all survive `v`, then they survive both. -/
theorem two_points (M : Model r) (hp : ∀ β ≥ 2, cycle 0 1 β ∈ M.moves {p}) (hv : ∀ β ≥ 2, cycle 0 1 β ∈ M.moves {v}) :
    cycle 0 1 2 ∈ M.moves {v, p} := by
  have none {F} (h : ∀ β ≥ 2, cycle 0 1 β ∈ M.moves F) : M.lost F ⊆ ∅ := fun u hu => (M.mem_lost.1 hu).elim fun N => by
    obtain ⟨σ, hσ, eq⟩ : ∃ σ ∈ M.moves F, σ u = 1 := by
      obtain rfl | rfl | le : u = 0 ∨ u = 1 ∨ 2 ≤ u := by omega
      · exact ⟨_, h 2 le_rfl, by decide⟩
      · exact ⟨1, one_mem _, rfl⟩
      · exact ⟨_, inv_mem (h u le), Perm.inv_eq_iff_eq.2 (by grind only [cycle_apply])⟩
    exact ⟨_, mul_mem (h (N + 2) (by omega)) hσ, by rw [Perm.mul_apply, eq]; grind only [cycle_apply]⟩
  have : M.Harmless 0 ∅ ∅ p v := ⟨none hp, none hv, 0, 0, le_rfl, M.causes_zero, M.causes_zero⟩
  have keeps (u) : M.Keeps {v, p} u := not_not.1 fun gone =>
    notMem_empty u (sdiff_eq_empty_iff_subset.1 this.loss_eq_empty (M.mem_lost.2 gone))
  exact (M.mostSurvive _).cycle_mem (keeps 0) (keeps 1) (keeps 2) (by decide)

end SymmetricActions.Model
