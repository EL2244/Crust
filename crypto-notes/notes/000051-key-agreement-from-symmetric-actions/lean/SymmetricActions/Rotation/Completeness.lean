import SymmetricActions.Rotation.LinkRule
import SymmetricActions.Rotation.Unaffected

/-! # What holds in every model has a derivation

This is Henkin's construction. A condition that cannot be refuted is extended again and again, so as to decide every atom
and to meet every instance of every rule. The atoms that are asserted in the end form a model. -/

noncomputable section
namespace SymmetricActions
open Equiv Filter

namespace Condition
variable {r : ℕ} {c c' : Condition} {A : Atom}

instance : Preorder Condition := .lift fun c => (c.clusters, c.points, c.asserted, c.denied)

theorem Knows.mono (h : c.Knows A) (le : c ≤ c') : c'.Knows A :=
  ⟨fun t ht => (h.1 t ht).imp (·.trans_le le.1) (·.trans_le le.1), fun t ht => (h.2 t ht).imp (·.trans_le le.2.1) (·.trans_le le.2.1)⟩

theorem knows_rotates {i j k : ℕ} {S : Finset ℕ} (hi : i < c.clusters) (hj : j < c.clusters) (hk : k < c.clusters)
    (hS : ∀ p ∈ S, p < c.points) : c.Knows (rotates i j k S) :=
  ⟨by simp [rotates, hi, hj, hk], fun ⟨p, q⟩ h => by obtain ⟨hp, rfl : p = q⟩ := Finset.mem_diag.1 h; exact ⟨hS p hp, hS p hp⟩⟩

theorem le_assert : c ≤ c.assert A := ⟨le_rfl, le_rfl, Set.subset_insert .., le_rfl⟩
theorem le_deny : c ≤ c.deny A := ⟨le_rfl, le_rfl, le_rfl, Set.subset_insert ..⟩
theorem le_newPoint : c ≤ c.newPoint := ⟨le_rfl, Nat.le_succ _, le_rfl⟩
theorem le_newCluster : c ≤ c.newCluster := ⟨Nat.le_succ _, le_rfl, fun _ h => .inr (.inr h), le_rfl⟩

theorem Valid.assert (h : c.Valid) (known : c.Knows A) : (c.assert A).Valid :=
  ⟨h.two, Set.forall_mem_insert.2 ⟨known, h.asserted⟩, h.denied, fun β le lt => (h.survives β le lt).imp .inr .inr⟩

theorem Valid.deny (h : c.Valid) (known : c.Knows A) : (c.deny A).Valid :=
  { h with denied := Set.forall_mem_insert.2 ⟨known, h.denied⟩ }

theorem Valid.newPoint (h : c.Valid) : c.newPoint.Valid :=
  ⟨⟨h.two.1, h.two.2.step⟩, fun A hA => (h.asserted A hA).mono le_newPoint, fun A hA => (h.denied A hA).mono le_newPoint, h.survives⟩

theorem Valid.newCluster (h : c.Valid) : c.newCluster.Valid := by
  have known {p} (hp : p < 2) : c.newCluster.Knows (rotates 0 1 c.clusters {p}) :=
    knows_rotates (Nat.succ_pos _) h.two.1.step (Nat.lt_succ_self _) (by simpa [Condition.newCluster] using hp.trans_le h.two.2)
  refine ⟨⟨h.two.1.step, h.two.2⟩, ?_, fun A hA => (h.denied A hA).mono le_newCluster, fun β le lt => ?_⟩
  · rintro A (rfl | rfl | hA)
    exacts [known (by decide), known (by decide), (h.asserted A hA).mono le_newCluster]
  · obtain lt | rfl := Nat.lt_succ_iff_lt_or_eq.1 lt
    exacts [(h.survives β le lt).imp (.inr ∘ .inr) (.inr ∘ .inr), ⟨.inl rfl, .inr (.inl rfl)⟩]

/-- `c` has an extension with the property `D` that cannot be refuted. -/
def Reaches (r : ℕ) (c : Condition) (D : Condition → Prop) : Prop := ∃ c', c ≤ c' ∧ c'.Valid ∧ ¬c'.Refutable r ∧ D c'

/-- Every condition that cannot be refuted has such an extension. -/
def Dense (r : ℕ) (D : Condition → Prop) : Prop := ∀ c : Condition, c.Valid → ¬c.Refutable r → c.Reaches r D

theorem dense_names (pos : 0 < r) (N : ℕ) : Dense r fun c => N ≤ c.clusters ∧ N ≤ c.points := fun c valid consistent => by
  induction N with
  | zero => exact ⟨c, le_rfl, valid, consistent, Nat.zero_le _, Nat.zero_le _⟩
  | succ N ih =>
    obtain ⟨c', le, valid, consistent, many⟩ := ih
    exact ⟨c'.newCluster.newPoint, le.trans (le_newCluster.trans le_newPoint), valid.newCluster.newPoint,
      fun h => consistent (.of_newCluster pos valid h.of_newPoint), many.imp Nat.succ_le_succ Nat.succ_le_succ⟩

/-- To show that a property is dense, we may assume that many names are in use. -/
theorem dense_of_names (pos : 0 < r) {D : Condition → Prop} (names : Finset ℕ)
    (h : ∀ c : Condition, c.Valid → ¬c.Refutable r → (∀ i ∈ names, i < c.clusters ∧ i < c.points) → c.Reaches r D) : Dense r D :=
  fun c valid consistent => by
    obtain ⟨N, below⟩ := names.exists_nat_subset_range
    obtain ⟨c', le, valid, consistent, many⟩ := dense_names pos N c valid consistent
    exact (h c' valid consistent fun i hi => by have := Finset.mem_range.1 (below hi); omega).imp fun _ => And.imp_left le.trans

theorem dense_decides (pos : 0 < r) (A : Atom) : Dense r fun c => A ∈ c.asserted ∨ A ∈ c.denied :=
  dense_of_names pos ((A.1.toFinset ∪ A.2).biUnion fun t => {t.1, t.2}) fun c valid consistent names => by
    have known : c.Knows A := by
      simp only [Finset.mem_biUnion, Finset.mem_union, List.mem_toFinset] at names
      exact ⟨fun t ht => ⟨(names _ ⟨t, .inl ht, by simp⟩).1, (names _ ⟨t, .inl ht, by simp⟩).1⟩,
        fun t ht => ⟨(names _ ⟨t, .inr ht, by simp⟩).2, (names _ ⟨t, .inr ht, by simp⟩).2⟩⟩
    by_cases yes : (c.assert A).Refutable r
    · exact ⟨_, le_deny, valid.deny known, fun no => consistent (yes.of_cases no), .inr (.inl rfl)⟩
    · exact ⟨_, le_assert, valid.assert known, yes, .inl (.inl rfl)⟩

theorem dense_extend (pos : 0 < r) (A : Atom) (v : ℕ) :
    Dense r fun c => A ∈ c.denied ∨ ∃ p, (A.1, insert (v, p) A.2) ∈ c.asserted :=
  dense_of_names pos {v} fun c₀ valid consistent names => by
    obtain ⟨c, le, valid, consistent, yes | no⟩ := dense_decides pos A c₀ valid consistent
    · have hv : v < c.points := (names v (by simp)).2.trans_le le.2.1
      have known := (valid.asserted A yes).mono le_newPoint
      exact ⟨c.newPoint.assert (A.1, insert (v, c.points) A.2), le.trans (le_newPoint.trans le_assert),
        valid.newPoint.assert ⟨known.1, (Finset.forall_mem_insert ..).2 ⟨⟨Nat.lt_succ_of_lt hv, Nat.lt_succ_self _⟩, known.2⟩⟩,
        fun h => consistent (h.of_extend valid yes hv), .inr ⟨_, .inl rfl⟩⟩
    · exact ⟨c, le, valid, consistent, .inl no⟩

theorem dense_link (pos : 0 < r) (l : Link r) (N : ℕ) :
    Dense r fun c => ∃ β ≥ N, (∃ x, l.premise β x ∈ c.denied) ∨ ∃ x, l.conclusion β x ∈ c.asserted :=
  dense_of_names pos ({N, l.v} ∪ l.T ∪ Finset.univ.image l.u ∪ Finset.univ.image l.u') fun c valid consistent names => by
    have known (i) : l.u i < c.clusters ∧ l.u' i < c.clusters := ⟨(names _ (by simp)).1, (names _ (by simp)).1⟩
    have old (i) := (known i).imp Nat.lt_succ_of_lt Nat.lt_succ_of_lt
    have hT (p) (hp : p ∈ l.T) : p < c.points := (names _ (by simp [hp])).2
    have large := (names N (by simp)).1.le
    by_contra stuck
    refine consistent (.of_link pos valid l known (fun x => not_not.1 fun h => stuck ?_) fun x => not_not.1 fun h => stuck ?_)
    · refine ⟨_, le_newCluster.trans le_deny, valid.newCluster.deny ?_, h, _, large, .inl ⟨x, .inl rfl⟩⟩
      obtain ⟨_ | _, i⟩ := x
      · exact knows_rotates (old _).2 (Nat.lt_succ_self _) (old _).2 hT
      · exact knows_rotates (old _).1 (Nat.lt_succ_self _) (old _).1 fun p hp => hT p (l.within i hp)
    · refine ⟨_, le_newCluster.trans le_assert, valid.newCluster.assert ?_, h, _, large, .inr ⟨x, .inl rfl⟩⟩
      exact knows_rotates (Nat.lt_succ_self _) (old _).1 (old _).2
        ((Finset.forall_mem_insert ..).2 ⟨(names _ (by simp)).2, fun p hp => hT p (l.within _ hp)⟩)

theorem dense_sum {ι κ : Type} {D : ι → Condition → Prop} {D' : κ → Condition → Prop} (h : ∀ i, Dense r (D i))
    (h' : ∀ k, Dense r (D' k)) : ∀ x, Dense r (Sum.elim D D' x) := Sum.forall.2 ⟨h, h'⟩

/-- A chain of conditions that meets countably many dense properties, by the lemma of Rasiowa and Sikorski. -/
theorem exists_chain {ι : Type} [Countable ι] {D : ι → Condition → Prop} (dense : ∀ i, Dense r (D i))
    (valid : c.Valid) (consistent : ¬c.Refutable r) : ∃ chain : ℕ → Condition, chain 0 = c ∧ Monotone chain ∧
      (∀ t, (chain t).Valid ∧ ¬(chain t).Refutable r) ∧ ∀ i, ∃ t, D i (chain t) := by
  have := Encodable.ofCountable ι
  let cofinal (i : ι) : Order.Cofinal {c : Condition // c.Valid ∧ ¬c.Refutable r} := ⟨{c | D i c}, fun c =>
    let ⟨c', le, valid, consistent, met⟩ := dense i c c.2.1 c.2.2
    ⟨⟨c', valid, consistent⟩, met, le⟩⟩
  let chain := Order.sequenceOfCofinals ⟨c, valid, consistent⟩ cofinal
  exact ⟨fun t => chain t, rfl, Order.sequenceOfCofinals.monotone _ cofinal, fun t => (chain t).2,
    fun i => ⟨_, Order.sequenceOfCofinals.encode_mem _ cofinal i⟩⟩

instance : Countable (Link r) :=
  Function.Injective.countable (f := fun l : Link r => (l.S, l.T, l.v, l.u, l.u')) (by rintro ⟨⟩ ⟨⟩ ⟨⟩; rfl)

/-- **Completeness.** A condition that cannot be refuted has a model. -/
theorem exists_model (pos : 0 < r) (valid : c.Valid) (consistent : ¬c.Refutable r) : ∃ M : Model r,
    (∀ β ≥ 2, cycle 0 1 β ∈ M.moves {0} ∧ cycle 0 1 β ∈ M.moves {1}) ∧ ∀ A ∈ c.denied, ¬M.Arrow (permOfWord A.1) A.2 := by
  obtain ⟨c, rfl, mono, good, met⟩ := exists_chain (ι := Atom ⊕ Atom × ℕ ⊕ Link r × ℕ ⊕ ℕ)
    (dense_sum (dense_decides pos) <| dense_sum (fun x => dense_extend pos x.1 x.2) <|
      dense_sum (fun x => dense_link pos x.1 x.2) (dense_names pos)) valid consistent
  let Holds (A : Atom) := ∀ᶠ t in atTop, A ∈ (c t).asserted
  have asserted {A t} (h : A ∈ (c t).asserted) : Holds A := eventually_atTop.2 ⟨t, fun _ le => (mono le).2.2.1 h⟩
  have denied {A t} (h : A ∈ (c t).denied) : ∀ᶠ t in atTop, A ∈ (c t).denied := eventually_atTop.2 ⟨t, fun _ le => (mono le).2.2.2 h⟩
  have forced {A} (h : ∀ᶠ t in atTop, A ∈ (c t).denied → (c t).Refutable r) : Holds A := by
    obtain ⟨t, yes | no⟩ := met (.inl A)
    · exact asserted yes
    · obtain ⟨t, no, h⟩ := ((denied no).and h).exists
      exact ((good t).2 (h no)).elim
  let Arrow (σ : Perm ℕ) (π) := ∃ word, permOfWord word = σ ∧ Holds (word, π)
  have identity {τ} (same : ∀ p q, (p, q) ∈ τ → p = q) : Holds ([], τ) := forced (.of_forall fun _ => .of_identity same)
  have fails {A : Atom} {π t} (no : A ∈ (c t).denied) (sub : A.2 ⊆ π) : ¬Arrow (permOfWord A.1) π := fun ⟨word, eq, yes⟩ => by
    obtain ⟨t, one, yes, no⟩ := ((identity (τ := still (π.image Prod.fst)) (by simp)).and (yes.and (denied no))).exists
    exact (good t).2 (.of_quotient (good t).1 one yes no eq.symm fun p q mem =>
      ⟨p, Finset.mem_diag.2 ⟨Finset.mem_image.2 ⟨_, sub mem, rfl⟩, rfl⟩, sub mem⟩)
  have survives (β) (le : 2 ≤ β) : Arrow (cycle 0 1 β) (still {0}) ∧ Arrow (cycle 0 1 β) (still {1}) := by
    obtain ⟨t, many, -⟩ := met (.inr (.inr (.inr (β + 1))))
    exact ((good t).1.survives β le many).imp (⟨[(0, 1), (1, β)], rfl, asserted ·⟩) (⟨[(0, 1), (1, β)], rfl, asserted ·⟩)
  refine ⟨⟨Arrow, fun ⟨word, eq, _⟩ => eq ▸ permOfWord_finitary word, fun same => ⟨[], rfl, identity same⟩, ?_, ?_, ?_, ?_⟩,
    survives, fun A no => fails no subset_rfl⟩
  · rintro _ _ π π' τ ⟨word, rfl, h⟩ ⟨word', rfl, h'⟩ sub
    exact ⟨_, permOfWord_quotient word word', forced ((h.and h').mono fun t h no =>
      .of_quotient (good t).1 h.1 h.2 no (permOfWord_quotient word word') sub)⟩
  · rintro _ π ⟨word, rfl, h⟩ v
    obtain ⟨t, no | ⟨p, yes⟩⟩ := met (.inr (.inl ((word, π), v)))
    exacts [(fails no subset_rfl ⟨word, rfl, h⟩).elim, ⟨p, word, rfl, asserted yes⟩]
  · exact fun β le => ⟨[(0, 1), (1, β)], rfl, forced (.of_forall fun _ no => (fails no (Finset.empty_subset _) (survives β le).1).elim)⟩
  · intro l N h
    obtain ⟨t, β, le, ⟨⟨_ | _, i⟩, no⟩ | ⟨x, yes⟩⟩ := met (.inr (.inr (.inl (l, N))))
    exacts [(fails no subset_rfl (h β le i).2).elim, (fails no subset_rfl (h β le i).1).elim,
      ⟨β, le, x.1, x.2, (l.conclusion β x).1, rfl, asserted yes⟩]

end Condition

/-- The cluster 2 survives the point 0 and survives the point 1, but it does not survive both. -/
def jointLoss : Condition := (Condition.newCluster ⟨2, 2, ∅, ∅⟩).deny (rotates 0 1 2 {1, 0})

/-- **Lemma 10.10,** as a derivation. -/
theorem jointLoss_refutable {r : ℕ} (pos : 0 < r) : jointLoss.Refutable r := by
  by_contra consistent
  have start : Condition.Valid ⟨2, 2, ∅, ∅⟩ := ⟨⟨le_rfl, le_rfl⟩, nofun, nofun, fun _ le lt => (lt.not_ge le).elim⟩
  obtain ⟨M, survives, denied⟩ := Condition.exists_model pos
    (start.newCluster.deny (Condition.knows_rotates (by decide) (by decide) (by decide) (by decide))) consistent
  exact denied _ (.inl rfl) (M.two_points (fun β h => (survives β h).1) fun β h => (survives β h).2)

end SymmetricActions
