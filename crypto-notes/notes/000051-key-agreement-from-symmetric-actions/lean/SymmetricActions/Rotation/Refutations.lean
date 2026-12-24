import SymmetricActions.Rotation.Names
import Shared.Complexity.PolyTime.Search.Numbering

/-! # The rules of the model can be used in a refutation

Each theorem says that a condition is refutable if all the conditions to which one rule leads are. -/

noncomputable section
namespace SymmetricActions
open Equiv Complexity Formula Filter

/-- A position in a square of cells that is large enough for `n` points. -/
abbrev Spot (r n : ℕ) : Type := Place r (r.nthRoot n) × Place r (r.nthRoot n)

variable {r : ℕ} {c : Condition} {A : Atom}

namespace Situation
variable {α : Type} {e : α → Tree} {n ζ y : α → ℕ} {room : ℕ} {s : Scene e n ζ y} {X Y Z : ∀ a, Formula (n a)}
  (h : Situation r room c s X Y)
include h

theorem assume (hZ : PTime e Z) : Situation r room c s (fun a => X a ⋏ Z a) Y :=
  have left : Derives e (fun a => X a ⋏ Z a) X := .entails (fun _ => .left) (ptime_and h.supply.source hZ) h.supply.source
  { h with supply := left.trans h.supply, asserted := fun A hA => left.trans (h.asserted A hA) }

theorem assumed (hZ : PTime e Z) : Derives e (fun a => X a ⋏ Z a) Z := .entails (fun _ => .right) (ptime_and h.supply.source hZ) hZ

theorem extend (ι : α → Type) [∀ a, Coded (ι a)] : Situation r room c (s.extend ι) (fun p => X p.1) fun p => Y p.1 :=
  ⟨fun p => h.apart p.1, fun p => h.cluster_mem p.1, fun p => h.cells p.1, fun p => h.cell_subset p.1, fun p => h.enough p.1,
    h.supply.pull Sigma.fst ptree_ext, fun A hA => (h.asserted A hA).pull Sigma.fst ptree_ext,
    fun A hA => (h.denied A hA).pull Sigma.fst ptree_ext, h.explicit.weaken⟩

theorem assert (A : Atom) : Situation r room (c.assert A) s (fun a => X a ⋏ s.means A a) Y :=
  have h' := h.assume (s.ptime_means A)
  { h' with asserted := Set.forall_mem_insert.2 ⟨h.assumed (s.ptime_means A), h'.asserted⟩ }

theorem deny (A : Atom) : Situation r room (c.deny A) s X fun a => Y a ⋎ s.means A a :=
  have explicit := ptime_or h.explicit (s.ptime_means A)
  { h with explicit, denied := Set.forall_mem_insert.2 ⟨.entails (fun _ => .inr) (s.ptime_means A) explicit,
      fun B hB => (h.denied B hB).weaken (fun _ => .inl) explicit⟩ }

theorem newPoint (valid : c.Valid) {p : ∀ a, Fin (n a)} (hp : PTime e p) :
    Situation r room c.newPoint (s.withPoint c.points hp) X Y :=
  have old (i) (hi : i < c.points) : (s.withPoint c.points hp).point i = s.point i := funext fun _ => ite_eq_right hi.ne
  have same {A} (known : c.Knows A) := s.means_congr (s' := s.withPoint c.points hp) known rfl (fun _ _ => rfl) old
  { h with
    supply := by
      simp only [Scene.survives, old 0 (Nat.lt_of_succ_lt valid.two.2), old 1 valid.two.2]
      exact h.supply
    asserted := fun A hA => same (valid.asserted A hA) ▸ h.asserted A hA
    denied := fun A hA => same (valid.denied A hA) ▸ h.denied A hA }

/-- A cluster that meets no named cluster can be given the next name. -/
theorem newCluster (valid : c.Valid) {β : ∀ a, Cluster (n a) (ζ a)} (hβ : PTime e β)
    (fresh : ∀ a, ∃ i, Fits (β a) (s.cell a i) ∧ ∀ j < c.clusters, ∀ k, s.cluster j a k ∉ s.cell a i) :
    Situation r room c.newCluster (s.withCluster c.clusters hβ) (fun a => X a ⋏ s.survives a (β a)) Y := by
  have hZ := PTime.app _ _ s.ptime_survives hβ
  have h' := h.assume hZ
  choose cell fits free using fresh
  have new : (s.withCluster c.clusters hβ).cluster c.clusters = β := funext fun _ => ite_eq_left rfl
  have old (i) (hi : i < c.clusters) : (s.withCluster c.clusters hβ).cluster i = s.cluster i := funext fun _ => ite_eq_right hi.ne
  have zero := old 0 (Nat.lt_of_succ_lt valid.two.1)
  have one := old 1 valid.two.1
  have same {A} (known : c.Knows A) := s.means_congr (s' := s.withCluster c.clusters hβ) known rfl old fun _ _ => rfl
  have apart (a i) (hi : i < c.clusters) : Apart (s.cluster i a) (β a) :=
    ⟨(h.apart a i hi (1 - i) (by have := valid.two; omega) (by omega)).left, (fits a).1,
      fun k l eq => free a i hi k (eq ▸ (fits a).2 l)⟩
  refine ⟨fun a i hi j hj ne => ?_, fun a i hi k => ?_, h.cells, h.cell_subset, h.enough, ?_, ?_,
    fun A hA => same (valid.denied A hA) ▸ h.denied A hA, h.explicit⟩
  · obtain hi | rfl := Nat.lt_succ_iff_lt_or_eq.1 hi <;> obtain hj | rfl := Nat.lt_succ_iff_lt_or_eq.1 hj
    · rw [old i hi, old j hj]; exact h.apart a i hi j hj ne
    · rw [old i hi, new]; exact apart a i hi
    · rw [old j hj, new]; exact (apart a j hj).symm
    · exact (ne rfl).elim
  · obtain hi | rfl := Nat.lt_succ_iff_lt_or_eq.1 hi
    · rw [old i hi]; exact h.cluster_mem a i hi k
    · rw [new]; exact h.cell_subset a _ ((fits a).2 k)
  · simp only [Scene.survives, zero, one]
    exact h'.supply
  · rintro A (rfl | rfl | hA)
    · exact (h.assumed hZ).weaken (fun a => by rw [Scene.means_rotates, zero, one, new]; exact .left) (Scene.ptime_means ..)
    · exact (h.assumed hZ).weaken (fun a => by rw [Scene.means_rotates, zero, one, new]; exact .right) (Scene.ptime_means ..)
    · exact same (valid.asserted A hA) ▸ h'.asserted A hA

/-- There is a square of cells that meet no named cluster. -/
theorem exists_free_cells (le : c.clusters ≤ room) :
    ∃ V : ∀ a, Spot r (n a) → Fin (y a), PTime e V ∧
      ∀ a, Function.Injective (V a) ∧ ∀ x, ∀ j < c.clusters, ∀ k, s.cluster j a k ∉ s.cell a (V a x) := by
  classical
  obtain ⟨named, hnamed, eq⟩ : ∃ named : ∀ a, Fin c.clusters → Cluster (n a) (ζ a), PTime e named ∧ ∀ a j, named a j = s.cluster j a :=
    ⟨_, .pi_const fun j => s.ptime_cluster j, fun _ _ => rfl⟩
  have hn := s.ptime_n
  have hy := s.ptime_cell.listed
  have hζ := (s.ptime_cluster 0).listed
  obtain ⟨φ, hφ, -⟩ := Listed.exists_equivFin (e := e) (ι := fun a => Spot r (n a)) (by ptime)
  obtain ⟨ψ, -, hψ⟩ := Listed.exists_equivFin (e := e)
    (ι := fun a => {i // ¬∃ x : Fin c.clusters × Fin (ζ a), named a x.1 x.2 ∈ s.cell a i}) (by ptime)
  have enough (a) : Fintype.card (Spot r (n a)) ≤
      Fintype.card {i // ¬∃ x : Fin c.clusters × Fin (ζ a), named a x.1 x.2 ∈ s.cell a i} := by
    have met := Fintype.card_le_of_injective
      (fun i : {i // ∃ x : Fin c.clusters × Fin (ζ a), named a x.1 x.2 ∈ s.cell a i} => i.2.choose)
      fun i j (eq : i.2.choose = j.2.choose) => Subtype.ext (h.cells a _ _ _ i.2.choose_spec (by rw [eq]; exact j.2.choose_spec))
    have enough := h.enough a
    have := Nat.mul_le_mul_right (ζ a) le
    rw [Fintype.card_subtype_compl]
    simp only [Fintype.card_prod, Fintype.card_fin, sq] at met enough ⊢
    omega
  exact ⟨fun a x => ((ψ a).symm ((φ a x).castLE (enough a))).1,
    .lam hφ.listed (PTime.app (fun p : Σ a, Spot r (n a) => (ψ p.1).symm) (fun p => (φ p.1 p.2).castLE (enough p.1)) hψ.weaken hφ.unlam),
    fun a => ⟨Subtype.val_injective.comp ((ψ a).symm.injective.comp ((Fin.castLE_injective (enough a)).comp (φ a).injective)),
      fun x j hj k mem => ((ψ a).symm ((φ a x).castLE (enough a))).2 ⟨(⟨j, hj⟩, k), by rw [eq]; exact mem⟩⟩⟩

end Situation

namespace Condition.Refutable

/-- Every atom is true or false. -/
theorem of_cases (yes : (c.assert A).Refutable r) (no : (c.deny A).Refutable r) : c.Refutable r := by
  filter_upwards [yes, no] with room yes no α e n ζ y s X Y h
  exact (no (h.deny A)).or_cases (h.assumed h.explicit) (yes (h.assert A))

theorem of_identity {τ} (same : ∀ p q, (p, q) ∈ τ → p = q) (denied : ([], τ) ∈ c.denied) : c.Refutable r :=
  .of_forall fun _ _ _ _ _ _ s _ _ h => .trans (.step h.supply.source (s.ptime_means ([], τ)) fun a => .identity fun p q mem =>
    (Finset.mem_union.1 mem).elim (fun mem => (mem_agrees.1 mem).2) fun mem => by
      obtain ⟨t, ht, ⟨⟩⟩ := Finset.mem_image.1 mem
      rw [same t.1 t.2 ht]) (h.denied _ denied)

theorem of_quotient {A' B : Atom} (valid : c.Valid) (hA : A ∈ c.asserted) (hA' : A' ∈ c.asserted) (hB : B ∈ c.denied)
    (eq : permOfWord B.1 = permOfWord A'.1 * (permOfWord A.1)⁻¹) (sub : ∀ p q, (p, q) ∈ B.2 → ∃ o, (o, p) ∈ A.2 ∧ (o, q) ∈ A'.2) :
    c.Refutable r := .of_forall fun _ _ _ _ _ _ s _ _ h => by
  have move (a) : moveOfWord (s.cluster · a) A'.1 * (moveOfWord (s.cluster · a) A.1)⁻¹ = moveOfWord (s.cluster · a) B.1 := by
    rw [← moveOfWord_congr (h.apart a) (List.forall_mem_append.2 ⟨(valid.denied B hB).1, (valid.asserted A hA).1⟩)
      (valid.asserted A' hA').1 (by simpa [permOfWord] using eq_mul_inv_iff_mul_eq.1 eq)]
    simp [moveOfWord]
  refine ((h.asserted A hA).quotient (τ := fun a => B.2.image fun t => (s.point t.1 a, s.point t.2 a)) (h.asserted A' hA')
    (fun a => mem_inside.2 fun x out => moveOfWord_fixes (valid.asserted A hA).1 fun i hi k eq => out (eq ▸ h.cluster_mem a i hi k))
    (fun a p q mem => ?_) (by simp only [move]; exact s.ptime_means B)).trans (by simp only [move]; exact h.denied B hB)
  obtain ⟨t, ht, ⟨⟩⟩ := Finset.mem_image.1 mem
  obtain ⟨o, ho, ho'⟩ := sub t.1 t.2 ht
  exact ⟨s.point o a, Finset.mem_image.2 ⟨_, ho, rfl⟩, Finset.mem_image.2 ⟨_, ho', rfl⟩⟩

theorem of_newPoint (next : c.newPoint.Refutable r) : c.Refutable r :=
  next.mono fun _ next _ _ _ _ _ s _ _ h => next ({ h with } : Situation r _ c.newPoint s _ _)

theorem of_extend {v : ℕ} (valid : c.Valid) (hA : A ∈ c.asserted) (hv : v < c.points)
    (next : (c.newPoint.assert (A.1, insert (v, c.points) A.2)).Refutable r) : c.Refutable r := by
  filter_upwards [next] with room next α e n ζ y s X Y h
  refine ((h.asserted A hA).extend s.ptime_n (s.ptime_point v)).cases (.fin s.ptime_n) h.explicit
    ((next (((h.extend fun a => Fin (n a)).newPoint valid .var).assert _)).congr (fun p => ?_) fun _ => rfl)
  simp only [Scene.means, Scene.withPoint, Scene.extend, Finset.image_insert, ite_eq_right hv.ne, ite_true]
  congr 3
  exact Finset.image_congr fun t ht => by
    simp only [ite_eq_right ((valid.asserted A hA).2 t ht).1.ne, ite_eq_right ((valid.asserted A hA).2 t ht).2.ne]

theorem of_newCluster (pos : 0 < r) (valid : c.Valid) (next : c.newCluster.Refutable r) : c.Refutable r := by
  filter_upwards [next, eventually_ge_atTop c.clusters] with room next le α e n ζ y s X Y h
  obtain ⟨V, hV, free⟩ := h.exists_free_cells le
  obtain ⟨i, hi, free⟩ : ∃ i : ∀ a, Fin (y a), PTime e i ∧ ∀ a, ∀ j < c.clusters, ∀ k, s.cluster j a k ∉ s.cell a (i a) :=
    ⟨fun a => V a ((⟨0, pos⟩, ⟨0, Nat.succ_pos _⟩), ⟨0, pos⟩, ⟨0, Nat.succ_pos _⟩), by ptime, fun a => (free a).2 _⟩
  have := s.listed
  have := s.ptime_survives
  exact (h.supply.weaken fun a => .at' (i a)).cases (by ptime) h.explicit
    (next ((h.extend fun a => {β // Fits β (s.cell a (i a))}).newCluster valid PTime.var.subtypeVal fun p => ⟨_, p.2.2, free p.1⟩))

end Condition.Refutable

end SymmetricActions
