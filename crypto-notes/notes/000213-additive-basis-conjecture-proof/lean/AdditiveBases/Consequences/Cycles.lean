import AdditiveBases.Consequences.Matchings
import AdditiveBases.Consequences.Subspaces
/-!
# 7.4. Zero-sum cycles

The paper cites Christoph, Knierim, Martinsson and Steiner for the step from additive bases to zero-sum cycles. It is proved
here. A *detour* replaces the arc `x → z` by `x → y → z`, and so changes the sum of a cycle. After a few vertices are deleted, the
changes made by the remaining detours span some subspace `W`, and there are disjoint detours that span `W` as many as `2(p - 1)`
times. A cycle through their arcs has its sum in `W`, and by Theorem 5.1 some of the detours cancel that sum.
-/
namespace AdditiveBases
open Finset Module

section Paths
variable {V Γ : Type*} [DecidableEq V] [AddCommGroup Γ] {w : V → V → Γ} {S S' : Finset V} {x z : V} {g : Γ}

variable (V) in
/-- Three distinct vertices, for the detour `x → y → z`. -/
structure Detour where
  (x y z : V)
  distinct : x ≠ y ∧ y ≠ z ∧ x ≠ z

instance [Finite V] : Finite (Detour V) :=
  .of_injective (fun d => (d.x, d.y, d.z)) (by rintro ⟨⟩ ⟨⟩ h; simpa using h)

def Detour.verts (d : Detour V) : Finset V := {d.x, d.y, d.z}

/-- The change that a detour makes in the sum. -/
def Detour.gain (w : V → V → Γ) (d : Detour V) : Γ := w d.x d.y + w d.y d.z - w d.x d.z

variable (w) in
/-- `HasPath w S x z g` says that some path from `x` to `z` within `S`, with at least one arc, has the sum `g`. -/
inductive HasPath : Finset V → V → V → Γ → Prop
  | arc {S : Finset V} {x z : V} : x ∈ S → z ∈ S → x ≠ z → HasPath S x z (w x z)
  | cons {S : Finset V} {u x z : V} {g : Γ} : u ∈ S → HasPath (S.erase u) x z g → HasPath S u z (w u x + g)

theorem HasPath.mono (path : HasPath w S x z g) (le : S ⊆ S') : HasPath w S' x z g := by
  induction path generalizing S' with
  | arc hx hz ne => exact .arc (le hx) (le hz) ne
  | cons hu _ ih => exact .cons (le hu) (ih (erase_subset_erase _ le))

/-- The arc from `z` back to `x` closes a path to a cycle. -/
theorem HasPath.hasZeroSumCycle (path : HasPath w S x z g) (zero : g + w z x = 0) : HasZeroSumCycle w := by
  obtain ⟨k, c, distinct, -, rfl, rfl, rfl⟩ : ∃ (k : ℕ) (c : Fin (k + 2) → V), Function.Injective c ∧ (∀ i, c i ∈ S) ∧
      c 0 = x ∧ c (.last _) = z ∧ ∑ i : Fin (k + 1), w (c i.castSucc) (c i.succ) = g := by
    clear zero
    induction path with
    | @arc S x z hx hz ne =>
      exact ⟨0, ![x, z], by simp [Function.Injective, Fin.forall_fin_two, ne, ne.symm],
        by simp [Fin.forall_fin_two, hx, hz], rfl, rfl, by simp⟩
    | @cons S u x z g hu _ ih =>
      obtain ⟨k, c, distinct, within, rfl, rfl, rfl⟩ := ih
      exact ⟨k + 1, Fin.cons u c, Fin.cons_injective_iff.2 ⟨fun ⟨i, h⟩ => ne_of_mem_erase (within i) h, distinct⟩,
        Fin.cases hu fun i => mem_of_mem_erase (within i), rfl, rfl, Fin.sum_univ_succ _⟩
  exact ⟨k, c, distinct, by rw [Fin.sum_univ_castSucc]; simpa using zero⟩

/-- If all the detours within `S` have their gains in `W`, then every cycle within `S` has its sum in `W`. -/
theorem HasPath.cycle_mem (path : HasPath w S x z g) (three : 3 ≤ #S) {W : AddSubgroup Γ}
    (gains : ∀ d : Detour V, d.verts ⊆ S → d.gain w ∈ W) : g + w z x ∈ W := by
  obtain ⟨hx, hz, ne, shortcut⟩ : x ∈ S ∧ z ∈ S ∧ x ≠ z ∧ g - w x z ∈ W := by
    clear three
    induction path with
    | arc hx hz ne => exact ⟨hx, hz, ne, by simp⟩
    | @cons S u x z g hu _ ih =>
      obtain ⟨hx, hz, ne, shortcut⟩ := ih fun d h => gains d (h.trans (erase_subset u S))
      rw [mem_erase] at hx hz
      refine ⟨hu, hz.2, hz.1.symm, ?_⟩
      convert add_mem shortcut (gains ⟨u, x, z, hx.1.symm, ne, hz.1.symm⟩ (by simp [Detour.verts, insert_subset_iff, *])) using 1
      simp only [Detour.gain]; abel
  -- The cycle `x → z → x` is the sum of two detours to a third vertex.
  obtain ⟨y, hy, third⟩ := exists_mem_notMem_of_card_lt_card ((card_le_two (a := x) (b := z)).trans_lt three)
  obtain ⟨hxy, hzy⟩ : x ≠ y ∧ z ≠ y := by simpa [eq_comm] using third
  have there := gains ⟨x, z, y, ne, hzy, hxy⟩ (by simp [Detour.verts, insert_subset_iff, hx, hy, hz])
  have back := gains ⟨z, x, y, ne.symm, hxy, hzy⟩ (by simp [Detour.verts, insert_subset_iff, hx, hy, hz])
  convert add_mem shortcut (add_mem there back) using 1
  simp only [Detour.gain]; abel

/-- One path runs through the arcs of any disjoint detours, and any of the detours can be taken. -/
theorem exists_path {ε : Type*} {d : ε → Detour V} {N : Finset ε} (matching : IsMatching (fun e => (d e).verts) S N)
    (two : 1 < #S) : ∃ x z g, ∀ U ⊆ N, HasPath w S x z (g + ∑ e ∈ U, (d e).gain w) := by
  classical
  induction N using Finset.induction_on generalizing S with
  | empty =>
    obtain ⟨x, hx, z, hz, ne⟩ := one_lt_card.1 two
    exact ⟨x, z, w x z, by simpa using .arc hx hz ne⟩
  | insert e N he ih =>
    obtain ⟨hx, hy, hz⟩ : (d e).x ∈ S ∧ (d e).y ∈ S ∧ (d e).z ∈ S := by
      simpa [Detour.verts, insert_subset_iff] using matching.within e (mem_insert_self e N)
    obtain ⟨xy, yz, xz⟩ := (d e).distinct
    suffices ∃ x z g, ∀ U ⊆ N, HasPath w S x z (g + ∑ e ∈ U, (d e).gain w) ∧
        HasPath w S x z (g + ((d e).gain w + ∑ e ∈ U, (d e).gain w)) by
      obtain ⟨x, z, g, both⟩ := this
      refine ⟨x, z, g, fun U hU => ?_⟩
      obtain ⟨direct, around⟩ := both _ (subset_insert_iff.1 hU)
      by_cases taken : e ∈ U
      · rwa [add_sum_erase U (fun e => (d e).gain w) taken] at around
      · rwa [erase_eq_of_notMem taken] at direct
    rcases N.eq_empty_or_nonempty with rfl | ⟨f, hf⟩
    · refine ⟨(d e).x, (d e).z, w (d e).x (d e).z, ?_⟩
      simpa [Detour.gain] using ⟨.arc hx hz xz, .cons hx (.arc (mem_erase.2 ⟨xy.symm, hy⟩) (mem_erase.2 ⟨xz.symm, hz⟩) yz)⟩
    -- Put the new detour in front of a path through the others.
    have others : IsMatching (fun e => (d e).verts) (S \ (d e).verts) N :=
      ⟨fun f hf => subset_sdiff.2 ⟨matching.within f (mem_insert_of_mem hf),
        matching.disjoint (mem_insert_of_mem hf) (mem_insert_self e N) (ne_of_mem_of_not_mem hf he)⟩,
        (matching.mono subset_rfl (subset_insert e N)).disjoint⟩
    obtain ⟨x, z, g, paths⟩ := ih others <| one_lt_card.2
      ⟨_, others.within f hf (by simp [Detour.verts]), _, others.within f hf (by simp [Detour.verts]), (d f).distinct.1⟩
    refine ⟨(d e).x, z, w (d e).x (d e).z + (w (d e).z x + g), fun U hU => ?_⟩
    have tail : HasPath w ((S.erase (d e).x).erase (d e).y) (d e).z z _ :=
      .cons (by simp [hz, xz.symm, yz.symm]) ((paths U hU).mono fun u => by simp [Detour.verts]; tauto)
    constructor
    · simpa only [add_assoc] using HasPath.cons hx (tail.mono (erase_subset _ _))
    · convert HasPath.cons hx (.cons (mem_erase.2 ⟨xy.symm, hy⟩) tail) using 1
      rw [Detour.gain]; abel

end Paths

/-- **N(p, n) ≤ 10pn.** -/
theorem zero_sum_cycles : ZeroSumCycles := by
  classical
  intro p n m hp pos large w
  have : Fact p.Prime := ⟨hp⟩
  -- Offer each detour in `2(p - 1)` colors, with one copy of the space for each color.
  obtain ⟨A, N, size, matching, spans⟩ := exists_spanning_matching (F := ZMod p)
    (verts := fun e : Detour (Fin m) × Fin (2 * (p - 1)) => e.1.verts) (fun _ => card_le_three)
    fun e => (Pi.single e.2 (e.1.gain w) : Fin (2 * (p - 1)) → Fin n → ZMod p)
  have three : 3 ≤ #A := by
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hp.ne_zero
    replace size : m ≤ #A + 5 * (2 * r * n) := by simpa [finrank_pi_fintype] using size
    linarith
  -- Every color spans the space `W` of the gains within `A`.
  let W := Submodule.span (ZMod p) (Detour.gain w '' {d | d.verts ⊆ A})
  have gains (d : Detour (Fin m)) (h : d.verts ⊆ A) : d.gain w ∈ W := Submodule.subset_span ⟨d, h, rfl⟩
  have colors (i) : W ≤ labels (ZMod p) (fun e => e.1.gain w) {e ∈ N | e.2 = i} := by
    refine Submodule.span_le.2 (Set.image_subset_iff.2 fun d hd => ?_)
    have project : labels (ZMod p) (fun e => (Pi.single e.2 (e.1.gain w) : Fin (2 * (p - 1)) → Fin n → ZMod p)) N ≤
        (labels (ZMod p) (fun e => e.1.gain w) {e ∈ N | e.2 = i}).comap (LinearMap.proj i) :=
      Submodule.span_le.2 <| Set.image_subset_iff.2 fun e he => by
        by_cases same : e.2 = i
        · simpa [same] using
            mem_labels (F := ZMod p) (γ := fun e => e.1.gain w) (N := {e ∈ N | e.2 = i}) (mem_filter.2 ⟨he, same⟩)
        · simp [same]
    simpa using project (spans (d, i) hd)
  -- A cycle through the detours has its sum in `W`, and some of them cancel it.
  obtain ⟨x, z, g, paths⟩ := exists_path (w := w) matching (by omega)
  have sum : g + w z x ∈ W := by simpa using (paths ∅ (empty_subset N)).cycle_mem three (W := W.toAddSubgroup) gains
  obtain ⟨U, hU, cancels⟩ := mem_subsetSums_of_spanning (fun e he => gains _ (matching.within e he)) colors
    (fun _ => filter_subset _ N) (fun i j ne => disjoint_filter.2 fun e _ h => h ▸ ne) (W.neg_mem sum)
  exact (paths U hU).hasZeroSumCycle (by rw [cancels]; abel)

end AdditiveBases
