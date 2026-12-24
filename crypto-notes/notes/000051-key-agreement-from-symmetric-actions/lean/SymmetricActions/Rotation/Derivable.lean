import SymmetricActions.Rotation.Completeness
import SymmetricActions.Outline

/-! # From single points to all points (Theorem 10.2)

At each stage the clusters survive the points `B` that have been fixed so far together with any one more. By the lemma on two
points, this is still so after a further point has been fixed. -/

noncomputable section
namespace SymmetricActions
open Equiv Complexity Formula Filter

namespace Layout
variable {n : ℕ} (L : Layout n)

/-- The cluster `β` survives `B` together with any one more point. -/
def survives (B : Finset (Fin n)) (β : Cluster n L.ζ) : Formula n := ⋀ v : L.rest, Formula.claim (L.claim β (insert v.1 B))

/-- So do the third anchor, and some cluster in each cell. -/
def stage (B : Finset (Fin n)) : Formula n :=
  L.survives B (L.anchor 2) ⋏ ⋀ i : Fin L.cells.length, ⋁ β : {β // Fits β L.cells[i.1]}, L.survives B β.1

/-- A cluster of the layout other than the first two anchors. -/
def IsThird (β : Cluster n L.ζ) : Prop := Apart (L.anchor 0) β ∧ Apart (L.anchor 1) β ∧ ∀ k, β k ∈ L.points

theorem anchor_mem (i : Fin 3) (k : Fin L.ζ) : L.anchor i k ∈ L.points := mem_points.2 (.inl ⟨i, k, rfl⟩)

variable {L} {β : Cluster n L.ζ}

theorem Valid.isThird_anchor (h : L.Valid) : L.IsThird (L.anchor 2) :=
  ⟨h.apart_anchors (by decide), h.apart_anchors (by decide), L.anchor_mem 2⟩

theorem Valid.isThird {V : Finset (Fin n)} (h : L.Valid) (hV : V ∈ L.cells) (fits : Fits β V) : L.IsThird β :=
  have apart (i) : Apart (L.anchor i) β :=
    ⟨fun _ _ eq => (h.anchors _ _ _ _ eq).2, fits.1, fun k l eq => h.apart V hV i k (eq ▸ fits.2 l)⟩
  ⟨apart 0, apart 1, fun k => mem_points.2 (.inr ⟨V, hV, fits.2 k⟩)⟩

theorem IsThird.arrow_eq (h : L.IsThird β) (B : Finset (Fin n)) {E : Finset (Fin n)} (out : ∀ p ∈ E, p ∉ L.points) :
    arrow (L.points ∪ B) (rotation (L.anchor 0) (L.anchor 1) β) (still E) = Formula.claim (L.claim β (E ∪ B)) := by
  rw [arrow, Layout.claim, Finset.union_comm E, ← Finset.union_assoc, agrees, agrees, Finset.image_union _ E, still_eq_agrees]
  congr 2
  refine Finset.image_congr fun p hp => congrArg _ (rotation_apply_of_ne ?_ ?_ ?_).symm <;> rintro k rfl
  exacts [out _ hp (L.anchor_mem 0 k), out _ hp (L.anchor_mem 1 k), out _ hp (h.2.2 k)]

theorem LooksSymmetric.satisfies {Λ : Claim n → Prop} (h : L.LooksSymmetric Λ) : (L.stage ∅).SatisfiedBy Λ := by
  have survives {β} (h : ∀ p ∈ L.rest, Λ (L.claim β {p})) : (L.survives ∅ β).SatisfiedBy Λ :=
    carries_all.2 fun v => carries_claim.2 (by simp [h v.1 v.2])
  refine carries_and.2 ⟨survives h.1, carries_all.2 fun i => ?_⟩
  obtain ⟨β, injective, mem, looks⟩ := h.2 _ (List.getElem_mem i.2)
  exact .any ⟨β, injective, mem⟩ (survives looks)

end Layout

section
variable {α : Type} {e : α → Tree} {n : α → ℕ} {L : ∀ a, Layout (n a)} {B : ∀ a, Finset (Fin (n a))}

@[ptime] theorem ptime_survives {β : ∀ a, Cluster (n a) (L a).ζ} (hn : PTime e n) (hL : PTime e L) (hB : PTime e B)
    (hβ : PTime e β) : PTime e fun a => (L a).survives (B a) (β a) := by
  unfold Layout.survives
  ptime

@[ptime] theorem ptime_stage (hn : PTime e n) (hL : PTime e L) (hB : PTime e B) (hC : Listed e fun a => Cluster (n a) (L a).ζ) :
    PTime e fun a => (L a).stage (B a) := by
  unfold Layout.stage
  ptime

/-- Valid layouts that can be computed, with enough cells for a refutation that names `room` clusters. -/
structure Roomy (r room : ℕ) (e : α → Tree) (L : ∀ a, Layout (n a)) : Prop where
  ptime_n : PTime e n
  ptime : PTime e L
  listed : Listed e fun a => Cluster (n a) (L a).ζ
  valid : ∀ a, (L a).Valid
  enough : ∀ a, (r * (r.nthRoot (n a) + 1)) ^ 2 + room * (L a).ζ < (L a).cells.length

theorem Roomy.pull {r room : ℕ} {α' : Type} {e' : α' → Tree} (h : Roomy r room e L) (φ : α' → α)
    (hφ : PTree e' fun a => e (φ a)) : Roomy r room e' fun a => L (φ a) :=
  ⟨h.ptime_n.pull φ hφ, h.ptime.pull φ hφ, h.listed.pull φ hφ, fun _ => h.valid _, fun _ => h.enough _⟩

end

/-- A cluster that survives any one more point survives any two more. -/
def SurvivesTwo (r room : ℕ) : Prop :=
  ∀ {α : Type} {e : α → Tree} {n : α → ℕ} {L : ∀ a, Layout (n a)} {B : ∀ a, Finset (Fin (n a))} {β : ∀ a, Cluster (n a) (L a).ζ}
    {p v : ∀ a, Fin (n a)}, Roomy r room e L → PTime e B → PTime e β → PTime e p → PTime e v → (∀ a, (L a).IsThird (β a)) →
    (∀ a, p a ∈ (L a).rest ∧ v a ∈ (L a).rest) → (∀ a, p a ∉ (L a).points ∧ v a ∉ (L a).points) →
    Derives e (fun a => (L a).stage (B a) ⋏ (L a).survives (B a) (β a)) fun a =>
      claim ((L a).claim (β a) (insert (v a) (insert (p a) (B a))))

theorem exists_survivesTwo {r : ℕ} (pos : 0 < r) : ∃ room, SurvivesTwo r room := by
  obtain ⟨room, refute⟩ := Eventually.exists (jointLoss_refutable pos)
  refine ⟨room, ?_⟩
  intro α e n L B β p v ⟨hn, hL, hC, valid, enough⟩ hB hβ hp hv third rest out
  let s : Scene e n (fun a => (L a).ζ) fun a => (L a).cells.length :=
    ⟨fun a => (L a).points ∪ B a, fun a i => (L a).cells[i.1],
      fun | 0 => fun a => (L a).anchor 0 | 1 => fun a => (L a).anchor 1 | _ + 2 => β, fun | 0 => p | _ + 1 => v,
      hn, hC, by writable, by writable, by rintro (_ | _ | _) <;> dsimp only <;> ptime, fun | 0 => hp | _ + 1 => hv⟩
  have survives {a β} (third : (L a).IsThird β) : Entails ((L a).survives (B a) β) (s.survives a β) := by
    have one {q} (hq : q ∈ (L a).rest) (out : q ∉ (L a).points) : Entails ((L a).survives (B a) β)
        (arrow ((L a).points ∪ B a) (rotation ((L a).anchor 0) ((L a).anchor 1) β) (still {q})) := by
      rw [third.arrow_eq _ (by simpa using out), ← Finset.insert_eq]
      exact .at' (Z := fun v : (L a).rest => claim ((L a).claim β (insert v.1 (B a)))) ⟨q, hq⟩
    exact (one (rest a).1 (out a).1).and (one (rest a).2 (out a).2)
  refine @refute _ _ _ _ _ s _ _ ⟨fun a => ?_, fun a => ?_, fun a i j x hi hj => ?_, fun a i x hx => ?_, enough, ?_, ?_, ?_, by writable⟩
  · have := (valid a).apart_anchors (i := 0) (j := 1) (by decide)
    intro i (hi : i < 3) j (hj : j < 3) ne
    interval_cases i <;> interval_cases j
    exacts [(ne rfl).elim, this, (third a).1, this.symm, (ne rfl).elim, (third a).2.1,
      (third a).1.symm, (third a).2.1.symm, (ne rfl).elim]
  · rintro (_ | _ | _) - k <;> apply Finset.mem_union_left
    exacts [(L a).anchor_mem 0 k, (L a).anchor_mem 1 k, (third a).2.2 k]
  · have apart := List.pairwise_iff_getElem.1 (valid a).cells
    exact le_antisymm (not_lt.1 fun lt => Finset.disjoint_left.1 (apart j i j.2 i.2 lt) hj hi)
      (not_lt.1 fun lt => Finset.disjoint_left.1 (apart i j i.2 j.2 lt) hi hj)
  · exact Finset.mem_union_left _ (Layout.mem_points.2 (.inr ⟨_, List.getElem_mem i.2, hx⟩))
  · exact .entails (fun a => (Entails.left.trans .right).trans (.all fun i => (Entails.at' i).trans (.cases fun β =>
      .any β (survives ((valid a).isThird (List.getElem_mem i.2) β.2))))) (by writable) s.ptime_supply
  · rintro A (rfl | rfl | ⟨⟨⟩⟩) <;>
      refine .entails (fun a => Entails.right.trans ((survives (third a)).trans ?_)) (by writable) (s.ptime_means _) <;>
      rw [Scene.means_rotates]
    exacts [.left, .right]
  · rintro A (rfl | ⟨⟨⟩⟩)
    refine (Derives.refl (s.ptime_means _)).congr (fun _ => rfl) fun a => ?_
    simpa [Scene.means_rotates] using ((third a).arrow_eq (B a) (E := {v a, p a}) (by simp [out a])).symm

variable {α : Type} {e : α → Tree} {n : α → ℕ} {L : ∀ a, Layout (n a)} {B : ∀ a, Finset (Fin (n a))} {p : ∀ a, Fin (n a)}
  {r room : ℕ}

theorem SurvivesTwo.fix_point {β : ∀ a, Cluster (n a) (L a).ζ} (two : SurvivesTwo r room) (h : Roomy r room e L) (hB : PTime e B)
    (hβ : PTime e β) (hp : PTime e p) (third : ∀ a, (L a).IsThird (β a)) (rest : ∀ a, p a ∈ (L a).rest) :
    Derives e (fun a => (L a).stage (B a) ⋏ (L a).survives (B a) (β a)) fun a => (L a).survives (insert (p a) (B a)) (β a) := by
  have ⟨hn, hL, hC, _, _⟩ := h
  refine .all (by writable) (by writable)
    (.by_cases (c := fun q : Σ a, (L a).rest => p q.1 ∉ (L q.1).points ∧ q.2.1 ∉ (L q.1).points) (by writable) ?_ ?_)
  · exact two ((h.pull Sigma.fst ptree_ext).pull Subtype.val ptree_sub) hB.weaken.restrict hβ.weaken.restrict
      hp.weaken.restrict (by writable)
      (fun _ => third _) (fun q => ⟨rest _, q.1.2.2⟩) fun q => q.2
  -- A point of the anchors or cells adds nothing to a claim.
  · refine .entails fun ⟨⟨a, v⟩, old⟩ => Entails.right.trans ?_
    obtain old | old := not_and_or.1 old <;> replace old := Finset.mem_union_left (B a) (not_not.1 old)
    · exact (Entails.at' v).trans (by simp only [Layout.claim, Finset.union_insert, Finset.insert_eq_of_mem old, Entails.rfl])
    · exact (Entails.at' ⟨p a, rest a⟩).trans (by
        simp only [Layout.claim, Finset.union_insert, Finset.insert_comm v.1, Finset.insert_eq_of_mem old, Entails.rfl])

theorem SurvivesTwo.next_stage (two : SurvivesTwo r room) (h : Roomy r room e L) (hB : PTime e B) (hp : PTime e p)
    (rest : ∀ a, p a ∈ (L a).rest) : Derives e (fun a => (L a).stage (B a)) fun a => (L a).stage (insert (p a) (B a)) := by
  have ⟨hn, hL, hC, valid, _⟩ := h
  refine .and ((two.fix_point h hB (by writable) hp (fun a => (valid a).isThird_anchor) rest).strengthen fun _ => Entails.rfl.and .left)
    (.all (by writable) (by writable) (.cases (.entails fun q => Entails.right.trans (.at' q.2)) (by writable) (by writable) ?_))
  have each := two.fix_point ((h.pull Sigma.fst (ptree_ext (ι := fun a => Fin (L a).cells.length))).pull Sigma.fst
    (ptree_ext (ι := fun q => {β : Cluster _ (L q.1).ζ // Fits β (L q.1).cells[q.2.1]})))
      hB.weaken.weaken PTime.var.subtypeVal hp.weaken.weaken
    (fun q => (valid _).isThird (List.getElem_mem q.1.2.2) q.2.2) fun _ => rest _
  exact each.weaken fun q => .any q.2 .rfl

/-- With `3 (r + 1)` levels, a square takes about `y ^ (2/3)` of the `y ≥ n ^ (1/r)` cells. So for large `n`, many cells are left. -/
theorem exists_enough_cells (r spare : ℕ) : ∃ n₀, ∀ n y, n₀ ≤ n → n ≤ y ^ r →
    (3 * (r + 1) * ((3 * (r + 1)).nthRoot n + 1)) ^ 2 + spare < y := by
  obtain ⟨C, hC⟩ : ∃ C, C = (3 * (r + 1) * 2) ^ 2 + spare + 1 := ⟨_, rfl⟩
  refine ⟨(C ^ 3) ^ r + 1, fun n y large cells => ?_⟩
  have big : C ^ 3 < y := lt_of_pow_lt_pow_left₀ r y.zero_le (large.trans cells)
  have root : (3 * (r + 1)).nthRoot n ^ 3 ≤ y := (Nat.pow_le_pow_iff_left r.succ_ne_zero).1 <| by
    rw [← pow_mul]
    exact (Nat.pow_nthRoot_le (.inl (by omega))).trans (cells.trans (Nat.pow_le_pow_right (by omega) r.le_succ))
  generalize (3 * (r + 1)).nthRoot n = w at root
  obtain ⟨W, hw, hW, le⟩ : ∃ W, w ≤ W ∧ C ≤ W ∧ W ^ 3 ≤ y :=
    (le_total w C).elim (⟨C, ·, le_rfl, big.le⟩) (⟨w, le_rfl, ·, root⟩)
  have one : 1 ≤ W ^ 2 := Nat.pow_pos (by omega)
  calc _ < (3 * (r + 1) * (2 * W)) ^ 2 + (spare + 1) * 1 := by
        rw [mul_one, ← add_assoc, Nat.lt_succ_iff]; gcongr; omega
    _ ≤ (3 * (r + 1) * (2 * W)) ^ 2 + (spare + 1) * W ^ 2 := by gcongr
    _ = C * W ^ 2 := by rw [hC]; ring
    _ ≤ W * W ^ 2 := by gcongr
    _ ≤ y := by rwa [← pow_succ']

/-- The points of a set can be visited in turn. -/
theorem exists_enumeration (hB : PTime e B) (some : ∀ a, (B a).Nonempty) :
    ∃ p : ∀ a, ℕ → Fin (n a), PTime (ext e fun _ => ℕ) (fun q => p q.1 q.2) ∧
      (∀ a j, p a j ∈ B a) ∧ ∀ a, ∀ v ∈ B a, ∃ j < (B a).card, p a j = v := by
  refine ⟨fun a j => (sorted (B a))[j % (B a).card]'(by simpa using Nat.mod_lt _ (some a).card_pos), by writable,
    fun _ _ => mem_sorted.1 (List.getElem_mem _), fun a v hv => ?_⟩
  obtain ⟨j, lt, rfl⟩ := List.getElem_of_mem (mem_sorted.2 hv)
  rw [length_sorted] at lt
  exact ⟨j, lt, by simp only [Nat.mod_eq_of_lt lt]⟩

/-- **Step 1.** -/
theorem rotationIsDerivable : RotationIsDerivable := by
  intro ζ r
  obtain ⟨room, two⟩ := exists_survivesTwo (r := 3 * (r + 1)) (by omega)
  obtain ⟨n₀, enough⟩ := exists_enough_cells r (room * ζ)
  refine ⟨n₀, fun α e n L hn hL good => ⟨fun a => (L a).stage ∅, fun _ _ h => h.satisfies, ?_⟩⟩
  choose valid small large cells using good
  have roomy : Roomy (3 * (r + 1)) room e L :=
    ⟨hn, hL, .fun_of_card_le (k := ζ) (by writable) (by writable) fun a => by simpa using small a, valid,
      fun a => (Nat.add_le_add_left (Nat.mul_le_mul_left room (small a)) _).trans_lt (enough _ _ (large a) (cells a))⟩
  obtain ⟨p, hp, mem, onto⟩ := exists_enumeration (ptime_layout_rest hL) fun a => (valid a).rest
  have hB : PTime (ext e fun _ => ℕ) fun q => (Finset.range q.2).image (p q.1) := .image (by writable) hp⟪fun q => ⟨q.1.1, q.2⟩⟫
  refine (Derives.iterate (A := fun a j => (L a).stage ((Finset.range j).image (p a))) (N := fun a => (L a).rest.card) (by writable)
    ((two.next_stage (roomy.pull _ ptree_ext) hB hp fun _ => mem ..).congr (fun _ => rfl)
      fun _ => by rw [Finset.range_add_one, Finset.image_insert])).weaken fun a => ?_
  have all : insert (p a 0) ((Finset.range (L a).rest.card).image (p a)) = (L a).rest := by
    ext v
    simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_range]
    exact ⟨by rintro (rfl | ⟨_, _, rfl⟩) <;> apply mem, fun hv => .inr (onto a v hv)⟩
  exact (Entails.left.trans (.at' ⟨p a 0, mem a 0⟩)).trans (by rw [all]; exact .rfl)

end SymmetricActions
