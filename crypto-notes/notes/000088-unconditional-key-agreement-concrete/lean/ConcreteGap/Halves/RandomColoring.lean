import ConcreteGap.Halves.BoxGraph
import ConcreteGap.Halves.Votes

/-!
# Coloring the boxes at random

We give each end of a link one of the three half-edges of its box, take the random cut of the resulting cubic graph, and
let each box vote. The misfits on the late links are the part of the cut that has not been used yet.
-/

noncomputable section
namespace ConcreteGap
open Finset Classical

/-- If no fiber has more than three elements, they can be numbered. -/
theorem exists_slots {H V : Type} [Fintype H] (f : H → V) (small : ∀ v, #{h | f h = v} ≤ 3) :
    ∃ slot : H ↪ V × Fin 3, ∀ h, (slot h).1 = f h := by
  have number (v : V) : {h // f h = v} ↪ Fin 3 :=
    (Function.Embedding.nonempty_of_card_le (by simpa [Fintype.card_subtype] using small v)).some
  exact ⟨(Equiv.sigmaFiberEquiv f).symm.toEmbedding.trans <|
    (Function.Embedding.sigmaMap (.refl V) number).trans (Equiv.sigmaEquivProd V (Fin 3)).toEmbedding, fun _ => rfl⟩

namespace BoxGraph
variable {V E : Type} [Fintype V] (G : BoxGraph V E)

/-- A random coloring of the boxes, and for each time `τ` the number `unused τ` of misfits on the late links. -/
structure RandomColoring (c Λ : ℝ) where
  Ω : Type
  μ : Law Ω
  color : Ω → V → Bool
  unused : ℕ → Ω → ℝ
  flip : Ω → Ω
  symmetric : μ.map flip = μ
  color_flip : ∀ x v, color (flip x) v = !color x v
  unused_flip : ∀ τ x, unused τ (flip x) = unused τ x
  /-- An early link between different colors has a misfit. -/
  cut_le : ∀ x ∈ μ.support, ∀ τ,
    (#{e ∈ G.links | G.time (G.head e) < τ ∧ color x (G.tail e) ≠ color x (G.head e)} : ℝ) ≤ unused 0 x - unused τ x
  /-- The early links have at most `2c/3` misfits each, on average. -/
  mean_le : ∀ τ, μ.ex (unused 0) - μ.ex (unused τ) ≤ 2 * c / 3 * (G.after G.inDegree 0 - G.after G.inDegree τ)
  /-- Sums of colors are concentrated, -/
  balanced : ∀ b : V → ℝ, μ.SubGaussian (fun x => ∑ v, b v * colorSign (color x v)) (Λ * ∑ v, b v ^ 2)
  /-- also together with the misfits for two times. -/
  concentrated : ∀ σ τ (w : ℝ) (b : V → ℝ), 0 ≤ w →
    μ.SubGaussian (fun x => w * unused σ x + unused τ x + ∑ v, b v * colorSign (color x v))
      (Λ * ((∑ v, ((w * G.maxMisfits σ v + G.maxMisfits τ v) ^ 2 +
        (w * G.maxMisfits σ v + G.maxMisfits τ v + 2 * |b v|) ^ 2)) / 4))

/-- A half-edge for the head (`true`) and the tail (`false`) of each link. -/
structure Ports where
  slot : G.links × Bool ↪ V × Fin 3
  slot_fst : ∀ h, (slot h).1 = if h.2 then G.head h.1 else G.tail h.1

omit [Fintype V] in
/-- Counting the ends at `v` of the links into `s`. -/
theorem card_ends (s : Set V) (v : V) :
    #{h : G.links × Bool | (if h.2 then G.head h.1 else G.tail h.1) = v ∧ G.head h.1 ∈ s} = G.inTo s v + G.outTo s v := by
  have into : G.inTo s v = #{e ∈ G.links | G.head e = v ∧ G.head e ∈ s} := by
    unfold inTo
    split_ifs
    · exact congrArg card (filter_congr (by grind))
    · exact (card_eq_zero.2 (filter_eq_empty_iff.2 (by grind))).symm
  rw [into, outTo, card_filter, card_filter, card_filter, Fintype.sum_prod_type, ← sum_add_distrib, ← sum_coe_sort G.links]
  exact sum_congr rfl fun e _ => by simp only [Fintype.sum_bool]; grind

namespace Ports
variable {G} (p : G.Ports)

/-- The cubic graph. A half-edge without a link leads nowhere. -/
def cubicGraph : CubicGraph V where
  mate := Function.extend p.slot (fun h => p.slot (h.1, !h.2)) id
  mate_mate a := by
    by_cases used : ∃ h, p.slot h = a
    · obtain ⟨h, rfl⟩ := used
      simp [p.slot.injective.extend_apply]
    · simp only [Function.extend_apply' _ _ _ used, id]

/-- The half-edges at `v` of the links into `s`. -/
def into (s : Set V) (v : V) : Finset (Fin 3) := {i | ∃ h, p.slot h = (v, i) ∧ G.head h.1 ∈ s}

omit [Fintype V] in
theorem mem_into {s : Set V} {v : V} {i : Fin 3} : i ∈ p.into s v ↔ ∃ h, p.slot h = (v, i) ∧ G.head h.1 ∈ s :=
  mem_filter.trans (and_iff_right (mem_univ _))

omit [Fintype V] in
theorem sum_into (s : Set V) (v : V) (f : V × Fin 3 → ℕ) :
    ∑ i ∈ p.into s v, f (v, i) = ∑ h with (p.slot h).1 = v ∧ G.head h.1 ∈ s, f (p.slot h) := by
  refine (sum_bij (fun h _ => (p.slot h).2) (fun h hh => ?_) (fun a ha b hb same => p.slot.injective (by grind))
    (fun i hi => ?_) fun h hh => congrArg f (by grind)).symm
  · exact mem_filter.2 ⟨mem_univ _, h, by grind⟩
  · obtain ⟨h, slot, head⟩ := (mem_filter.1 hi).2
    exact ⟨h, by simp [slot, head], by rw [slot]⟩

omit [Fintype V] in
theorem card_into (s : Set V) (v : V) : #(p.into s v) = G.inTo s v + G.outTo s v := by
  rw [card_eq_sum_ones, p.sum_into s v fun _ => 1, ← card_eq_sum_ones, ← G.card_ends]
  simp only [p.slot_fst]

/-- A sum over half-edges, taken box by box or link by link. -/
theorem sum_sum_into (s : Set V) (f : V × Fin 3 → ℕ) : ∑ v, ∑ i ∈ p.into s v, f (v, i) =
    ∑ e : G.links, if G.head e ∈ s then f (p.slot (e, true)) + f (p.slot (e, false)) else 0 := by
  simp only [sum_into, sum_filter]
  rw [sum_comm, Fintype.sum_prod_type]
  exact sum_congr rfl fun e _ => by by_cases h : G.head e ∈ s <;> simp [h]

omit [Fintype V] in
/-- One vote suits all times. Two incoming links come into use together; otherwise we name the earliest half-edge. -/
theorem exists_vote (valid : G.Valid) (v : V) :
    ∃ first, (first = none ↔ G.inDegree v = 2) ∧ ∀ τ, Leads first (p.into (G.late τ)ᶜ v) := by
  by_cases two : G.inDegree v = 2
  · refine ⟨none, by simp [two], fun τ => ⟨fun _ => ?_, nofun⟩⟩
    rw [card_into, inTo]
    split_ifs with early
    · omega
    · have : G.outTo (G.late τ)ᶜ v = 0 := by
        have late : τ ≤ G.time v := not_not.1 (show ¬¬τ ≤ G.time v from early)
        simp only [outTo, card_eq_zero, filter_eq_empty_iff]
        exact fun e he h => h.2 (late.trans (h.1 ▸ valid.forward e he))
      omega
  by_cases used : ∃ τ, (p.into (G.late τ)ᶜ v).Nonempty
  · obtain ⟨i, hi⟩ := Nat.find_spec used
    obtain ⟨h, slot, early⟩ := p.mem_into.1 hi
    refine ⟨some i, by simp [two], fun τ => ⟨nofun, ?_⟩⟩
    rintro _ ⟨⟩ nonempty
    exact p.mem_into.2 ⟨h, slot, fun late => early (Nat.le_trans (Nat.find_min' used nonempty) late)⟩
  · exact ⟨some 0, by simp [two], fun τ => ⟨nofun, fun _ _ h => (used ⟨τ, h⟩).elim⟩⟩

end Ports

variable {G} in
/-- **The random coloring of the boxes.** -/
theorem Valid.nonempty_randomColoring (valid : G.Valid) {c Λ : ℝ} (cuts : RandomCuts c Λ) :
    Nonempty (G.RandomColoring c Λ) := by
  obtain ⟨slot, slot_fst⟩ := exists_slots (fun h : G.links × Bool => if h.2 then G.head h.1 else G.tail h.1) fun v => by
    have ends := G.card_ends Set.univ v
    simp only [Set.mem_univ, and_true, inTo, ite_true] at ends
    have := G.outTo_le Set.univ v
    have := valid.isBox v
    grind [IsBox]
  have p : G.Ports := ⟨slot, slot_fst⟩
  obtain ⟨μ, cut⟩ := cuts V p.cubicGraph
  choose first majority leads using p.exists_vote valid
  let count (s : Set V) (x : V → FourColors) : ℕ := ∑ v, misfits (first v) (p.into s v) (x v)
  let misfit (x : V → FourColors) (a : V × Fin 3) : ℕ := if (x a.1).2 a.2 ≠ vote (first a.1) (x a.1) then 1 else 0
  have by_link (s x) : count s x =
      ∑ e : G.links, if G.head e ∈ s then misfit x (p.slot (e, true)) + misfit x (p.slot (e, false)) else 0 := by
    rw [← p.sum_sum_into]
    exact sum_congr rfl fun v _ => card_filter _ _
  have used (τ x) : (count (G.late 0) x : ℝ) - count (G.late τ) x = count (G.late τ)ᶜ x := by
    rw [sub_eq_iff_eq_add, ← Nat.cast_add, by_link, by_link, by_link, ← sum_add_distrib]
    exact congrArg _ (sum_congr rfl fun e _ => by by_cases h : τ ≤ G.time (G.head e) <;> simp [late, h])
  refine ⟨⟨_, μ, fun x v => vote (first v) (x v), fun τ x => count (G.late τ) x, _, cut.symmetric,
    fun x v => vote_not _ _, fun τ x => by simp only [count, misfits_not], fun x hx τ => ?_, fun τ => ?_, fun b => ?_,
    fun σ τ w b hw => ?_⟩⟩
  · rw [used, Nat.cast_le, by_link, card_filter, ← sum_coe_sort G.links]
    refine sum_le_sum fun e _ => ?_
    have edge := cut.consistent x hx (p.slot (e, true))
    rw [show p.cubicGraph.mate (p.slot (e, true)) = p.slot (e, false) from
      p.slot.injective.extend_apply (fun h => p.slot (h.1, !h.2)) id (e, true)] at edge
    simp only [misfit, edge]
    simp only [p.slot_fst, late, Set.mem_compl_iff, Set.mem_ofPred_eq]
    grind
  · have halfEdges : ∑ v, (#(p.into (G.late τ)ᶜ v) : ℝ) = 2 * (G.after G.inDegree 0 - G.after G.inDegree τ) := by
      have links (σ) : G.after G.inDegree σ = ∑ e : G.links, if σ ≤ G.time (G.head e) then 1 else 0 := by
        rw [sum_coe_sort G.links fun e => if σ ≤ G.time (G.head e) then (1 : ℝ) else 0,
          ← sum_fiberwise' G.links G.head fun v => if σ ≤ G.time v then (1 : ℝ) else 0]
        exact sum_congr rfl fun v _ => by simp [inDegree]
      simp only [card_eq_sum_ones]
      rw [← Nat.cast_sum, p.sum_sum_into _ fun _ => 1, links, links, ← sum_sub_distrib, mul_sum, Nat.cast_sum]
      exact sum_congr rfl fun e _ => by by_cases h : τ ≤ G.time (G.head e) <;> simp [late, h]
    rw [← μ.ex_sub, μ.ex_congr (used τ)]
    simp only [count, Nat.cast_sum, μ.ex_sum]
    refine (sum_le_sum fun v _ => cut.ex_misfits_le (leads v τ) v).trans_eq ?_
    rw [← mul_sum, halfEdges]
    ring
  · have none (v x) : misfits (first v) ∅ x ≤ 0 := le_rfl
    convert cut.subGaussian fun v => isMonotoneDifference_misfits (none v) (none v) le_rfl (b v) using 2
    · simp [misfits]
    · rw [sum_div]
      exact sum_congr rfl fun v _ => by rw [← sq_abs (b v)]; push_cast; ring
  · have bound (τ v x) : misfits (first v) (p.into (G.late τ) v) x ≤ G.maxMisfits τ v := by
      simpa only [p.card_into, majority, maxMisfits] using misfits_le (first v) (p.into (G.late τ) v) x
    simpa only [count, Nat.cast_sum, sum_add_distrib, mul_sum] using
      cut.subGaussian fun v => isMonotoneDifference_misfits (bound σ v) (bound τ v) hw (b v)

end BoxGraph
end ConcreteGap
