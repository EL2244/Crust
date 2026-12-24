import TwoWayAutomata.Doubling

/-!
# A better exponent (end of Section 5)

Take five sources and five targets, and add the twenty-five edges by rows. The early steps ignore fewer lanes.
-/

namespace TwoWayAutomata

open BoolMatrix LinearRelation Module Finset

variable {F V : Type} [Field F] [AddCommGroup V] [Module F V] [Finite V]

/-- **Ten edges make twenty-five.** Number the sources and the targets from `0`. The step that adds the edge from the
source `i` to the target `k` ignores the hub, the earlier sources and the earlier targets, which are `i + k + 1`
lanes. -/
theorem EdgesLose.rows {h : ℕ} (hh : 11 ≤ h) {c : ℕ → ℕ} (ih : ∀ m, 1 ≤ m → m ≤ 9 → EdgesLose F V (h - m) (c m))
    {bound : ℕ} (hb : ∀ x, ∑ i : Fin 5, ∑ k : Fin 5, c (i + k + 1) ≤ 10 * x → bound ≤ x) : EdgesLose F V h bound := by
  intro H _ C e₀ a u₀ v₀ hH he₀ huv ha
  classical
  let lane : Fin (5 + 5 + 1) ↪ H := (Fin.castLEEmb (hh.trans hH)).trans (Finite.equivFin H).symm.toEmbedding
  let source : Fin 5 ↪ H := ⟨fun i => lane ⟨i, by omega⟩, fun i j e => by simpa [Fin.ext_iff] using e⟩
  let target : Fin 5 ↪ H := ⟨fun k => lane ⟨5 + k, by omega⟩, fun i j e => by simpa [Fin.ext_iff] using e⟩
  let z : H := lane ⟨10, by omega⟩
  have st (i k) : source i ≠ target k := fun e => by have := congrArg Fin.val (lane.injective e); simp at this; omega
  have sz (i) : source i ≠ z := fun e => by have := congrArg Fin.val (lane.injective e); simp at this; omega
  have tz (k) : target k ≠ z := fun e => by have := congrArg Fin.val (lane.injective e); simp at this; omega
  let hub : Hub H 5 :=
    { sources := univ.map source, targets := univ.map target, z := z
      card_sources := by simp, card_targets := by simp
      disjoint := by simpa using fun i k => (st i k).symm
      z_notMem_sources := by simpa using sz
      z_notMem_targets := by simpa using tz }
  let row : H → ℕ := Function.extend source Fin.val 0
  let column : H → ℕ := Function.extend target Fin.val 0
  have row_source (i) : row (source i) = i := source.injective.extend_apply ..
  have column_target (k) : column (target k) = k := target.injective.extend_apply ..
  have ends {p} (hp : p ∈ hub.edges) : ∃ i k, p = (source i, target k) := by
    obtain ⟨hu, hv⟩ := mem_product.1 hp
    obtain ⟨i, -, hi⟩ := mem_map.1 hu
    obtain ⟨k, -, hk⟩ := mem_map.1 hv
    exact ⟨i, k, Prod.ext hi.symm hk.symm⟩
  obtain ⟨e, he, cheap⟩ := he₀.exists_all_edges huv ha
  obtain ⟨Z, atMost, detours⟩ := hub.exists_detours cheap
  refine hb _ (le_trans (le_of_eq ?_) ((hub.sum_le_codim he detours (fun p => 5 * row p.1 + column p.2)
    (fun p => c (row p.1 + column p.2 + 1)) ?_).trans atMost))
  · simp only [Hub.edges, hub, sum_product, sum_map, row_source, column_target]
  intro P p hP' new earlier q q' hq hq'
  obtain ⟨hp, hP⟩ := insert_subset_iff.1 hP'
  obtain ⟨i, k, rfl⟩ := ends hp
  simp only [row_source, column_target] at earlier ⊢
  let ignored : Finset H := insert z ((Iio i).map source ∪ (Iio k).map target)
  have few : #ignored ≤ i + k + 1 := (card_insert_le _ _).trans <| Nat.succ_le_succ <| (card_union_le _ _).trans <| by
    rw [card_map, card_map, Fin.card_Iio, Fin.card_Iio]
  have keeps_source (j) : source j ∉ ignored ↔ i ≤ j := by simp [ignored, sz, (st j _).symm]
  have keeps_target (j) : target j ∉ ignored ↔ k ≤ j := by simp [ignored, tz, st]
  refine EdgesLose.step (ih (i + k + 1) (by omega) (by omega)) hP' (S := (↑ignored : Set H)ᶜ) ?_
    ((keeps_source i).2 le_rfl) ((keeps_target k).2 le_rfl) (fun hz => hz (mem_insert_self _ _)) ?_ hq hq'
  · have := Set.ncard_add_ncard_compl (↑ignored : Set H)
    rw [Set.ncard_coe_finset] at this
    rw [Nat.card_coe_set_eq]
    omega
  · intro p old kept kept'
    obtain ⟨i', k', rfl⟩ := ends (hP old)
    have hi : i.1 ≤ i'.1 := (keeps_source i').1 kept
    have hk : k.1 ≤ k'.1 := (keeps_target k').1 kept'
    have := earlier _ old
    simp only [row_source, column_target] at this
    obtain rfl : i' = i := Fin.ext (by omega)
    obtain rfl : k' = k := Fin.ext (by omega)
    exact new old

/-- With `r = 2 ^ (2 / 7)`, the sum of `r ^ (-(i + k + 1))` over the twenty-five edges is at least `10`. -/
theorem ten_le_sum : (10 : ℝ) ≤ ∑ i : Fin 5, ∑ k : Fin 5, ((2 : ℝ) ^ (-2 / 7 : ℝ)) ^ (i + k + 1 : ℕ) := by
  have base : (0.82 : ℝ) ≤ 2 ^ (-2 / 7 : ℝ) := by
    refine le_of_pow_le_pow_left₀ (n := 7) (by norm_num) (by positivity) ?_
    rw [← Real.rpow_mul_natCast zero_le_two]
    norm_num
  calc (10 : ℝ) ≤ ∑ i : Fin 5, ∑ k : Fin 5, (0.82 : ℝ) ^ (i + k + 1 : ℕ) := by simp only [Fin.sum_univ_five]; norm_num
    _ ≤ _ := by gcongr

/-- On `h` lanes, the loss of an edge is at least `r ^ (h - 10)`. -/
theorem edgesLose_rpow (h : ℕ) : EdgesLose F V h ⌈(2 : ℝ) ^ (2 * (h - 10 : ℝ) / 7)⌉₊ := by
  induction h using Nat.strong_induction_on with | _ h ih
  obtain small | hh := le_or_gt h 10
  · intro H _ C e a u v hH he huv ha
    refine le_trans (Nat.ceil_le.2 ?_) (edgesLose_one h C hH he huv ha)
    have : (h : ℝ) ≤ 10 := by exact_mod_cast small
    exact (Real.rpow_le_one_of_one_le_of_nonpos one_le_two (by linarith)).trans_eq Nat.cast_one.symm
  refine EdgesLose.rows hh (fun m _ _ => ih (h - m) (by omega)) fun x hx => Nat.ceil_le.2 ?_
  have term (i k : Fin 5) : (2 : ℝ) ^ (2 * (h - 10 : ℝ) / 7) * ((2 : ℝ) ^ (-2 / 7 : ℝ)) ^ (i + k + 1 : ℕ) ≤
      ⌈(2 : ℝ) ^ (2 * ((h - (i + k + 1) : ℕ) - 10 : ℝ) / 7)⌉₊ := by
    refine le_trans (le_of_eq ?_) (Nat.le_ceil _)
    rw [← Real.rpow_mul_natCast zero_le_two, ← Real.rpow_add two_pos, Nat.cast_sub (by omega)]
    congr 1
    ring
  have : (2 : ℝ) ^ (2 * (h - 10 : ℝ) / 7) * 10 ≤ 10 * x :=
    calc _ ≤ _ := mul_le_mul_of_nonneg_left ten_le_sum (by positivity)
      _ ≤ ∑ i : Fin 5, ∑ k : Fin 5, (⌈(2 : ℝ) ^ (2 * ((h - (i + k + 1) : ℕ) - 10 : ℝ) / 7)⌉₊ : ℝ) := by
        simp only [mul_sum]
        exact sum_le_sum fun i _ => sum_le_sum fun k _ => term i k
      _ ≤ _ := by exact_mod_cast hx
  linarith

/-- A linear cover for `h ≥ 2` lanes has dimension at least `2 ^ (2 (h - 10) / 7)`. -/
theorem LinearCover.rpow_le_finrank {H : Type} [Finite H] (C : LinearCover F V H) (hH : 2 ≤ Nat.card H) :
    (2 : ℝ) ^ (2 * (Nat.card H - 10 : ℝ) / 7) ≤ finrank F V :=
  Nat.ceil_le.1 (EdgesLose.le_finrank (edgesLose_rpow _) C le_rfl hH)

end TwoWayAutomata
