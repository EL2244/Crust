import ThresholdCircuits.Linear.System
import ThresholdCircuits.Linear.Short
import ThresholdCircuits.Geometry.Statements

/-!
# Removing the inner nodes of many networks

A fine grid has many nodes, while a reduction has a fixed set of points. By Kirszbraun's theorem, in the form of
`System.RemovesInnerNodes`, the inner nodes of `r` networks with the same load can be removed together. Given many
networks, we round their loads to a finite set and deal them out to `r` piles, so that each pile gets nearly the same
number of each load.
-/

noncomputable section

namespace ThresholdCircuits

open Finset Filter Shared

variable {identity : CrossingIdentity} {P : Finset Plane}

/-- If there are at most `r * cap b` things of each kind `b`, then each of `r` piles need get only `cap b` of them. -/
theorem exists_dealing {I B V : Type} [Fintype I] [Fintype B] [DecidableEq B] {r : ℕ} (kind : I → B) (cap : B → ℕ)
    (y : B → Load V) (h : ∀ b, Fintype.card {i // kind i = b} ≤ r * cap b) :
    ∃ pile : I → Fin r, ∀ j, ∑ i : {i // pile i = j}, y (kind i) ≤ ∑ b, cap b • y b := by
  have slot (b : B) : {i // kind i = b} ↪ Fin r × Fin (cap b) :=
    (Function.Embedding.nonempty_of_card_le (by simpa using h b)).some
  refine ⟨fun i => (slot _ ⟨i, rfl⟩).1, fun j => ?_⟩
  rw [← Fintype.sum_fiberwise fun i : Subtype _ => kind i.1]
  refine sum_le_sum fun b _ => ((sum_congr rfl fun i _ => congrArg y i.2).trans (sum_const _)).trans_le
    (nsmul_le_nsmul_left (Multiset.zero_le _) ?_)
  have pile (i : I) (hi : kind i = b) : (slot b ⟨i, hi⟩).1 = (slot _ ⟨i, rfl⟩).1 := by subst hi; rfl
  refine (Fintype.card_le_of_injective (fun i => (slot b ⟨i.1.1, i.2⟩).2) fun i i' same => ?_).trans_eq
    (Fintype.card_fin _)
  have piles := ((pile _ i.2).trans i.1.2).trans ((pile _ i'.2).trans i'.1.2).symm
  exact Subtype.ext (Subtype.ext (Subtype.mk.inj ((slot b).injective (Prod.ext piles same))))

/-- For some `r`, a product of `r` networks with the load `N y` is near networks on `P` that are hardly longer. -/
theorem retract_copies (removes : (linear identity).RemovesInnerNodes) (hP : P.Nonempty) (y : Load Plane)
    (S : Finset Plane) :
    ∃ r > 0, ∀ h K, ∀ᶠ c in atTop, ∀ᶠ N in atTop, ∀ {ι : Type} {loc : ι → Plane} (T : Fin r → _), (∀ i, loc i ∈ P) →
      (∀ j, Drawing S loc (N • y) (h * N) (T j)) →
      Near (2 ^ (K * N))⁻¹ (fun x => ∏ j, T j x) (quasi c N) (IsShort P loc (c * N) (N * (r * (len dist y + 1)))) := by
  classical
  obtain ⟨r, r0, V, embed, copy, glued, S₀, B, good, reduces⟩ := removes P y hP 1 one_pos
  generalize hσ : ∑ j, push (copy j) y = σ at reduces
  obtain ⟨S₁, sub, within⟩ := exists_within (S₀ ∪ univ.biUnion fun j => S.image (copy j)) (σ + 0)
  simp only [union_subset_iff, biUnion_subset, image_subset_iff, mem_univ, forall_const] at sub
  refine ⟨r, r0, fun h K => ?_⟩
  obtain ⟨c₀, reduces⟩ := reduces (2 * σ.card + 0 + #S₁ * (r * #S * h) + K)
  filter_upwards [eventually_ge_atTop c₀, eventually_ge_atTop (B.sup Multiset.card),
    eventually_ge_atTop (#S₁ * (r * #S * h + c₀ + 2 * σ.card))] with c count wires height
  filter_upwards [reduces] with N reduces ι loc T legs drawn
  -- Each network gets its own copy of the plane.
  have apart (j : Fin r) := ((drawn j).push (copy j) (sub.2 j)).rename (loc' := fun i => embed (loc i)) id
    fun i => (glued j _ (legs i)).symm
  have all : Drawing S₁ (fun i => embed (loc i)) (N • (σ + 0)) (r * #S * h * N) fun x => ∏ j, T j x :=
    (Drawing.prod apart).mono subset_rfl (by simp [← hσ, smul_sum]) (le_of_eq (by rw [Fintype.card_fin]; ring))
  refine ((reduces.mono sub.1).substitute all within le_rfl).mono le_rfl (quasi_mono count le_rfl) ?_
  rintro G ⟨β, hβ, drawn⟩
  rw [add_zero] at drawn
  obtain ⟨π, fixes, onto, short⟩ := good β hβ
  refine ⟨_, ((drawn.push π fun v _ => onto v).rename id fun i => (fixes _ (legs i)).symm).mono subset_rfl le_rfl ?_,
    fun _ he => (mem_push.1 he).elim fun e h => h.2 ▸ ⟨onto _, onto _⟩, ?_, ?_⟩
  · rw [← mul_assoc]
    exact Nat.mul_le_mul_right N height
  · rw [card_push, Multiset.card_nsmul, mul_comm]
    exact Nat.mul_le_mul_right N ((le_sup hβ).trans wires)
  · rw [push_nsmul, len_nsmul]
    gcongr

/-- The same for networks with different loads from a finite set `B`. -/
theorem retract_loads (removes : (linear identity).RemovesInnerNodes) (hP : P.Nonempty) (B : Finset (Load Plane))
    (S : Finset Plane) (h : ℕ) :
    ∃ M > 0, ∀ K, ∃ c, ∀ᶠ N in atTop, ∀ {ι : Type} {loc : ι → Plane} (β : Fin M → B) (T : Fin M → _), (∀ i, loc i ∈ P) →
      (∀ i, Drawing S loc (N • (β i).1) (h * N) (T i)) → Near (2 ^ (K * N))⁻¹ (fun x => ∏ i, T i x) (quasi c N)
        (IsShort P loc (c * N) (N * ∑ i, (len dist (β i).1 + 1))) := by
  classical
  -- There are `R A` networks. Each load occurs about `R (a β)` times, and `R` is a multiple of every number of piles.
  obtain ⟨A, hA⟩ := exists_nat_ge (∑ β : B, len dist β.1 + 1)
  have A0 : 0 < A :=
    (Nat.cast_pos (α := ℝ)).1 (by linarith [sum_nonneg (s := univ) fun (β : B) _ => len_dist_nonneg β.1])
  choose r r0 copies using fun a : B → Fin (A + 1) => retract_copies removes hP (∑ β, ((a β).1 + 1) • β.1) S
  obtain ⟨R, R0, dvd⟩ : ∃ R > 0, ∀ a, r a ∣ R := ⟨_, prod_pos fun a _ => r0 a, fun a => dvd_prod_of_mem r (mem_univ a)⟩
  refine ⟨R * A, by positivity, fun K => ?_⟩
  obtain ⟨c₀, copies⟩ := (eventually_all.2 fun a => copies a (R * A * h) K).exists
  obtain ⟨N₀, copies⟩ := eventually_atTop.1 (eventually_all.2 copies)
  obtain ⟨c, hc, few⟩ := exists_quasi (f := fun N => quasi c₀ (R * N)) (by unfold quasi; fun_prop) (c₀ * R)
  refine ⟨c, eventually_atTop.2 ⟨N₀, fun N hN ι loc β T legs drawn => ?_⟩⟩
  let a (b : B) : Fin (A + 1) := ⟨Fintype.card {i // β i = b} / R,
    Nat.lt_succ_of_le (Nat.div_le_of_le_mul ((Fintype.card_subtype_le _).trans (by simp)))⟩
  obtain ⟨w, hw⟩ := dvd a
  have Nw := Nat.le_mul_of_pos_left N (Nat.pos_of_mul_pos_left (hw ▸ R0))
  have wR := Nat.mul_le_mul_right N ((Nat.le_mul_of_pos_left w (r0 a)).trans hw.ge)
  obtain ⟨pile, fits⟩ := exists_dealing (r := r a) β (fun b => w * (a b + 1)) (·.1) fun b => by
    rw [← mul_assoc, ← hw]; exact (Nat.lt_mul_div_succ _ R0).le
  have piled (j : Fin (r a)) : Drawing S loc ((w * N) • ∑ β, ((a β).1 + 1) • β.1) (R * A * h * (w * N))
      fun x => ∏ i : {i // pile i = j}, T i x := by
    refine (Drawing.prod fun i : {i // pile i = j} => drawn i).mono subset_rfl ?_ ?_
    · rw [← smul_sum, mul_comm w N, mul_smul]
      exact nsmul_le_nsmul_right ((fits j).trans_eq (by simp only [smul_sum, smul_smul])) N
    · rw [mul_assoc (R * A)]
      exact Nat.mul_le_mul ((Fintype.card_subtype_le _).trans (by simp)) (Nat.mul_le_mul_left h Nw)
  rw [funext fun x => (Fintype.prod_fiberwise pile (T · x)).symm]
  refine (copies (w * N) (by omega) a _ legs piled).mono (inv_two_pow_le (Nat.mul_le_mul_left K Nw))
    ((quasi_mono le_rfl wR).trans (few N)) fun G short =>
      short.mono ((Nat.mul_le_mul_left _ wR).trans (by rw [← mul_assoc]; exact Nat.mul_le_mul_right N hc)) ?_
  have count : R * ∑ b, (a b).1 * len dist b.1 ≤ ∑ i, len dist (β i).1 := by
    rw [← Fintype.sum_fiberwise β, mul_sum]
    refine sum_le_sum fun b _ => ?_
    rw [sum_congr rfl fun (i : {i // β i = b}) _ => congrArg (len dist ·.1) i.2, sum_const, nsmul_eq_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mod_cast Nat.mul_div_le (Fintype.card {i // β i = b}) R) (len_dist_nonneg _)
  rw [← mul_assoc, ← Nat.cast_mul, show w * N * r a = N * R by linarith only [congrArg (N * ·) hw], Nat.cast_mul,
    mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ N.cast_nonneg
  simp only [len_sum, len_nsmul, Nat.cast_succ, add_one_mul, sum_add_distrib, sum_const, card_univ, Fintype.card_fin,
    nsmul_one, Nat.cast_mul]
  linarith only [count, mul_le_mul_of_nonneg_left hA R.cast_nonneg]

/-- **Inner nodes can be removed from a product of many networks.** Each network of size `h N` gains at most `A N` in
length, where `A` does not depend on `h`. -/
theorem retract (removes : (linear identity).RemovesInnerNodes) (hP : P.Nonempty) (S : Finset Plane) :
    ∃ A > 0, ∀ h, ∃ M > 0, ∀ K, ∃ c, ∀ᶠ N in atTop, ∀ {ι : Type} {loc : ι → Plane} (L : Fin M → ℝ) (T : Fin M → _),
      (∀ i, loc i ∈ P) → (∀ i, IsShort S loc (h * N) (L i) (T i)) →
      Near (2 ^ (K * N))⁻¹ (fun x => ∏ i, T i x) (quasi c N) (IsShort P loc (c * N) (∑ i, (L i + (A : ℕ) * N))) := by
  obtain ⟨loss, round⟩ := exists_rounding S (ρ := dist) fun _ _ => dist_nonneg
  refine ⟨⌈loss⌉₊ + 1, Nat.succ_pos _, fun h => ?_⟩
  obtain ⟨B, round⟩ := round h
  obtain ⟨M, M0, loads⟩ := retract_loads removes hP B S h
  refine ⟨M, M0, fun K => (loads K).imp fun c loads => ?_⟩
  filter_upwards [loads, eventually_gt_atTop 0] with N loads N0 ι loc L T legs networks
  choose y drawn within few short using networks
  choose β hβ fits rounded using fun i => round N N0 (y i) (within i) ((few i).trans_eq (mul_comm ..))
  refine (loads (fun i => ⟨_, hβ i⟩) T legs fun i => (drawn i).mono subset_rfl (fits i) le_rfl).mono le_rfl le_rfl
    fun _ h => h.mono le_rfl ?_
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  push_cast
  linarith only [rounded i, short i, mul_le_mul_of_nonneg_left (Nat.le_ceil loss) N.cast_nonneg]

end ThresholdCircuits
