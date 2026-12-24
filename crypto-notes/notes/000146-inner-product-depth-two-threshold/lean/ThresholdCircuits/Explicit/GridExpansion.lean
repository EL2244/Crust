import ThresholdCircuits.Explicit.Batch
import ThresholdCircuits.Explicit.Grid
import ThresholdCircuits.Explicit.Shifts

/-!
# Uncrossing the whole grid

Every crossing of the fine grid is uncrossed, and the result is rounded to the sites, with the jumps in residue classes
that cut few wires. So the length shrinks in proportion to the coordinates. The paper takes the best shift. We find a
good one by binary search, which keeps the summary of a term polylogarithmic.
-/

noncomputable section

namespace ThresholdCircuits

open Finset Shared Counters

namespace Grid

variable {n r q m z j : ℕ}

/-- For each coordinate, a residue class modulo `2 ^ j` that cuts at most its share of the wires `y`. -/
def lightShift (j : ℕ) (y : Cell n r → Load (Fin 4)) (k : Bool) : Fin (2 ^ j) :=
  ⟨_, lightClass_lt (base · k) (fun c => len (apart k) (y c)) j⟩

/-- Rounding with the light shift divides the length by `2 ^ j`. -/
theorem len_lightShift (y : Cell n r → Load (Fin 4)) :
    2 ^ j * len blocks (∑ c, push (fun u => site (lightShift j y) (base c + corner u)) (y c)) ≤
      ∑ c, len taxicab (y c) := by
  simp only [len_sum, len_rounded, len_taxicab]
  rw [sum_comm, mul_sum]
  exact (sum_le_sum fun k _ => classWeight_lightClass_le (base · k) (fun c => len (apart k) (y c)) j).trans_eq sum_comm

/-- The total loads of the groups confirm the light shift, if the group of a crossing tells how far it follows the path
of the binary search. -/
theorem lightShift_congr {G : Type} [Fintype G] [DecidableEq G] {y y' : Cell n r → Load (Fin 4)} (group : Cell n r → G)
    (level : G → Bool → ℕ)
    (tells : ∀ c k, ∀ l ≤ j, base c k % 2 ^ l = lightShift j y k % 2 ^ l ↔ l ≤ level (group c) k)
    (h : ∀ a, ∑ c : {c // group c = a}, y' c = ∑ c : {c // group c = a}, y c) : lightShift j y' = lightShift j y := by
  refine funext fun k => Fin.ext (lightClass_congr _ _ _ j fun l hl => ?_)
  have weight (x : Cell n r → Load (Fin 4)) :
      classWeight (base · k) (fun c => len (apart k) (x c)) l (lightShift j y k) =
        ∑ a, if l ≤ level a k then len (apart k) (∑ c : {c // group c = a}, x c) else 0 := by
    rw [classWeight, ← Fintype.sum_fiberwise group]
    refine sum_congr rfl fun a _ => ?_
    simp only [tells _ k l hl, fun c : {c // group c = a} => c.2]
    split_ifs <;> simp only [len_sum, sum_const_zero]
  exact (weight y').trans (by simp only [h]; exact (weight y).symm)

/-- Join up the rounded crossings `F`, attach the ends of the lines, and drop the wires that have collapsed. -/
theorem attach_ends {t : Bool → Fin z} {y c F} {bits : ℕ}
    (net : Net (sites m) (fun p : Cell (z * m) r × Fin 4 × Fin q => site t (position (segment p))) y c F)
    (within : Within y (sites m)) (segments : Fintype.card (Wire (z * m) r q × Fin (z * m + 1)) ≤ bits) :
    ∃ y', Net (sites m) (endLoc (ends m z)) y' (c + .bits (25 * bits + 6 * y.card + 3))
        (fun x => ∑ u : _ → Bool, (if ∀ e, x e = u (endSegment e) then 1 else 0) * F fun p => u (segment p)) ∧
      Within y' (sites m) ∧ y'.card ≤ len blocks y' ∧ len blocks y' - 8 * m * (z * r * q) ≤ len blocks y := by
  have z0 := (t true).pos
  have mem (s : Wire (z * m) r q × _) := site_mem t (position_le s)
  let legs : Load Point :=
    loadOf fun e : Wire (z * m) r q ⊕ _ => (endLoc (ends m z) e, site t (position (endSegment e)))
  replace within : Within (legs + y) (sites m) := .add (fun _ he => by
    obtain ⟨e, rfl⟩ := mem_loadOf.1 he
    exact ⟨endLoc_mem z0 e, mem _⟩) within
  have outer := Net.wires (S := sites m) (loc := Sum.elim (endLoc (ends m z)) fun s => site t (position s)) .inl
    (fun e => .inr (endSegment e)) (endLoc_mem z0) fun _ => mem _
  have joined : Net _ _ (legs + y) _ _ := outer.contract (net.rename segment fun _ => rfl) mem
  refine ⟨_, (joined.drop_loops within).mono subset_rfl le_rfl ?_,
    fun e he => within e (Multiset.mem_of_mem_filter he), ?_, ?_⟩
  · have : legs.card = _ := (card_loadOf _).trans Fintype.card_sum
    have : Fintype.card (Wire (z * m) r q) ≤ Fintype.card (Wire (z * m) r q × Fin (z * m + 1)) :=
      Fintype.card_le_of_injective (·, 0) fun _ _ => congrArg Prod.fst
    simp only [Cost.le_def, Cost.add_height, Cost.add_size, Cost.add_degree, Cost.times, Cost.bits, Multiset.card_add,
      Fintype.card_sum]
    omega
  · exact le_trans (by simp only [len_const, mul_one, le_rfl])
      (len_le_len (ρ := fun _ _ => 1) fun e he => one_le_blocks (Multiset.mem_filter.1 he).2)
  · have dropped := len_mono blocks_nonneg (Multiset.filter_le (fun e => e.1 ≠ e.2) (legs + y))
    have short : len blocks legs ≤ len (fun _ _ => 2) legs := len_le_len fun _ he => by
      obtain ⟨e, rfl⟩ := mem_loadOf.1 he
      exact blocks_endLoc_le t e
    rw [len_const, card_loadOf] at short
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool] at short
    push_cast at short
    rw [len_add] at dropped
    linarith only [dropped, short]

end Grid

namespace SmallGadget

open Grid

variable {q ρ : ℕ} {O : Type} [Fintype O] (g : SmallGadget q ρ O)

/-- The crossings alone, with their legs at the sites. -/
theorem crossings (m : ℕ) :
    ∃ b : Budget, ∀ N j r : ℕ, 2 ^ j ≤ N → Fintype.card (Cell (2 ^ j * m) r) ≤ N ^ 2 →
      ExpandsInto 1 (fun x : Cell (2 ^ j * m) r × Fin 4 × Fin q → Bool => ∏ c, diagonals q fun e => x (c, e)) 1
        (b.size N) fun κ F => ∃ (o : Cell (2 ^ j * m) r → O) (t : Bool → Fin (2 ^ j)) (y : Load Point),
          κ = ∑ c, g.counters (o c) ∧
          Net (sites m) (fun p => site t (position (segment p))) y
            ⟨b.height * Fintype.card (Cell (2 ^ j * m) r), b.size N, b.degree N⟩ F ∧
          Within y (sites m) ∧ y.card = ∑ c, (g.load (o c)).card ∧
          2 ^ j * len blocks y ≤ ∑ c, len taxicab (g.load (o c)) := by
  obtain ⟨b, batch⟩ := g.batch (sites m)
  have := b.size_le; have := b.degree_le
  obtain ⟨P, hP⟩ : ∃ P, P = #(sites m) ^ 4 := ⟨_, rfl⟩
  refine ⟨⟨b.height,
    fun N => N ^ 2 * ((N ^ 2 * 2 ^ (ρ + 2) + 1) ^ 19) ^ (P * (Nat.log 2 N + 1) ^ 2) +
      (P * (Nat.log 2 N + 1) ^ 2 * b.size N + 1),
    fun N => P * (Nat.log 2 N + 1) ^ 2 * b.degree N + 1, by fun_prop, by fun_prop⟩, fun N j r hj hI => ?_⟩
  choose level hlevel using exists_level j
  -- A group consists of the crossings with the same four sites and the same place in the two binary searches.
  let group (t : Bool → Fin (2 ^ j)) (c : Cell (2 ^ j * m) r) : (Fin 4 → sites m) × (Bool → Fin (j + 1)) :=
    (fun u => ⟨_, site_mem t (corner_le c u)⟩, fun k => level (t k) (base c k))
  have groups : Fintype.card ((Fin 4 → sites m) × (Bool → Fin (j + 1))) ≤ P * (Nat.log 2 N + 1) ^ 2 := by
    have := Nat.le_log_of_pow_le one_lt_two hj
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_coe, Fintype.card_fin, Fintype.card_bool, hP]
    gcongr
  refine (batch N _ _ _ (lightShift j) group Prod.fst hI fun y y' =>
    lightShift_congr _ (fun a k => a.2 k) fun _ _ => hlevel _ _).mono le_rfl (le_add_right ?_) ?_
  · exact Nat.mul_le_mul (by simpa using Nat.pow_le_pow_left hj 2) (Nat.pow_le_pow_right (by positivity) groups)
  rintro κ F ⟨o, t, ht, hκ, net⟩
  refine ⟨o, t, ∑ c, push (fun u => site t (base c + corner u)) (g.load (o c)), hκ, ?_, .sum _ fun c e he => ?_,
    by simp only [Multiset.card_sum, card_push], ht ▸ len_lightShift _⟩
  · simp only [position_segment]
    exact net.mono subset_rfl le_rfl ⟨le_rfl, le_add_left (Nat.succ_le_succ (Nat.mul_le_mul_right _ groups)),
      Nat.succ_le_succ (Nat.mul_le_mul_right _ groups)⟩
  · obtain ⟨e, -, rfl⟩ := mem_push.1 he
    exact ⟨site_mem t (corner_le c _), site_mem t (corner_le c _)⟩

/-- The whole grid. Its inner wires lower the weights, in proportion to the number `R` of crossings. -/
theorem grid (m : ℕ) (hm : 0 < m) :
    ∃ b : Budget, ∀ N j r R : ℕ, 2 ^ j ≤ N → 0 < r → Fintype.card (Cell (2 ^ j * m) r) = R → R ≤ N ^ 2 →
      ExpandsInto 1 (wireTensor (Wire (2 ^ j * m) r q)) 1 (b.size N) fun κ G =>
        ∃ (o : Cell (2 ^ j * m) r → O) (y : Load Point), κ = ∑ c, g.counters (o c) + only .weight (-(4 * (q * R) : ℕ)) ∧
          Net (sites m) (endLoc (ends m (2 ^ j))) y ⟨b.height * R, b.size N, b.degree N⟩ G ∧
          Within y (sites m) ∧ y.card ≤ len blocks y ∧
          2 ^ j * (len blocks y - 8 * m * (2 ^ j * r * q)) ≤ ∑ c, len taxicab (g.load (o c)) := by
  obtain ⟨b, crossings⟩ := g.crossings m
  obtain ⟨M, hM⟩ := Finite.exists_le fun o => (g.load o).card
  obtain ⟨E, hE⟩ : ∃ E, E = 100 * q + 6 * M + 3 := ⟨_, rfl⟩
  have := b.size_le; have := b.degree_le
  refine ⟨⟨b.height + E, fun N => b.size N + 2 * (E * N ^ 2), fun N => b.degree N + E * N ^ 2, by fun_prop,
    by fun_prop⟩, fun N j r R hj hr hR le => .shift (4 * (q * R)) ?_⟩
  have R0 : 0 < R := by simp only [← hR, Fintype.card_prod, Fintype.card_fin]; positivity
  have segments : Fintype.card (Wire (2 ^ j * m) r q × Fin (2 ^ j * m + 1)) ≤ 4 * (q * R) := by
    have : 0 < 2 ^ j * m := by positivity
    simp only [← hR, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    exact (Nat.mul_le_mul_left _ (show _ ≤ 2 * (2 ^ j * m) by omega)).trans_eq (by ring)
  rw [funext wireTensor_eq]
  obtain ⟨A, _, κ, F, card, expands, terms⟩ := crossings N j r hj (hR ▸ le)
  refine ⟨A, _, κ, _, le_add_right card,
    fun x => (Expands.linear _ fun u : _ → Bool => expands fun p => u (segment p)).mono ?_, fun a => ?_⟩
  · refine (sum_le_sum (g := fun _ => 1) fun u _ => by split_ifs <;> simp).trans ?_
    simp only [sum_const, card_univ, Fintype.card_fun, Fintype.card_bool, nsmul_eq_mul, mul_one]
    exact_mod_cast Nat.pow_le_pow_right two_pos segments
  obtain ⟨o, t, y, hκ, net, within, card, short⟩ := terms a
  obtain ⟨y', net, within, proper, length⟩ := attach_ends net within segments
  refine ⟨o, y', by rw [hκ], net.mono subset_rfl le_rfl ?_, within, proper,
    le_trans (mul_le_mul_of_nonneg_left (by simpa only [Nat.cast_pow, Nat.cast_ofNat] using length) (by positivity))
      short⟩
  have : y.card ≤ M * R :=
    card.trans_le ((sum_le_sum fun c _ => hM _).trans (by rw [sum_const, card_univ, hR, smul_eq_mul, mul_comm]))
  have : E * R = 100 * (q * R) + 6 * (M * R) + 3 * R := by rw [hE]; ring
  have := Nat.mul_le_mul_left E le
  simp only [Cost.le_def, Cost.add_height, Cost.add_size, Cost.add_degree, Cost.bits, hR, add_mul b.height]
  omega

end SmallGadget

end ThresholdCircuits
