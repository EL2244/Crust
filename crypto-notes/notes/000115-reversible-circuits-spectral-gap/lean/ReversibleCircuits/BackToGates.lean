import ReversibleCircuits.Ring
import ReversibleCircuits.FoldedRing
/-!
# Back to gates (Section 2.5)

Each move of the ring is a product of a bounded number of commuting gates, so at most `2 n + 64` groups of gates remove half of
every bias between them. The ring can be laid over the wires in any order, so a group of gates on three random wires removes a
share `1 / (4 n + 128)`. We keep track of which groups are affine, for Remark 2.5.
-/
noncomputable section
namespace ReversibleCircuits
open Equiv Function Finset Matrix

variable {n m t : ℕ} {f : Tuple n t → ℝ}

/-! ## A move is a product of gates -/

/-- The controlled flips that add a polynomial of degree at most `d`. -/
def flipsOfDegree (d : ℕ) : Subgroup (Perm (Str 3)) :=
  .closure {σ | ∃ j l, j + l ≤ d ∧ σ = controlledFlip fun a b => a ^ j * b ^ l}

theorem flipsOfDegree_le (d : ℕ) : flipsOfDegree d ≤ controlledFlips :=
  (Subgroup.closure_le _).2 fun _ ⟨j, l, _, e⟩ => ⟨.ofAdd fun a b => a ^ j * b ^ l, e.symm⟩

theorem flipsOfDegree_one_le : flipsOfDegree 1 ≤ affineGates := by
  have affine (A : Str 3 →ₗ[ZMod 2] ZMod 2) (b) {g} (h : ∀ x : Str 3, g (x 1) (x 2) = A x + b) : IsAffine (controlledFlip g) :=
    isAffine_iff.2 ⟨.id + A.smulRight (Pi.single 0 1), Pi.single 0 b, fun x => funext fun k => by
      by_cases e : k = 0 <;> simp [controlledFlip, h, e, add_assoc]⟩
  refine (Subgroup.closure_le _).2 ?_
  rintro _ ⟨j, l, h, rfl⟩
  obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ : j = 0 ∧ l = 0 ∨ j = 1 ∧ l = 0 ∨ j = 0 ∧ l = 1 := by omega
  exacts [affine 0 1 (by simp), affine (.proj 1) 0 (by simp), affine (.proj 2) 0 (by simp)]

theorem canAdd_monomial {d : ℕ} {T : Finset (Fin n)} (w : Triple n) (sub : T ⊆ {w 1, w 2}) (card : #T ≤ d) :
    CanAdd (gatesAt (flipsOfDegree d) w) (w 0) fun x => ∏ v ∈ T, x v := by
  have ne : w 1 ≠ w 2 := by simp
  have degree : (if w 1 ∈ T then 1 else 0) + (if w 2 ∈ T then 1 else 0) ≤ d := by
    rwa [← sum_pair (f := fun v => if v ∈ T then 1 else 0) ne, sum_ite_mem, inter_eq_right.2 sub, ← card_eq_sum_ones]
  refine (canAdd_gatesAt (Subgroup.subset_closure (by exact ⟨_, _, degree, rfl⟩)) w).congr fun x => ?_
  simp only [pow_ite, pow_one, pow_zero]
  rw [← prod_pair (f := fun v => if v ∈ T then x v else 1) ne, prod_ite_mem, inter_eq_right.2 sub]

/-- `⌈|S| / 2⌉` pairs cover a set `S`. -/
theorem exists_covering_pairs {S : Finset (Fin n)} (two : 2 ≤ #S) :
    ∃ C ⊆ S.powersetCard 2, #C ≤ (#S + 1) / 2 ∧ ∀ v ∈ S, ∃ p ∈ C, v ∈ p := by
  suffices ∀ k, ∀ U ⊆ S, #U ≤ 2 * k → ∃ C ⊆ S.powersetCard 2, #C ≤ k ∧ ∀ v ∈ U, ∃ p ∈ C, v ∈ p from
    this _ S Subset.rfl (by omega)
  intro k
  induction k with
  | zero => exact fun U _ h => ⟨∅, by simp_all⟩
  | succ k ih =>
    intro U sub card
    obtain ⟨T, hT, cardT⟩ := exists_subset_card_eq (min_le_left #U 2)
    obtain ⟨p, covers, hp⟩ := exists_subsuperset_card_eq (hT.trans sub) (by omega) two
    obtain ⟨C, pairs, few, rest⟩ := ih (U \ T) (sdiff_subset.trans sub) (by rw [card_sdiff_of_subset hT]; omega)
    refine ⟨insert p C, insert_subset (mem_powersetCard.2 hp) pairs, (card_insert_le ..).trans (by omega), fun v hv => ?_⟩
    rw [exists_mem_insert]
    exact (em (v ∈ T)).imp (@covers v) fun h => rest v (mem_sdiff.2 ⟨hv, h⟩)

/-- The degree of the functions that the move `Xᵢ` adds. -/
def degree (i : ZMod m) : ℕ := if i = 1 then 2 else 1

namespace WireRing
variable (R : WireRing n m) (i : ZMod m)

/-- Squaring is linear, so `y³ = y · y²` is quadratic in the bits of `y`. -/
theorem cube_eq_sum (x : Str n) (v : R.block 2) :
    R.cube x v = ∑ j, ∑ l, (∏ u ∈ {j.1, l.1}, x u) * R.field.symm (R.basis j * R.basis l ^ 2) v := by
  have value : R.field ((R.block 2).restrict x) = ∑ j, x j.1 • R.basis j := by
    simp only [basis, ← map_smul, ← map_sum]
    exact congrArg _ (funext fun k => by simp [Pi.single_apply])
  have pair (j l : Fin n) : ∏ u ∈ {j, l}, x u = x j * x l := by
    by_cases e : j = l <;> simp [e, ← sq]
  rw [cube, value, pow_succ', sum_pow_char 2, sum_mul_sum]
  simp only [pair, _root_.smul_pow, ZMod.pow_card, smul_mul_smul_comm, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul]

/-- A group that can add all the monomials of low degree in `yᵢ₊₁` to `yᵢ` contains the move `Xᵢ`. -/
theorem move_le {K : Subgroup (Perm (Str n))}
    (monomial : ∀ u ∈ R.block i, ∀ T ⊆ R.block (i + 1), #T ≤ degree i → CanAdd K u fun x => ∏ v ∈ T, x v) :
    (R.move i).group ≤ K := by
  refine (R.move i).group_le fun u hu φ hφ => ?_
  specialize monomial u hu
  have linear : 1 ≤ degree i := by unfold degree; split_ifs <;> omega
  have quadratic (h : i + 1 = 2) : degree i = 2 := ite_eq_left (by linear_combination h)
  rw [mem_terms] at hφ
  generalize i + 1 = k at hφ monomial quadratic
  cases hφ with
  | one => exact monomial ∅ (by simp) (by simp)
  | bit v => simpa using monomial {v.1} (by simp) linear
  | cube v =>
    simp only [cube_eq_sum]
    exact .sum fun j _ => .sum fun l _ => .mul_const (monomial _ (by simp [insert_subset_iff]) (quadratic rfl ▸ card_le_two)) _

/-- The number of pairs of control wires that `Xᵢ` needs: all 15 for the quadratic move, and otherwise enough to cover `yᵢ₊₁`. -/
def controlPairs : ℕ := if i = 1 then 15 else (#(R.block (i + 1)) + 1) / 2

/-- The number of groups of gates that `Xᵢ` needs: one for each target wire and each pair of control wires. -/
def cost : ℕ := #(R.block i) * R.controlPairs i

theorem exists_controlPairs : ∃ C ⊆ (R.block (i + 1)).powersetCard 2, #C ≤ R.controlPairs i ∧
    ∀ T ⊆ R.block (i + 1), #T ≤ degree i → ∃ p ∈ C, T ⊆ p := by
  have := R.four_le (i + 1)
  unfold controlPairs degree
  split_ifs with h
  · refine ⟨_, Subset.rfl, by rw [card_powersetCard, h, one_add_one_eq_two, R.card_block_two]; decide, fun T sub card => ?_⟩
    obtain ⟨p, covers, hp⟩ := exists_subsuperset_card_eq sub card (by omega)
    exact ⟨p, mem_powersetCard.2 hp, covers⟩
  · obtain ⟨C, pairs, few, covers⟩ := exists_covering_pairs (S := R.block (i + 1)) (by omega)
    refine ⟨C, pairs, few, fun T sub card => ?_⟩
    obtain ⟨_, le, sub, one⟩ := exists_subsuperset_card_eq sub card (by omega)
    obtain ⟨v, rfl⟩ := card_eq_one.1 one
    exact (covers v (by simpa using sub)).imp fun p => And.imp_right fun hv => le.trans (by simpa)

/-- `Xᵢ` lies in a product of few groups of controlled flips, with targets in `yᵢ` and controls in `yᵢ₊₁`. -/
theorem exists_triples : ∃ G : Finset (Triple n), #G ≤ R.cost i ∧
    (∀ w ∈ G, w 0 ∈ R.block i ∧ w 1 ∈ R.block (i + 1) ∧ w 2 ∈ R.block (i + 1)) ∧
    (R.move i).group ≤ G.sup (gatesAt (flipsOfDegree (degree i))) := by
  classical
  obtain ⟨C, pairs, few, covers⟩ := R.exists_controlPairs i
  have (u : R.block i) (p : C) :
      ∃ w : Triple n, w 0 = u ∧ p.1 = {w 1, w 2} ∧ w 1 ∈ R.block (i + 1) ∧ w 2 ∈ R.block (i + 1) := by
    obtain ⟨sub, two⟩ := mem_powersetCard.1 (pairs p.2)
    obtain ⟨j, l, ne, e⟩ := card_eq_two.1 two
    have mem : j ∈ R.block (i + 1) ∧ l ∈ R.block (i + 1) := by simpa [e, insert_subset_iff] using sub
    have apart {v} (h : v ∈ R.block (i + 1)) : u.1 ≠ v := ((R.move i).disjoint.forall_ne_finset h u.2).symm
    exact ⟨triple (apart mem.1) (apart mem.2) ne, rfl, e, mem⟩
  choose w target controls placed using this
  refine ⟨univ.image (uncurry w), card_image_le.trans (by simpa [cost] using Nat.mul_le_mul_left _ few), ?_, ?_⟩
  · exact forall_mem_image.2 fun ⟨u, p⟩ _ => ⟨(target u p).symm ▸ u.2, placed u p⟩
  · refine R.move_le i fun u hu T sub card => ?_
    obtain ⟨p, hp, le⟩ := covers T sub card
    have can := canAdd_monomial (w ⟨u, hu⟩ ⟨p, hp⟩) (le.trans (controls _ ⟨p, hp⟩).le) card
    rw [target] at can
    exact can.mono (le_sup (mem_image_of_mem (uncurry w) (mem_univ (_, _))))

/-- **Lemma 2.4** in full. The moves are products of gates, so they generate no odd permutation. -/
theorem generated_eq [NeZero m] : R.generated = alternatingGroup (Str n) :=
  le_antisymm (iSup_le fun i => (R.exists_triples i).choose_spec.2.2.trans (Finset.sup_le fun w _ =>
    (gatesAt_le_actingOn _ w).trans (actingOn_le_alternatingGroup (R.six_le.trans' (by omega)) w))) R.alternatingGroup_le

/-- The wires of the chosen groups of gates for `Xᵢ`. -/
def triples : Finset (Triple n) := (R.exists_triples i).choose

theorem wires_subset {w : Triple n} (hw : w ∈ R.triples i) : wires w ⊆ R.block (i + 1) ∪ R.block i := fun u hu => by
  obtain ⟨k, rfl⟩ := mem_wires.1 hu
  have := (R.exists_triples i).choose_spec.2.1 w hw
  fin_cases k <;> simp [this]

theorem sum_triples_le {F : Triple n → ℝ} {B : ℝ} (nonneg : 0 ≤ B) (h : ∀ w ∈ R.triples i, F w ≤ B) :
    ∑ w ∈ R.triples i, F w ≤ R.cost i * B :=
  (sum_le_sum h).trans (by rw [sum_const, nsmul_eq_mul]; gcongr; exact (R.exists_triples i).choose_spec.1)

/-- **Inequality (2.4).** The chosen groups of gates remove half of every bias between them. -/
theorem half_le_sum_loss_gates [NeZero m] (ht : t + 2 ≤ 2 ^ n) (hf : IsBias f) :
    1 / 2 * l2Norm f ^ 2 ≤ ∑ i, ∑ w ∈ R.triples i, loss (gatesAt (flipsOfDegree (degree i)) w) f ^ 2 := by
  refine (R.half_le_sum_loss ht hf).trans (sum_le_sum fun i _ => ?_)
  obtain ⟨-, placed, product⟩ := (R.exists_triples i).choose_spec
  have apart {w} (hw : w ∈ R.triples i) : w 0 ∈ R.block i ∧ w 1 ∉ R.block i ∧ w 2 ∉ R.block i :=
    have outside {v} (h : v ∈ R.block (i + 1)) := disjoint_left.1 (R.move i).disjoint h
    (placed w hw).imp_right (And.imp outside outside)
  exact (sq_loss_mono product).trans (sq_loss_le_sum fun w hw w' hw' _ π hπ σ hσ =>
    controlledFlips_commute (apart hw) (apart hw') (Subgroup.map_mono (flipsOfDegree_le _) hπ) σ
      (Subgroup.map_mono (flipsOfDegree_le _) hσ))

theorem sum_card_block [NeZero m] : ∑ i, #(R.block i) = n := by
  rw [← card_biUnion fun i _ j _ => R.disjoint, eq_univ_of_forall fun u => mem_biUnion.2 (by simpa using (R.partition u).exists)]
  simp

end WireRing

/-! ## Counting the groups -/

namespace FoldedRing
variable [NeZero m] (R : FoldedRing n m)

theorem card_block_one : #(R.block 1) = 4 := by
  have ne (k : ℕ) (hk : k = 1 ∨ k = 2) := (R.add_ne 1 k hk).symm
  exact R.card_eq_four 1 (by convert ne 1 (by omega); norm_num) (by convert ne 2 (by omega); norm_num)

theorem cost_one : R.cost 1 = 60 := by simp [WireRing.cost, WireRing.controlPairs, R.card_block_one]

/-- The move from `y₃`, which has up to seven wires, needs at most 24 groups. The other affine moves need two for each target
wire. -/
theorem cost_le {i : ZMod m} (h : i ≠ 1) : R.cost i ≤ 2 * #(R.block i) + if i = 2 then 12 else 0 := by
  rw [WireRing.cost, WireRing.controlPairs, ite_eq_right h]
  split_ifs with two
  · have := R.card_le_seven (2 + 1)
    rw [two, R.card_block_two]
    omega
  · rw [R.card_eq_four (i + 1) (fun e => h (by linear_combination e)) fun e => two (by linear_combination e)]
    omega

theorem sum_cost_affine_le : ∑ i ∈ univ.erase 1, R.cost i ≤ 2 * n + 4 := by
  have total := R.sum_card_block
  rw [← add_sum_erase _ _ (mem_univ 1), R.card_block_one] at total
  refine (sum_le_sum fun i hi => R.cost_le (ne_of_mem_erase hi)).trans ?_
  rw [sum_add_distrib, ← mul_sum, sum_ite_eq']
  split_ifs <;> omega

end FoldedRing

/-! ## Laying the ring over the wires in a random order -/

variable [Nonempty (Triple n)] {G H : Subgroup (Perm (Str 3))}

/-- The mean of `|h f|²`, for the gates of the kind `G` on three random wires. -/
def meanLoss (G : Subgroup (Perm (Str 3))) (f : Tuple n t → ℝ) : ℝ := (unif (Triple n)).ex fun w => loss (gatesAt G w) f ^ 2

theorem meanLoss_nonneg (G : Subgroup (Perm (Str 3))) (f : Tuple n t → ℝ) : 0 ≤ meanLoss G f :=
  Law.ex_nonneg _ _ fun _ => sq_nonneg _

/-- Relabelling the wires at random takes any triple to a uniform one. -/
theorem ex_relabel_le (le : G ≤ H) (w : Triple n) (f : Tuple n t → ℝ) :
    ((unif (Perm (Fin n))).ex fun τ => (loss (gatesAt G w) fun x => f (relabel τ • x)) ^ 2) ≤ meanLoss H f := by
  have uniform : (law fun τ : Perm (Fin n) => τ • w) = unif (Triple n) := law_eq_unif_of_symm fun a b => by
    obtain ⟨σ, rfl⟩ := Perm.exists_smul_eq_embedding b a
    exact ⟨.mulLeft σ, fun τ => by simp [mul_smul]⟩
  rw [meanLoss, ← ex_unif_comp uniform]
  exact Law.ex_mono _ fun τ =>
    (pow_le_pow_left₀ (loss_nonneg ..) (loss_smul_le (conj_mem_gatesAt τ)) 2).trans (sq_loss_mono (Subgroup.map_mono le))

/-- **The average of (2.4).** Let `G` contain the controlled flips, and `H` the affine ones. Then 60 random groups of the first
kind and `2 n + 4` of the second remove half of every bias between them. -/
theorem half_le_meanLoss (hn : 14 ≤ n) (ht : t + 2 ≤ 2 ^ n) (hf : IsBias f) (hG : flipsOfDegree 2 ≤ G) (hH : flipsOfDegree 1 ≤ H) :
    1 / 2 * l2Norm f ^ 2 ≤ 60 * meanLoss G f + (2 * n + 4) * meanLoss H f := by
  obtain ⟨m, _, ⟨R⟩⟩ := exists_foldedRing hn
  let share (i : ZMod m) := ∑ w ∈ R.triples i,
    (unif (Perm (Fin n))).ex fun τ => (loss (gatesAt (flipsOfDegree (degree i)) w) fun x => f (relabel τ • x)) ^ 2
  have share_le {i K} (h : flipsOfDegree (degree i) ≤ K) : share i ≤ R.cost i * meanLoss K f :=
    R.sum_triples_le i (meanLoss_nonneg K f) fun w _ => ex_relabel_le h w f
  calc 1 / 2 * l2Norm f ^ 2 ≤ ∑ i, share i := by
        simp only [share, ← Law.ex_sum]
        exact Law.const_le_ex _ fun τ => l2Norm_smul_tuple (relabel τ) f ▸ R.half_le_sum_loss_gates ht (hf.smul_tuple _)
    _ = share 1 + ∑ i ∈ univ.erase 1, share i := (add_sum_erase _ _ (mem_univ 1)).symm
    _ ≤ R.cost 1 * meanLoss G f + ∑ i ∈ univ.erase 1, R.cost i * meanLoss H f :=
        add_le_add (share_le (by rwa [degree, ite_eq_left rfl]))
          (sum_le_sum fun i hi => share_le (by rwa [degree, ite_eq_right (ne_of_mem_erase hi)]))
    _ ≤ _ := by
        rw [R.cost_one, ← sum_mul]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (mod_cast R.sum_cost_affine_le) (meanLoss_nonneg H f))

/-- **The lower bound on the gap,** for a uniform element of any group of three-bit gates that has the controlled flips. -/
theorem le_spectralGap_gatesAt (hn : 14 ≤ n) (ht : t + 2 ≤ 2 ^ n) (hG : controlledFlips ≤ G) :
    1 / (4 * n + 128) ≤ spectralGap (groupWalk (unif (Triple n)) (gatesAt G)) t := by
  refine le_spectralGap (div_le_one_of_le₀ (by norm_cast; omega) (by positivity)) fun f hf => ?_
  have := half_le_meanLoss hn ht hf ((flipsOfDegree_le 2).trans hG) ((flipsOfDegree_le 1).trans hG)
  rw [one_div_mul_eq_div, div_le_iff₀ (by positivity), ← meanLoss]
  linarith

/-- The same bound holds if only `60` gates in `2 n + 64` are allowed to be non-linear. -/
theorem le_spectralGap_mostlyAffine (hn : 14 ≤ n) (ht : t + 2 ≤ 2 ^ n) :
    1 / (4 * n + 128) ≤ spectralGap (mostlyAffine n (60 / (2 * n + 64))) t := by
  rw [mostlyAffine_eq]
  refine le_spectralGap (div_le_one_of_le₀ (by norm_cast; omega) (by positivity)) fun f hf => ?_
  rw [Law.ex_prod, ex_coin (by positivity) (div_le_one_of_le₀ (by norm_cast; omega) (by positivity))]
  calc 1 / (4 * n + 128) * l2Norm f ^ 2 = 1 / 2 * l2Norm f ^ 2 / (2 * n + 64) := by field_simp; ring
    _ ≤ (60 * meanLoss ⊤ f + (2 * n + 4) * meanLoss affineGates f) / (2 * n + 64) := by
        gcongr; exact half_le_meanLoss hn ht hf le_top flipsOfDegree_one_le
    _ = 60 / (2 * n + 64) * meanLoss ⊤ f + (1 - 60 / (2 * n + 64)) * meanLoss affineGates f := by field_simp; ring

end ReversibleCircuits
