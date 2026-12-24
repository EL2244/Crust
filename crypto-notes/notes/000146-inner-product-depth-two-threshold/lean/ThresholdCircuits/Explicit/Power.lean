import ThresholdCircuits.Networks.Legs
import ThresholdCircuits.Formulas.Totals
import Shared.LinearAlgebra.Growth

/-!
# Many copies of one gadget

A gadget is a sum of networks `T o`. Each has a few statistics, such as its numbers of wires. In a product of `n`
copies, we collect all terms with the same total statistics into one network. We do so by halving: we sum over the
totals of one half, and tell them to all the points. This takes `O(log n)` more bits at the top and only `O(n)` in all,
with a constant that is logarithmic in the size of the gadget. This replaces the paper's nodes that divide a wire among
many gadgets.
-/

noncomputable section

namespace ThresholdCircuits

open Finset Shared

variable {V ι O D I G : Type} [Fintype O] [Fintype D] (stat : O → D → ℕ) (T : O → (ι → Bool) → ℤ)

/-- The terms with the totals `a`, in the product of one copy of the gadget for each element of `I`. -/
def powerPart (I : Type) [Fintype I] [DecidableEq I] (a : D → ℕ) (x : I × ι → Bool) : ℤ :=
  withTotals stat (fun i o => T o fun e => x (i, e)) a

variable [Fintype I] [DecidableEq I]

/-- The totals that occur. -/
def totals (I : Type) [Fintype I] [DecidableEq I] : Finset (D → ℕ) := univ.image fun o : I → O => ∑ i, stat (o i)

/-- The parts add up to the power. -/
theorem sum_powerPart (x : I × ι → Bool) :
    ∑ a : totals stat I, powerPart stat T I a x = ∏ i, ∑ o, T o fun e => x (i, e) := by
  rw [sum_coe_sort _ fun a => powerPart stat T I a x, Fintype.prod_sum]
  refine sum_comm.trans (sum_congr rfl fun o _ => ?_)
  rw [sum_ite_eq, ite_eq_left (by simp [totals])]

variable {stat}

/-- There are polynomially many parts. -/
theorem card_totals_le {ρ N : ℕ} (small : ∀ o k, stat o k < 2 ^ ρ) (hI : Fintype.card I ≤ N) :
    Fintype.card (totals stat I) ≤ (N * 2 ^ ρ + 1) ^ Fintype.card D := by
  classical
  rw [Fintype.card_coe]
  refine (card_le_card (t := Fintype.piFinset fun _ => range (N * 2 ^ ρ + 1)) fun a ha => ?_).trans (by simp)
  obtain ⟨o, -, rfl⟩ := mem_image.1 ha
  refine Fintype.mem_piFinset.2 fun k => mem_range_succ_iff.2 ?_
  rw [Finset.sum_apply]
  exact (sum_le_sum fun i _ => (small _ k).le).trans (by simpa using hI)

omit [Fintype O] [Fintype D] [DecidableEq I] in
theorem total_lt {ρ j : ℕ} (small : ∀ o k, stat o k < 2 ^ ρ) (hI : Fintype.card I ≤ 2 ^ j) (o : I → O) (k : D) :
    (∑ i, stat (o i)) k < 2 ^ (ρ + j) := by
  rw [Finset.sum_apply, pow_add, mul_comm]
  refine (sum_le_sum fun i _ => Nat.le_sub_one_of_lt (small (o i) k)).trans_lt ?_
  rw [sum_const, card_univ, smul_eq_mul]
  exact Nat.mul_lt_mul_of_le_of_lt hI (Nat.sub_one_lt (by positivity)) (by positivity)

/-- A gadget with at most `2 ^ ρ` terms, whose statistics have `ρ` bits. The statistic `k` counts the copies of
`wires k` in the network of a term, and `tree` connects all its points. -/
structure IsGadget (stat : O → D → ℕ) (T : O → (ι → Bool) → ℤ) (S : Finset V) (loc : ι → V) (wires : D → Load V)
    (tree : Load V) (ρ : ℕ) : Prop where
  card_le : Fintype.card O ≤ 2 ^ ρ
  stat_lt : ∀ o k, stat o k < 2 ^ ρ
  net : ∀ o, ∃ c, Net S loc (∑ k, stat o k • wires k) c (T o)
  wires_within : ∀ k, Within (wires k) S
  tree_within : Within tree S
  connects : Connects tree S
  nonempty : S.Nonempty

/-- Each part of a product of at most `2 ^ j` copies has a network of cost `c`. Beside the wires that its totals count,
it has `ℓ` copies of the tree. -/
def HasPowers (stat : O → D → ℕ) (T : O → (ι → Bool) → ℤ) (S : Finset V) (loc : ι → V) (wires : D → Load V)
    (tree : Load V) (j ℓ : ℕ) (c : Cost) : Prop :=
  ∀ (I : Type) [Fintype I] [DecidableEq I], Fintype.card I ≤ 2 ^ j → ∀ a,
    Net S (fun p => loc p.2) (∑ k, a k • wires k + ℓ • tree) c (powerPart stat T I a)

variable {T} {S : Finset V} {loc : ι → V} {wires : D → Load V} {tree : Load V} {ρ j ℓ n : ℕ} {c c' : Cost}

theorem HasPowers.mono (h : HasPowers stat T S loc wires tree j ℓ c) (le : c ≤ c') :
    HasPowers stat T S loc wires tree j ℓ c' := fun I _ _ hI a => (h I hI a).mono subset_rfl le_rfl le

namespace IsGadget

variable (h : IsGadget stat T S loc wires tree ρ)
include h

theorem within (a : D → ℕ) : Within (∑ k, a k • wires k) S := .sum _ fun k => (h.wires_within k).nsmul _

/-- Totals with many wires do not occur, so we need networks only for the others. -/
theorem hasPowers (hs : 0 < c.size) (hm : 0 < c.degree)
    (net : ∀ (I : Type) [Fintype I] [DecidableEq I], Fintype.card I ≤ 2 ^ j → ∀ a : D → ℕ,
      (∑ k, a k • wires k).card ≤ 2 ^ (ρ + j) * ∑ k, (wires k).card →
      Net S (fun p => loc p.2) (∑ k, a k • wires k + ℓ • tree) c (powerPart stat T I a)) :
    HasPowers stat T S loc wires tree j ℓ c := by
  intro I _ _ hI a
  obtain ⟨o, rfl⟩ | no := em (∃ o : I → O, ∑ i, stat (o i) = a)
  · refine net I hI _ ?_
    simp only [Multiset.card_sum, Multiset.card_nsmul, mul_sum]
    exact sum_le_sum fun k _ => Nat.mul_le_mul_right _ (total_lt h.stat_lt hI o k).le
  · exact (Net.zero h.nonempty hs hm).congr fun x => sum_eq_zero fun o _ => ite_eq_right fun e => no ⟨o, e⟩

/-- For one copy, tell all points which term it is. -/
theorem one_copy (net : ∀ o, Net S loc (∑ k, stat o k • wires k) c (T o))
    (hn : 2 ^ ρ * ∑ k, (wires k).card + tree.card * ρ + #S * ρ + 1 ≤ n) :
    HasPowers stat T S loc wires tree 0 ρ
      ⟨c.height + #S * ρ, (2 ^ ρ + 1) * (c.size + 1 + 12 * n), c.degree + 1 + 4 * n⟩ := by
  classical
  refine h.hasPowers (by dsimp only; positivity) (by dsimp only; positivity) fun I _ _ hI a (few : _ ≤ 2 ^ ρ * _) => ?_
  have card : Fintype.card (I → O) ≤ 2 ^ ρ := by
    rw [Fintype.card_fun]
    exact (Nat.pow_le_pow_left h.card_le _).trans ((Nat.pow_le_pow_right (by positivity) hI).trans (by simp))
  refine (Net.sum_index (c := ⟨c.height, c.size + 1, c.degree + 1⟩) (n := n) (fun o => ?_) card (h.within a)
    h.tree_within h.connects h.nonempty (by omega)).mono subset_rfl le_rfl
      ⟨le_rfl, Nat.mul_le_mul_right _ (Nat.succ_le_succ card), le_rfl⟩
  by_cases e : ∑ i, stat (o i) = a <;> simp only [e, ite_true, ite_false]
  · refine (Net.prod univ fun i _ => (net (o i)).rename (i, ·) fun _ => rfl).mono subset_rfl ?_ ?_
    · simp only [← e, Finset.sum_apply, sum_smul]
      exact sum_comm.le
    · obtain e | e : Fintype.card I = 0 ∨ Fintype.card I = 1 := by omega
      all_goals simp [Cost.le_def, e]
  · exact .zero h.nonempty (by simp) (by simp)

/-- For twice as many copies, tell all points the totals of the first half, which have `ℓ'` bits. -/
theorem double {ℓ' : ℕ} (half : HasPowers stat T S loc wires tree j ℓ c) (hs : 0 < c.size) (hm : 0 < c.degree)
    (hℓ' : ℓ' = Fintype.card D * (ρ + j))
    (hn : 2 ^ (ρ + (j + 1)) * ∑ k, (wires k).card + tree.card * (2 * ℓ + ℓ') + #S * ℓ' + 1 ≤ n) :
    HasPowers stat T S loc wires tree (j + 1) (2 * ℓ + ℓ')
      ⟨c.height + c.height + #S * ℓ', (2 ^ ℓ' + 1) * (c.size + c.size + 12 * n), c.degree + c.degree + 4 * n⟩ := by
  classical
  refine h.hasPowers (by dsimp only; positivity) (by dsimp only; positivity) fun I _ _ hI a few => ?_
  obtain ⟨group, small⟩ := exists_halves hI
  have card : Fintype.card (D → Fin (2 ^ (ρ + j))) = 2 ^ ℓ' := by simp [hℓ', pow_mul']
  have part (g b) := (half _ (small g) b).rename (loc' := fun p : I × ι => loc p.2) (fun p => (p.1, p.2)) fun _ => rfl
  refine ((Net.sum_index (c := c + c) (n := n) (fun b => ?_) card.le ((h.within a).add (h.tree_within.nsmul (2 * ℓ)))
    h.tree_within h.connects h.nonempty ?_).mono subset_rfl (by rw [add_nsmul, add_assoc]) (by rw [card]; rfl)).congr
      fun x => withTotals_halves stat group _ a fun o k _ => total_lt h.stat_lt (small true) _ k
  · by_cases e : ∀ k, b k ≤ a k
    · simp only [ite_eq_left e]
      refine ((part true _).mul (part false _)).mono subset_rfl (le_of_eq ?_) le_rfl
      rw [add_add_add_comm, ← sum_add_distrib, two_mul, add_nsmul]
      simp only [← add_nsmul, fun k => Nat.add_sub_cancel' (e k)]
    · simp only [ite_eq_right e]
      exact .zero h.nonempty (Nat.add_pos_left hs _) (Nat.add_pos_left hm _)
  · simp only [Multiset.card_add, Multiset.card_nsmul]
    linarith only [few, hn]

/-- The solution of the recursion. The tree carries at most `A` bits for each copy, and `Y` exceeds the number of
alternatives at every level. -/
theorem halving (net : ∀ o, Net S loc (∑ k, stat o k • wires k) c (T o)) {d A M : ℕ} (hd : Fintype.card D = d)
    (hA : A = ρ + d * (ρ + 1)) (hM : M = 2 ^ ρ * ∑ k, (wires k).card + tree.card * A + #S * A + 1) (j Y : ℕ)
    (hY : 2 ^ (ρ + d * (ρ + j)) < Y) :
    ∃ ℓ, ℓ + d * (ρ + j + 1) = 2 ^ j * A ∧ HasPowers stat T S loc wires tree j ℓ
      ⟨2 ^ j * c.height + #S * ℓ, Y ^ (j + 1) * (2 ^ j * (c.size + 1 + 12 * M * (j + 1))),
        2 ^ j * (c.degree + 1 + 4 * M * (j + 1))⟩ := by
  have Ypos : 0 < Y := Nat.zero_lt_of_lt hY
  have room {j ℓ ℓ'} (hℓ : ℓ ≤ 2 ^ j * A) (hℓ' : ℓ' ≤ 2 ^ j * A) :
      2 ^ (ρ + j) * ∑ k, (wires k).card + tree.card * ℓ + #S * ℓ' + 1 ≤ 2 ^ j * M := by
    rw [hM, pow_add]
    linarith only [Nat.mul_le_mul_left tree.card hℓ, Nat.mul_le_mul_left #S hℓ', Nat.one_le_two_pow (n := j)]
  induction j with
  | zero =>
    have base := h.one_copy net (room (j := 0) (by omega) (by omega))
    have := Nat.pow_le_pow_right two_pos (Nat.le_add_right ρ (d * (ρ + 0)))
    exact ⟨ρ, by simp [hA], base.mono ⟨by simp, Nat.mul_le_mul (by rw [pow_one]; omega) (by simp), by simp⟩⟩
  | succ j ih =>
    have hY' : 2 ^ (ρ + d * (ρ + j)) < Y := lt_of_le_of_lt (by gcongr <;> omega) hY
    obtain ⟨ℓ, hℓ, half⟩ := ih hY'
    have hℓ' : 2 * ℓ + d * (ρ + j) + d * (ρ + (j + 1) + 1) = 2 ^ (j + 1) * A := by rw [pow_succ]; linarith only [hℓ]
    have doubled := h.double (ℓ' := d * (ρ + j)) half (by dsimp only; positivity) (by dsimp only; positivity)
      (by rw [hd]) (room (by omega) (by omega))
    refine ⟨_, hℓ', doubled.mono ⟨le_of_eq (by dsimp only; ring), ?_, le_of_eq (by dsimp only; ring)⟩⟩
    have alternatives : 2 ^ (d * (ρ + j)) < Y := (Nat.pow_le_pow_right two_pos le_add_self).trans_lt hY'
    exact (Nat.mul_le_mul alternatives (Nat.add_le_add_left (Nat.le_mul_of_pos_left _ (pow_pos Ypos (j + 1))) _)).trans
      (le_of_eq (by dsimp only; ring))

/-- **Powers of a gadget are explicit.** Their height is linear, and the tree needs `O(ρ)` bits for each copy. -/
theorem power :
    ∃ (H : ℕ) (s m : ℕ → ℕ), QuasiPolyBounded s ∧ PolyBounded m ∧
      ∀ (N : ℕ) (I : Type) [Fintype I] [DecidableEq I], Fintype.card I ≤ N ^ 2 → ∀ a,
        Net S (fun p => loc p.2) (∑ k, a k • wires k + (2 * Fintype.card I * (ρ + Fintype.card D * (ρ + 1))) • tree)
          ⟨H * Fintype.card I, s N, m N⟩ (powerPart stat T I a) := by
  choose c net using h.net
  obtain ⟨c, hc⟩ := Cost.exists_bound c
  generalize hd : Fintype.card D = d
  generalize hA : ρ + d * (ρ + 1) = A
  obtain ⟨M, hM⟩ : ∃ M, M = 2 ^ ρ * ∑ k, (wires k).card + tree.card * A + #S * A + 1 := ⟨_, rfl⟩
  refine ⟨2 * (c.height + #S * A),
    fun N => (2 ^ (ρ + d * (ρ + (Nat.log 2 (N ^ 2) + 1))) + 1) ^ (Nat.log 2 (N ^ 2) + 1 + 1) *
      (2 * N ^ 2 * (c.size + 1 + 12 * M * (Nat.log 2 (N ^ 2) + 1 + 1))) + 1,
    fun N => 2 * N ^ 2 * (c.degree + 1 + 4 * M * (Nat.log 2 (N ^ 2) + 1 + 1)) + 1, by fun_prop, by fun_prop,
    fun N I _ _ hI a => ?_⟩
  obtain empty | _ := isEmpty_or_nonempty I
  · by_cases e : 0 = a
    · exact (Net.one.mono subset_rfl (Multiset.zero_le _) (by simp [Cost.le_def])).congr
        fun x => by simp [powerPart, withTotals, e]
    · exact (Net.zero h.nonempty (by simp) (by simp)).congr fun x => by simp [powerPart, withTotals, e]
  obtain ⟨j, hj⟩ : ∃ j, j = Nat.log 2 (Fintype.card I) + 1 := ⟨_, rfl⟩
  have le : j ≤ Nat.log 2 (N ^ 2) + 1 := hj ▸ Nat.succ_le_succ (Nat.log_mono_right hI)
  have pow : 2 ^ j ≤ 2 * Fintype.card I := by
    rw [hj, pow_succ']
    exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self 2 Fintype.card_ne_zero)
  have pow' : 2 ^ j ≤ 2 * N ^ 2 := by omega
  obtain ⟨ℓ, hℓ, net⟩ := h.halving (fun o => (net o).mono subset_rfl le_rfl (hc o)) hd hA.symm hM j
    (2 ^ (ρ + d * (ρ + (Nat.log 2 (N ^ 2) + 1))) + 1) (Nat.lt_succ_of_le (Nat.pow_le_pow_right two_pos (by gcongr)))
  have hℓ : ℓ ≤ 2 * Fintype.card I * A := le_trans (by omega) (Nat.mul_le_mul_right A pow)
  refine (net I (hj ▸ (Nat.lt_pow_succ_log_self one_lt_two _).le) a).mono subset_rfl
    (add_le_add le_rfl (nsmul_le_nsmul_left (Multiset.zero_le _) hℓ)) ⟨?_, Nat.le_succ_of_le ?_, Nat.le_succ_of_le ?_⟩
  · exact (add_le_add (Nat.mul_le_mul_right _ pow) (Nat.mul_le_mul_left _ hℓ)).trans (le_of_eq (by ring))
  · exact Nat.mul_le_mul (Nat.pow_le_pow_right (by positivity) (by omega)) (Nat.mul_le_mul pow' (by gcongr))
  · exact Nat.mul_le_mul pow' (by gcongr)

end IsGadget

end ThresholdCircuits
