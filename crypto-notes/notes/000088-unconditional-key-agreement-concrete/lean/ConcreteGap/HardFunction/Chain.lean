import ConcreteGap.Chain.Cells
import ConcreteGap.Halves.Defs
import Shared.Probability.Fourier.Cube

/-!
# Halves that take turns cannot follow a chain of linear look-ups

This is the induction of the security proof, in a simpler setting. Each look-up is linear in the string, and a nonzero
change of the string changes the answer at almost every address. So if the address is spread out independently of what is
hidden in a turn, then the answer is spread out over the hidden changes. These do not affect what is hidden in the next
turn, where the answer is the address.

"Spread out" is a weak notion here: each turn may make a rare set of addresses more likely by a factor of about `D / ε`.
That does no harm, because the addresses are long.
-/

noncomputable section
namespace ConcreteGap.HardFunction
open Complexity Finset Classical Chain

/-- A first address, a way of looking up an address in a string, and a last look-up that gives a single bit. -/
structure LinearChain (Seed T F : Type) [AddCommGroup F] where
  start : Seed ≃ F
  look : F → (T → F2) →+ F
  last : F → (T → F2) →+ F2

namespace LinearChain
variable {Seed T F : Type} [AddCommGroup F] (C : LinearChain Seed T F)

/-- Each address is the answer to the one before. -/
def address (σ : Seed) (t : T → F2) : ℕ → F
  | 0 => C.start σ
  | j + 1 => C.look (address σ t j) t

theorem address_add {σ : Seed} {t d : T → F2} {j : ℕ} (same : ∀ i < j, C.look (C.address σ t i) d = 0) :
    ∀ i ≤ j, C.address σ (t + d) i = C.address σ t i
  | 0, _ => rfl
  | i + 1, le => by rw [address, address_add same i (by omega), map_add, same i le, add_zero, address]

variable [Fintype T] (I : ℕ → Finset T) (gift : ℕ → Seed → (T → F2) → ℕ)

/-- The changes that the waiting half does not notice in the turn `j`, even if it is told all addresses so far. -/
def hidden (j : ℕ) (σ : Seed) (t : T → F2) : Finset (T → F2) :=
  {d | Unnoticed (I j) (gift j σ) t d ∧ ∀ i < j, C.look (C.address σ t i) d = 0}

variable {C I gift} {j K : ℕ} {σ : Seed} {t d : T → F2} {g : ℕ → ℝ} {A : Seed → (T → F2) → F2}

theorem mem_hidden : d ∈ C.hidden I gift j σ t ↔ Unnoticed (I j) (gift j σ) t d ∧ ∀ i < j, C.look (C.address σ t i) d = 0 := by
  simp [hidden]

/-- The hidden changes divide the strings into cells. -/
theorem isPartition_hidden : IsPartition (C.hidden I gift j σ) where
  zero_mem t := by simp [mem_hidden, Unnoticed]
  shift t d mem d' := by
    obtain ⟨⟨support, sameGift⟩, same⟩ := mem_hidden.1 mem
    rw [mem_hidden, mem_hidden, Unnoticed, Unnoticed, sameGift, add_assoc]
    exact and_congr (and_congr_left' (forall₂_congr fun i out => by simp [support i out]))
      (forall₂_congr fun i lt => by rw [C.address_add same i lt.le, map_add, same i lt, zero_add])

/-- What is hidden in the next turn does not depend on what is hidden in this one. -/
theorem hidden_succ_add (turns : TakesTurns K I g gift A) (lt : j + 1 < K) (mem : d ∈ C.hidden I gift j σ t) :
    C.hidden I gift (j + 1) σ (t + d) = C.hidden I gift (j + 1) σ t := by
  ext d'
  rw [mem_hidden, mem_hidden]
  refine and_congr ⟨fun h => ?_, turns.rectangle j lt σ t d d' (mem_hidden.1 mem).1⟩
    (forall₂_congr fun i lt => by rw [C.address_add (mem_hidden.1 mem).2 i (by omega)])
  simpa only [add_assoc, ZModModule.add_self, add_zero] using
    turns.rectangle j lt σ (t + d) d d' (mem_hidden.1 (isPartition_hidden.mem_add mem)).1 h

variable [Fintype F]

/-- The gift and the addresses are short, so many changes are hidden. -/
theorem pr_few_hidden (turns : TakesTurns K I g gift A) (lt : j < K) {ε : ℝ}
    (entropy : Fintype.card F ^ (j + 1) * (2 : ℝ) ^ g j ≤ ε * 2 ^ #(I j)) (σ : Seed) :
    (unif (T → F2)).pr (fun t => #(C.hidden I gift j σ t) < Fintype.card F) ≤ ε := by
  refine (pr_small_le (fun t => (gift j σ t, (fun i : ↥(I j)ᶜ => t i), fun i : Fin j => C.address σ t (i + 1)))
    (range ⌊(2 : ℝ) ^ g j⌋₊ ×ˢ univ) (fun t => ?_) (fun t d same => ?_) _).trans ?_
  · exact mem_product.2 ⟨mem_range.2 (Nat.le_floor (by exact_mod_cast turns.short j lt σ t)), mem_univ _⟩
  · simp only [Prod.mk.injEq] at same
    have addresses : ∀ i ≤ j, C.address σ (t + d) i = C.address σ t i
      | 0, _ => rfl
      | i + 1, le => congrFun same.2.2 ⟨i, le⟩
    refine mem_hidden.2 ⟨⟨fun i out => by simpa using congrFun same.2.1 ⟨i, mem_compl.2 out⟩, same.1⟩, fun i lt => ?_⟩
    simpa [address, addresses i lt.le] using addresses (i + 1) lt
  · rw [div_le_iff₀ (by positivity), ← card_add_card_compl (I j), pow_add, ← mul_assoc]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity)) (by positivity)).trans entropy) (by positivity))
    rw [card_product, card_range, card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, ZMod.card, Fintype.card_coe,
      Fintype.card_fin]
    exact le_of_eq (by push_cast; ring)

/-- At the address `u`, the changes in `Z` leave the answer as it is `κ` times too often. -/
def Heavy (C : LinearChain Seed T F) (κ : ℝ) (Z : Finset (T → F2)) (u : F) : Prop :=
  κ * #Z / Fintype.card F < #{d ∈ Z | C.look u d = 0}

/-- If each nonzero change is missed at only `D` addresses, then few addresses are heavy for a large set of changes. -/
theorem pr_heavy_le {D κ : ℝ} (D0 : 0 ≤ D) (κ0 : 0 < κ) (roots : ∀ d ≠ 0, (unif F).pr (C.look · d = 0) ≤ D / Fintype.card F)
    {Z : Finset (T → F2)} (large : Fintype.card F ≤ #Z) : (unif F).pr (C.Heavy κ Z) ≤ (D + 1) / κ := by
  have F0 : (0 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.card_pos
  have large' : (Fintype.card F : ℝ) ≤ #Z := by exact_mod_cast large
  have Z0 := F0.trans_le large'
  have each (d) (_ : d ∈ Z) : (unif F).pr (C.look · d = 0) ≤ D / Fintype.card F + if d = 0 then 1 else 0 := by
    split_ifs with zero
    exacts [le_add_of_nonneg_of_le (by positivity) (Law.pr_le_one _ _), (roots d zero).trans_eq (add_zero _).symm]
  have mean : (unif F).ex (fun u => #{d ∈ Z | C.look u d = 0}) ≤ #Z * (D / Fintype.card F) + #Z / Fintype.card F := by
    rw [Law.ex_card_filter]
    refine (sum_le_sum each).trans ?_
    rw [sum_add_distrib, sum_const, nsmul_eq_mul, sum_ite_eq', add_le_add_iff_left]
    split_ifs
    exacts [(one_le_div F0).2 large', by positivity]
  refine ((unif F).pr_gt_le (fun _ => Nat.cast_nonneg _) (by positivity)).trans
    ((div_le_div_of_nonneg_right mean (by positivity)).trans_eq ?_)
  field_simp

/-- Unless the address is heavy, the answer is at most `κ` times too likely to be bad for the next turn. -/
theorem pr_next_bad_le (turns : TakesTurns K I g gift A) (lt : j + 1 < K) {κ p : ℝ} (κ0 : 0 ≤ κ) (p0 : 0 ≤ p)
    {Bad : Finset (T → F2) → F → Prop} (rare : ∀ Z, (unif F).pr (Bad Z) ≤ p) (σ : Seed) :
    (unif (T → F2)).pr (fun t => ¬C.Heavy κ (C.hidden I gift j σ t) (C.address σ t j) ∧
      Bad (C.hidden I gift (j + 1) σ t) (C.address σ t (j + 1))) ≤ p * κ := by
  have cells : IsPartition (C.hidden I gift j σ) := isPartition_hidden
  refine cells.pr_le (by positivity) fun t _ => ?_
  rw [card_eq_sum_card_fiberwise (f := fun d => C.address σ (t + d) (j + 1)) (t := {v | Bad (C.hidden I gift (j + 1) σ t) v})
    fun d mem => by
      obtain ⟨mem, -, bad⟩ := mem_filter.1 mem
      simpa [hidden_succ_add turns lt mem] using bad, Nat.cast_sum]
  refine (sum_le_card_nsmul _ _ (κ * #(C.hidden I gift j σ t) / Fintype.card F) fun v _ => ?_).trans ?_
  · -- Move to a string with the answer `v`, which is not heavy.
    by_cases occurs : ∃ d ∈ C.hidden I gift j σ t,
      ¬C.Heavy κ (C.hidden I gift j σ (t + d)) (C.address σ (t + d) j) ∧ C.address σ (t + d) (j + 1) = v
    swap
    · refine (Nat.cast_eq_zero.2 (card_eq_zero.2 (filter_false_of_mem fun d mem answer => ?_))).trans_le (by positivity)
      exact occurs ⟨d, (mem_filter.1 mem).1, (mem_filter.1 mem).2.1, answer⟩
    obtain ⟨d, mem, light, answer⟩ := occurs
    rw [Heavy, not_lt, cells.card_eq mem] at light
    refine le_trans (Nat.cast_le.2 ((card_le_card (filter_subset_filter _ (filter_subset _ _))).trans_eq ?_)) light
    rw [← cells.card_filter mem (C.address σ · (j + 1) = v), ← answer]
    refine congrArg card (filter_congr fun d' mem' => ?_)
    rw [address, C.address_add (mem_hidden.1 mem').2 j le_rfl, map_add _ _ d', address, add_eq_left]
  · have := mul_le_mul_of_nonneg_right (rare (C.hidden I gift (j + 1) σ t)) (show 0 ≤ κ * #(C.hidden I gift j σ t) by positivity)
    rw [pr_unif] at this
    rw [nsmul_eq_mul]
    convert this using 1 <;> ring

variable [Finite Seed] [Nonempty Seed] {D ε : ℝ}

/-- **The addresses are spread out, independently of what is hidden.** -/
theorem pr_bad_le (turns : TakesTurns K I g gift A) (D0 : 0 ≤ D) (ε0 : 0 < ε)
    (roots : ∀ d ≠ 0, (unif F).pr (C.look · d = 0) ≤ D / Fintype.card F)
    (entropy : ∀ j < K, Fintype.card F ^ (j + 1) * (2 : ℝ) ^ g j ≤ ε * 2 ^ #(I j)) (lt : j < K)
    {Bad : Finset (T → F2) → F → Prop} (rare : ∀ Z, Fintype.card F ≤ #Z → (unif F).pr (Bad Z) ≤ ε * (ε / (D + 1)) ^ j) :
    (unif (Seed × (T → F2))).pr (fun ω => Bad (C.hidden I gift j ω.1 ω.2) (C.address ω.1 ω.2 j)) ≤ 2 * (j + 1) * ε := by
  induction j using Nat.strong_induction_on generalizing Bad with
  | _ j ih =>
  have small : (unif (Seed × (T → F2))).pr (fun ω => #(C.hidden I gift j ω.1 ω.2) < Fintype.card F) ≤ ε :=
    (pr_unif_prod _).trans_le (Law.ex_le_const _ (pr_few_hidden turns lt (entropy j lt)))
  replace rare (Z : Finset (T → F2)) : (unif F).pr (fun u => Fintype.card F ≤ #Z ∧ Bad Z u) ≤ ε * (ε / (D + 1)) ^ j := by
    by_cases large : Fintype.card F ≤ #Z
    · simpa only [large, true_and] using rare Z large
    · exact (Law.pr_eq_zero _ fun _ h => large h.1).trans_le (by positivity)
  suffices large : (unif (Seed × (T → F2))).pr (fun ω => Fintype.card F ≤ #(C.hidden I gift j ω.1 ω.2) ∧
      Bad (C.hidden I gift j ω.1 ω.2) (C.address ω.1 ω.2 j)) ≤ 2 * j * ε + ε from
    (Law.pr_le_add _ fun ω bad => (lt_or_ge _ _).imp_right (And.intro · bad)).trans ((add_le_add small large).trans_eq (by ring))
  cases j with
  | zero =>
    -- The first address is the seed, on which the first turn does not depend.
    obtain ⟨σ₀⟩ := ‹Nonempty Seed›
    have first (σ t) : C.hidden I gift 0 σ t = C.hidden I gift 0 σ₀ t := by
      ext d
      simp only [mem_hidden, Nat.not_lt_zero, false_imp_iff, implies_true, and_true]
      exact ⟨turns.first _ _ _ _, turns.first _ _ _ _⟩
    rw [← unif_prod_unif, Law.pr_prod']
    refine Law.ex_le_const _ fun t => le_of_eq_of_le ?_ ((rare (C.hidden I gift 0 σ₀ t)).trans (by simp))
    rw [← pr_unif_equiv C.start]
    exact Law.pr_congr _ fun σ => by rw [first σ t, address]
  | succ j =>
    have κ0 : 0 < (D + 1) / (ε * (ε / (D + 1)) ^ j) := by positivity
    have heavy := ih j j.lt_succ_self (by omega) fun Z large =>
      (pr_heavy_le D0 κ0 roots large).trans_eq (div_div_cancel₀ (by positivity))
    have light := Law.ex_le_const (unif Seed) (pr_next_bad_le (C := C) turns lt κ0.le (by positivity) rare)
    refine (Law.pr_le_add _ fun ω bad => (Classical.em (C.Heavy ((D + 1) / (ε * (ε / (D + 1)) ^ j)) (C.hidden I gift j ω.1 ω.2)
      (C.address ω.1 ω.2 j))).imp_right (And.intro · bad)).trans (add_le_add (by exact_mod_cast heavy) ?_)
    refine (pr_unif_prod _).trans_le (light.trans_eq ?_)
    have : 0 < (ε / (D + 1)) ^ j := by positivity
    rw [pow_succ]
    generalize (ε / (D + 1)) ^ j = p at this
    field_simp

/-- At the address `u`, the last look-up is biased on the changes in `Z`. -/
def Biased (C : LinearChain Seed T F) (ε : ℝ) (Z : Finset (T → F2)) (u : F) : Prop :=
  (ε * #Z) ^ 2 < (∑ d ∈ Z, bitSign (C.last u d)) ^ 2

omit [Finite Seed] [Nonempty Seed] in
/-- If each nonzero change flips the last bit at nearly half of the addresses, then few addresses are biased. -/
theorem pr_biased_le {η : ℝ} (ε0 : 0 < ε) (η0 : 0 ≤ η) (bias : ∀ d ≠ 0, (unif F).ex (fun u => bitSign (C.last u d)) ≤ η)
    {Z : Finset (T → F2)} (large : Fintype.card F ≤ #Z) : (unif F).pr (C.Biased ε Z) ≤ (η + 1 / Fintype.card F) / ε ^ 2 := by
  have F0 : (0 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.card_pos
  have large' : (Fintype.card F : ℝ) ≤ #Z := by exact_mod_cast large
  have Z0 := F0.trans_le large'
  have pair (d d') : (unif F).ex (fun u => bitSign (C.last u d) * bitSign (C.last u d')) ≤ η + if d = d' then 1 else 0 := by
    simp only [← bitSign_add, ← map_add]
    split_ifs with same
    · simpa [same, ZModModule.add_self] using η0
    · exact (bias _ fun zero => same (add_right_cancel (zero.trans (ZModModule.add_self d').symm))).trans_eq (add_zero _).symm
  have mean : (unif F).ex (fun u => (∑ d ∈ Z, bitSign (C.last u d)) ^ 2) ≤ #Z * (#Z * η + 1) := by
    simp only [sq, sum_mul_sum, Law.ex_sum]
    rw [← nsmul_eq_mul]
    exact sum_le_card_nsmul _ _ _ fun d mem => (sum_le_sum fun d' _ => pair d d').trans_eq (by simp [sum_add_distrib, mem])
  calc (unif F).pr (C.Biased ε Z) ≤ #Z * (#Z * η + 1) / (ε * #Z) ^ 2 :=
        ((unif F).pr_gt_le (fun _ => sq_nonneg _) (by positivity)).trans (div_le_div_of_nonneg_right mean (by positivity))
    _ = (η + 1 / #Z) / ε ^ 2 := by field_simp
    _ ≤ _ := by gcongr

/-- **A function that takes `k + 1` turns cannot guess the bit at the end of `k` look-ups.** -/
theorem pr_guess_le {k : ℕ} {η : ℝ} (turns : TakesTurns (k + 1) I g gift A) (D0 : 0 ≤ D) (ε0 : 0 < ε) (η0 : 0 ≤ η)
    (roots : ∀ d ≠ 0, (unif F).pr (C.look · d = 0) ≤ D / Fintype.card F)
    (bias : ∀ d ≠ 0, (unif F).ex (fun u => bitSign (C.last u d)) ≤ η)
    (entropy : ∀ j < k + 1, Fintype.card F ^ (j + 1) * (2 : ℝ) ^ g j ≤ ε * 2 ^ #(I j))
    (long : (η + 1 / Fintype.card F) / ε ^ 2 ≤ ε * (ε / (D + 1)) ^ k) :
    (unif (Seed × (T → F2))).pr (fun ω => A ω.1 ω.2 = C.last (C.address ω.1 ω.2 k) ω.2) ≤ 2 * (k + 1) * ε + (1 + ε) / 2 := by
  refine (Law.pr_le_add _ fun ω right =>
    (Classical.em (C.Biased ε (C.hidden I gift k ω.1 ω.2) (C.address ω.1 ω.2 k))).imp_right (And.intro · right)).trans
    (add_le_add (pr_bad_le turns D0 ε0 roots entropy k.lt_succ_self fun Z large => (pr_biased_le ε0 η0 bias large).trans long) ?_)
  refine (pr_unif_prod _).trans_le (Law.ex_le_const _ fun σ => ?_)
  refine (isPartition_hidden (C := C) (I := I) (gift := gift) (j := k) (σ := σ)).pr_le (by positivity) fun t ⟨fair, right⟩ => ?_
  -- The guess is the same for all hidden changes, and nearly half of them flip the bit.
  have balanced := (abs_le_of_sq_le_sq' (not_lt.1 fair) (mul_nonneg ε0.le (Nat.cast_nonneg _))).2
  rw [card_filter, Nat.cast_sum]
  refine (sum_le_sum (g := fun d => (1 + bitSign (C.last (C.address σ t k) d)) / 2) fun d mem => ?_).trans ?_
  · obtain ⟨unnoticed, same⟩ := mem_hidden.1 mem
    dsimp only at right ⊢
    rw [turns.answer σ t d unnoticed, C.address_add same k le_rfl, right, map_add]
    obtain h | h : C.last (C.address σ t k) d = 0 ∨ C.last (C.address σ t k) d = 1 :=
      (by decide : ∀ b : F2, b = 0 ∨ b = 1) _
    · split_ifs <;> simp [h]
    · simp [h]
  · rw [← sum_div, sum_add_distrib, sum_const, nsmul_eq_mul]
    linarith

end LinearChain
end ConcreteGap.HardFunction
