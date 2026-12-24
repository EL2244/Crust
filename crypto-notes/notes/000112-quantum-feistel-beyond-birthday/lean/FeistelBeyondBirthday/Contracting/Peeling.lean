import FeistelBeyondBirthday.Contracting.Sequences
import Shared.LinearAlgebra.Binomial

/-! # Almost every key has the peeling property (Lemma 10.1)

Guess in one window, and count the luck in the others. The guess is a sequence of `v` collisions that touches the whole set. Only `q`
plaintexts share an entry, so this leaves `4 n v q` suspects. Each other window needs `v` separate collisions among these few. -/

noncomputable section
namespace FeistelBeyondBirthday.Contracting
open Equiv Finset Function Real

variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] {n r p D v w w' j : ℕ} {second : Bool}
  {key : Fin r → Table G n}

theorem window_le (n : ℕ) (h : w < w') : 2 * n * w + 2 * n ≤ 2 * n * w' := Nat.mul_le_mul_left (2 * n) h

theorem div_eq_of_mem_window (h : j ∈ window n w) : j / (2 * n) = w :=
  Nat.div_eq_of_lt_le (by linarith [(mem_Ico.1 h).1]) (by linarith [(mem_Ico.1 h).2])

/-- The halves of the other windows that face away from window `w`. -/
def farHalves (n p w : ℕ) : Finset ℕ := ((range p).erase w).biUnion fun w' => half n w' (w < w')

theorem outside_of_mem_farHalves (hr : 2 * n * p ≤ r) (hw : w < p) (h : j ∈ farHalves n p w) :
    Outside n r (2 * n * w) (2 * n * w + 2 * n) j := by
  simp only [farHalves, mem_biUnion, mem_erase, mem_range, half, decide_eq_true_eq] at h
  obtain ⟨w', ⟨ne, hw'⟩, h⟩ := h
  have := window_le n hw
  have := window_le n hw'
  have := window_le (w := w) (w' := w') n
  have := window_le (w := w') (w' := w) n
  unfold Outside
  split_ifs at h <;> rw [mem_Ico] at h <;> omega

/-- A collision in such a half uses only the tables of its own window. -/
theorem tablesUsed_subset_window (ne : w' ≠ w) (h : j ∈ half n w' (w < w')) : tablesUsed n (2 * n * w) j ⊆ window n w' := by
  intro j' hj'
  have := window_le (w := w) (w' := w') n
  have := window_le (w := w') (w' := w) n
  simp only [mem_tablesUsed, window, mem_Ico, half, decide_eq_true_eq] at h hj' ⊢
  split_ifs at h <;> rw [mem_Ico] at h <;> omega

/-! ## What there is to guess -/

/-- The plaintexts that share an entry with `x` in round `j`. All are named by their states before window `w`. -/
def sharers (key : Fin r → Table G n) (w j : ℕ) (x : Block G n) : Finset (Block G n) :=
  {y | inputFrom key (2 * n * w) j y = inputFrom key (2 * n * w) j x}

/-- The collisions that occur in one half of window `w`. -/
def occurring (key : Fin r → Table G n) (w : ℕ) (second : Bool) : Finset (Collision (Block G n)) :=
  (half n w second).biUnion fun j => univ.biUnion fun x => (sharers key w j x).image (⟨x, ·, j⟩)

/-- The plaintexts that the collisions in `S` touch in window `w`. -/
def suspects (key : Fin r → Table G n) (w : ℕ) (S : Finset (Collision (Block G n))) : Finset (Block G n) :=
  (window n w).biUnion fun j => S.biUnion fun c => sharers key w j c.x ∪ sharers key w j c.partner

/-- Guess `v` collisions in window `w`, and then `v` collisions among the suspects for each other window. -/
def guesses (key : Fin r → Table G n) (p v w : ℕ) (second : Bool) : Finset (Finset (Collision (Block G n))) :=
  (powersetCard v (occurring key w second)).biUnion fun S =>
    powersetCard ((p - 1) * v) (candidates (suspects key w S) fun _ => farHalves n p w)

/-- The guesses depend only on the tables of window `w`. -/
theorem dependsOn_guesses : DependsOn (fun key : Fin r → Table G n => guesses key p v w second)
    {j | 2 * n * w ≤ j.val ∧ j.val < 2 * n * w + 2 * n} := fun key key' same => by
  have eq (j) (hj : j ∈ window n w) : sharers key w j = sharers key' w j := by
    have := mem_Ico.1 hj
    refine funext fun x => filter_congr fun y _ => ?_
    simp only [inputFrom, input, ← Perm.mul_apply,
      state_mul_inv_congr (i := 2 * n * w) (h := j) (key := key) (key' := key') fun m _ _ => same m ⟨by omega, by omega⟩]
  have h₁ : occurring key w second = occurring key' w second := biUnion_congr rfl fun j hj => by rw [eq j (half_subset _ _ _ hj)]
  have h₂ (S) : suspects key w S = suspects key' w S := biUnion_congr rfl fun j hj => by rw [eq j hj]
  simp only [guesses, h₁, h₂]

local notation "q" => (Fintype.card G : ℝ)

theorem card_guesses_le (key : Fin r → Table G n) (hp : 2 ≤ p) (hw : w < p) (hv : 0 < v) :
    #(guesses key p v w second) ≤ (exp 1 * n * q ^ (n + 2) / v) ^ v * (16 * exp 1 * n ^ 3 * v * q ^ 2) ^ ((p - 1) * v) := by
  have few (j x) : #(sharers key w j x) ≤ Fintype.card G := card_inputFrom_eq_le ..
  have subsets (s : Finset (Collision (Block G n))) (k : ℕ) {m : ℕ} (h : #s ≤ m) : #(powersetCard k s) ≤ (exp 1 * m / k) ^ k := by
    rw [card_powersetCard]
    exact (Nat.choose_le_exp_mul_div_pow _ _).trans (by gcongr)
  have first : #(occurring key w second) ≤ #(half n w second) * (Fintype.card (Block G n) * Fintype.card G) :=
    card_biUnion_le_card_mul _ _ _ fun j _ => card_biUnion_le_card_mul _ _ _ fun x _ => card_image_le.trans (few j x)
  have far : #(farHalves n p w) ≤ (p - 1) * n :=
    (card_biUnion_le_card_mul _ _ n fun _ _ => (card_half ..).le).trans (by simp [hw])
  have others (S) (hS : S ∈ powersetCard v (occurring key w second)) :
      #(powersetCard ((p - 1) * v) (candidates (suspects key w S) fun _ => farHalves n p w)) ≤
        (16 * exp 1 * n ^ 3 * v * q ^ 2) ^ ((p - 1) * v) := by
    have small : #(suspects key w S) ≤ #(window n w) * (#S * (Fintype.card G + Fintype.card G)) :=
      card_biUnion_le_card_mul _ _ _ fun j _ => card_biUnion_le_card_mul _ _ _ fun c _ =>
        (card_union_le _ _).trans (add_le_add (few ..) (few ..))
    refine (subsets _ _ ((card_candidates_le _ fun _ => far).trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul small small)))).trans_eq ?_
    have : ((p - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    simp only [window, Nat.card_Ico, Nat.add_sub_cancel_left, (mem_powersetCard.1 hS).2]
    congr 1
    push_cast
    field_simp
    ring
  refine (Nat.cast_le.2 card_biUnion_le).trans ?_
  rw [Nat.cast_sum]
  refine (sum_le_card_nsmul _ _ _ others).trans ?_
  rw [nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ((subsets _ _ first).trans_eq ?_) (by positivity)
  simp only [card_half, Fintype.card_fun, Fintype.card_fin]
  congr 2
  push_cast
  ring

/-! ## Counting the luck -/

/-- If a set is stuck, one of the guesses is right, and all its equations are independent. -/
theorem Stuck.costs (hr : 2 * n * p ≤ r) (hw : w < p) (stuck : Stuck (inputFrom key (2 * n * w)) n p D v w second) :
    ∃ C ∈ guesses key p v w second, Costs key (2 * n * w) D C (n * ((p - 1) * v)) := by
  obtain ⟨T, S, hT, sequence, touches⟩ := stuck
  have other (w') (h : w' ∈ (range p).erase w) := sequence w' (mem_range.1 (mem_of_mem_erase h)) (w < w')
  have home (w' h c) (hc : c ∈ S w' (w < w')) : c.round / (2 * n) = w' :=
    div_eq_of_mem_window (half_subset _ _ _ ((other w' h).1.round_mem c hc))
  let C := ((range p).erase w).biUnion fun w' => S w' (w < w')
  have card : #C = (p - 1) * v := by
    rw [card_biUnion fun a ha b hb ne => disjoint_left.2 fun c h₁ h₂ => ne ((home a ha c h₁).symm.trans (home b hb c h₂)),
      sum_congr rfl fun w' h => (other w' h).2]
    simp [hw]
  have occurs (c) (hc : c ∈ C) : c.Occurs (inputFrom key (2 * n * w)) T ∧ c.round ∈ farHalves n p w :=
    let ⟨w', h, hc⟩ := mem_biUnion.1 hc
    ⟨(other w' h).1.occurs c hc, mem_biUnion.2 ⟨w', h, (other w' h).1.round_mem c hc⟩⟩
  have suspect : T ⊆ suspects key w (S w second) := fun x hx =>
    let ⟨c, hc, j, hj, h⟩ := touches x hx
    mem_biUnion.2 ⟨j, hj, mem_biUnion.2 ⟨c, hc, by simpa [sharers] using h⟩⟩
  obtain ⟨own, length⟩ := sequence w hw second
  refine ⟨C, mem_biUnion.2 ⟨S w second, mem_powersetCard.2 ⟨fun c hc => ?_, length⟩, mem_powersetCard.2 ⟨fun c hc => ?_, card⟩⟩, ?_⟩
  · exact mem_biUnion.2 ⟨_, own.round_mem c hc, mem_biUnion.2 ⟨c.x, mem_univ _,
      mem_image.2 ⟨c.partner, mem_filter.2 ⟨mem_univ _, (own.occurs c hc).collide⟩, rfl⟩⟩⟩
  · exact mem_candidates.2 ⟨suspect (occurs c hc).1.x_mem, suspect (occurs c hc).1.partner_mem, (occurs c hc).2⟩
  choose! order separate using fun w' h => (other w' h).1.separate
  refine card ▸ costs_of_separate hT (fun c hc => (occurs c hc).1) (fun c hc => outside_of_mem_farHalves hr hw (occurs c hc).2)
    (fun c => order (c.round / (2 * n)) c) fun c hc c' hc' ne le j hj hj' => ?_
  obtain ⟨a, ha, hc⟩ := mem_biUnion.1 hc
  obtain ⟨b, hb, hc'⟩ := mem_biUnion.1 hc'
  replace hj := tablesUsed_subset_window (ne_of_mem_erase ha) ((other a ha).1.round_mem c hc) hj
  replace hj' := tablesUsed_subset_window (ne_of_mem_erase hb) ((other b hb).1.round_mem c' hc') hj'
  obtain rfl : a = b := (div_eq_of_mem_window hj).symm.trans (div_eq_of_mem_window hj')
  have := separate a ha c hc c' hc' ne (by simpa only [home a ha c hc, home a ha c' hc'] using le)
  exact ⟨fun h => this ⟨j, hj, .inl h.symm⟩, fun h => this ⟨j, hj, .inr h.symm⟩⟩

/-- **Lemma 10.1**, with the explicit sum (10.1). -/
theorem pr_not_peels_le {tables : Fin r → Law (Table G n)} (indep : ∀ j, (tables j).KWiseUniform D) (hp : 2 ≤ p)
    (hr : 2 * n * p ≤ r) :
    ((Law.pi tables).pr fun key => ¬Peels (2 * n * p) D key) ≤
      2 * p * ∑ v ∈ Icc 1 D, (exp 1 * n * q ^ (n + 2) / v * (16 * exp 1 * n ^ 3 * v * q ^ 2 / q ^ n) ^ (p - 1)) ^ v := by
  have stuck (key : Fin r → Table G n) (h : ¬Peels (2 * n * p) D key) :
      ∃ v ∈ Icc 1 D, ∃ w ∈ range p, ∃ second, Stuck (input key) n p D v w second := by
    unfold Peels at h
    push Not at h
    obtain ⟨T, hT, hD, collide⟩ := h
    refine exists_stuck (by omega) hT hD fun w hw s x hx => ?_
    have := window_le n hw
    cases s <;> exact collide x hx _ (by omega)
  rw [mul_sum]
  refine (Law.pr_mono _ stuck).trans ((Law.pr_exists_mem_le ..).trans (sum_le_sum fun v hv => ?_))
  have unlikely (w) (hw : w < p) (second) :=
    ((Law.pi tables).pr_mono fun key (h : Stuck (input key) n p D v w second) => (h.rename (state key (2 * n * w))).costs hr hw).trans
      (pr_costs_le indep (guesses · p v w second) dependsOn_guesses
        (fun key C hC c hc =>
          let ⟨_, _, h⟩ := mem_biUnion.1 hC
          outside_of_mem_farHalves hr hw (mem_candidates.1 ((mem_powersetCard.1 h).1 hc)).2.2)
        fun key => card_guesses_le key hp hw (mem_Icc.1 hv).1)
  refine (Law.pr_exists_mem_le_card_mul _ _ fun w hw => Law.pr_exists_le_card_mul_const _ (unlikely w (mem_range.1 hw))).trans_eq ?_
  rw [card_range, Fintype.card_bool, mul_div_assoc, pow_mul q, ← div_pow, pow_mul, ← mul_pow]
  push_cast
  ring

end FeistelBeyondBirthday.Contracting
