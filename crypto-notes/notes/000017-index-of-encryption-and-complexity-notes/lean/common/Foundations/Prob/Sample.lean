import Foundations.Prob.Hoeffding
import Foundations.Prob.Part

/-! Lower bounds on the joint probability of independent events, and samples in which many events occur often. -/

noncomputable section

namespace Pke

open Finset

/-- For a uniform pair, an event on the first component is independent of an event on the second. -/
theorem pr_unif_and {Ξ Ω : Type} [Finite Ξ] [Nonempty Ξ] [Finite Ω] [Nonempty Ω] (E : Ξ → Prop) (E' : Ω → Prop) :
    ((unif (Ξ × Ω)).pr fun p => E p.1 ∧ E' p.2) = (unif Ξ).pr E * (unif Ω).pr E' := by
  classical
  rw [Law.pr_eq _ E, Law.pr_eq _ E', ← Law.ex_prod_mul, Law.pr_eq, ← law_id (Ω := Ξ), ← law_id (Ω := Ω), ← law_pair]
  simp only [ite_zero_mul_ite_zero, mul_one]
  rfl

theorem mul_le_pr_unif_and {Ξ Ω : Type} [Finite Ξ] [Nonempty Ξ] [Finite Ω] [Nonempty Ω] {E : Ξ → Prop} {E' : Ω → Prop}
    {p p' : ℝ} (h : p ≤ (unif Ξ).pr E) (h' : p' ≤ (unif Ω).pr E') (h0 : 0 ≤ p') :
    p * p' ≤ (unif (Ξ × Ω)).pr fun ω => E ω.1 ∧ E' ω.2 :=
  (mul_le_mul h h' h0 (Law.pr_nonneg ..)).trans_eq (pr_unif_and E E').symm

/-- Given at most `k` independent events, each of probability at least `δ`, the probability that all hold is
at least `δ ^ k`. -/
theorem pow_le_pr_forall_mem {ι : Type} [Finite ι] {Ω : ι → Type} [∀ i, Finite (Ω i)] [∀ i, Nonempty (Ω i)]
    {E : ∀ i, Ω i → Prop} {W : Finset ι} {k : ℕ} {δ : ℝ} (hW : #W ≤ k) (h0 : 0 ≤ δ) (h1 : δ ≤ 1)
    (h : ∀ i ∈ W, δ ≤ (unif (Ω i)).pr (E i)) : δ ^ k ≤ (unif (∀ i, Ω i)).pr fun ω => ∀ i ∈ W, E i (ω i) := by
  classical
  have := Fintype.ofFinite ι
  calc δ ^ k ≤ ∏ _i ∈ W, δ := (pow_le_pow_of_le_one h0 h1 hW).trans_eq (prod_const δ).symm
    _ ≤ ∏ i ∈ W, (unif (Ω i)).pr (E i) := prod_le_prod₀ (fun _ _ => h0) h
    _ = ∏ i, (unif (Ω i)).ex fun a => if i ∈ W → E i a then 1 else 0 := by
        rw [← Fintype.prod_ite_mem]
        refine prod_congr rfl fun i _ => ?_
        by_cases hi : i ∈ W <;> simp [hi, Law.pr_eq]
    _ = _ := by simp only [← ex_unif_prod, Fintype.prod_boole, Law.pr_eq]

/-- With probability at least `m ^ (-k)`, a uniform map into a set of at most `m` elements coincides with a
fixed map on the points named by `L`, of which there are at most `k`. -/
theorem pow_le_pr_agree {ι A β : Type} [Finite ι] [Fintype A] [Nonempty A] {L : Finset β} {k m : ℕ} (hL : #L ≤ k)
    (hm : Fintype.card A ≤ m) (point : β → Option ι) (f₀ : ι → A) :
    (1 / m : ℝ) ^ k ≤ (unif (ι → A)).pr fun f => ∀ l ∈ L, ∀ i, point l = some i → f i = f₀ i := by
  classical
  have pos : (1 : ℝ) ≤ Fintype.card A := Nat.one_le_cast.2 Fintype.card_pos
  have le : (Fintype.card A : ℝ) ≤ m := Nat.cast_le.2 hm
  refine (pow_le_pr_forall_mem (W := (L.image point).eraseNone) (E := fun i a => a = f₀ i)
    ((card_eraseNone_le _).trans (card_image_le.trans hL)) (by positivity)
    (div_le_one_of_le₀ (pos.trans le) (by positivity)) fun i _ => ?_).trans
    (Law.pr_mono _ fun f hf l hl i e => hf i (mem_eraseNone.2 (mem_image.2 ⟨l, hl, e⟩)))
  rw [pr_unif_eq]
  gcongr

open Classical in
/-- Take at most `2 ^ T` events `E j`, of probability at least `p j`, and large sets `S j` of positions. For at
least half of the samples `ω`, every `E j` holds at `w` or more positions of `S j`. -/
theorem rare_exists_card_lt {X Ω σ : Type} [Finite X] [Finite Ω] [Nonempty Ω] {s : Finset σ} {T w : ℕ}
    (hs : #s ≤ 2 ^ T) (S : σ → Finset X) (E : σ → Ω → Prop) {p : σ → ℝ} (h0 : ∀ j ∈ s, 0 ≤ p j)
    (hp : ∀ j ∈ s, p j ≤ (unif Ω).pr (E j)) (big : ∀ j ∈ s, (8 * (T + w + 2) : ℝ) ≤ #(S j) * p j ^ 2) :
    Rare 1 fun ω : X → Ω => ∃ j ∈ s, #{x ∈ S j | E j (ω x)} < w := by
  have rare (j) (hj : j ∈ s) : Rare (1 + T) fun ω : X → Ω => #{x ∈ S j | E j (ω x)} < w := by
    have big := big j hj
    have h0 := h0 j hj
    have h1 : p j ≤ 1 := (hp j hj).trans (Law.pr_le_one ..)
    have hT : (0 : ℝ) ≤ T := T.cast_nonneg
    have hw : (0 : ℝ) ≤ w := w.cast_nonneg
    have hS : (0 : ℝ) ≤ #(S j) := Nat.cast_nonneg _
    have : Nonempty (S j) := (S j).eq_empty_or_nonempty.elim (fun e => by simp [e] at big; linarith) (·.to_subtype)
    have tail := rare_sum_add_lt (ι := S j) (N := fun a => if E j a then 1 else 0) (a := #(S j) * p j / 2)
      (T := 1 + T) one_pos (fun _ => by positivity) (fun _ => by split_ifs <;> norm_num) (hp j hj) (by positivity)
      (by
        rw [Fintype.card_coe]
        push_cast
        nlinarith [mul_le_mul_of_nonneg_left big hS, mul_nonneg hS hw])
    rw [Rare, ← law_restrict (e := ((↑) : S j → X)) Subtype.val_injective] at tail
    refine Rare.mono (P := _) tail fun ω hω => ?_
    have lt : (#{x ∈ S j | E j (ω x)} : ℝ) < w := Nat.cast_lt.2 hω
    beta_reduce
    rw [sum_coe_sort (S j) fun x => if E j (ω x) then (1 : ℝ) else 0, sum_boole, Fintype.card_coe]
    nlinarith [mul_nonneg (mul_nonneg hS h0) (sub_nonneg.2 h1)]
  exact Rare.exists_mem s hs rare

open Classical in
/-- Some sample has every event holding at `w` or more positions of its set. -/
theorem exists_forall_le_card {X Ω σ : Type} [Finite X] [Finite Ω] [Nonempty Ω] {s : Finset σ} {T w : ℕ}
    (hs : #s ≤ 2 ^ T) (S : σ → Finset X) (E : σ → Ω → Prop) {p : σ → ℝ} (h0 : ∀ j ∈ s, 0 ≤ p j)
    (hp : ∀ j ∈ s, p j ≤ (unif Ω).pr (E j)) (big : ∀ j ∈ s, (8 * (T + w + 2) : ℝ) ≤ #(S j) * p j ^ 2) :
    ∃ ω : X → Ω, ∀ j ∈ s, w ≤ #{x ∈ S j | E j (ω x)} := by
  simpa using exists_not_of_rare (rare_exists_card_lt hs S E h0 hp big)

end Pke
