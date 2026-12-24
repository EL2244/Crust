import Homomorphic.Paths.Rule
import Shared.Probability.Birthday
import Shared.LinearAlgebra.Numerical

/-! # One step of the search (Step 1 in the proof of Lemma 6.3) -/

noncomputable section
namespace Homomorphic
open Complexity Cryptography Finset Function Real

/-- There are at least `∏ (|Aⱼ| - j)` ways to pick distinct elements of `A₀, A₁, …`. -/
theorem prod_le_card_injective {β : Type} [Fintype β] [DecidableEq β] (A : ℕ → Finset β) (r : ℕ) :
    ∏ j ∈ range r, (#(A j) - j) ≤ #{y : Fin r → β | Injective y ∧ ∀ j : Fin r, y j ∈ A j} := by
  induction r with
  | zero => exact card_pos.2 ⟨default, by simp [Injective]⟩
  | succ r ih =>
    set Y : Finset (Fin r → β) := {y | Injective y ∧ ∀ j : Fin r, y j ∈ A j}
    calc _ ≤ ∑ _y ∈ Y, (#(A r) - r) := by simpa [prod_range_succ] using Nat.mul_le_mul_right _ ih
      _ ≤ ∑ y ∈ Y, #(A r \ univ.image y) := sum_le_sum fun y _ =>
          (Nat.sub_le_sub_left (card_image_le.trans (by simp)) _).trans (le_card_sdiff _ _)
      _ ≤ _ := by
        rw [← card_sigma]
        refine card_le_card_of_injOn (fun p => Fin.snoc p.1 p.2) (fun ⟨y, b⟩ mem => ?_) fun ⟨y, b⟩ _ ⟨y', b'⟩ _ same => ?_
        · obtain ⟨⟨distinct, inside⟩, last, new⟩ : (Injective y ∧ ∀ j : Fin r, y j ∈ A j) ∧ b ∈ A r ∧ ∀ j, y j ≠ b := by
            simpa [Y] using mem
          refine mem_filter.2 ⟨mem_univ _, Fin.snoc_injective_of_injective distinct (not_exists.2 new), fun j => ?_⟩
          cases j using Fin.lastCases <;> simp [inside, last]
        · simpa using same

variable {n k : ℕ}

/-- A lower bound on the probability that a uniform row of weight `k` has distinct positions in given sets. -/
theorem le_pr_positions (A : ℕ → Finset (Fin n)) {r : ℕ} (few : r ≤ k) (fits : k ≤ n) :
    ∏ j ∈ range r, (((#(A j) - j : ℕ) : ℝ) / n) ≤
      (fixedWeight n k).pr fun a => ∃ y : Fin r → Fin n, Injective y ∧ ∀ j : Fin r, y j ∈ A j ∧ a (y j) = 1 := by
  -- The row is the image of the first `k` positions under a uniform permutation.
  let first : Str n := mark (univ.image (Fin.castLE fits))
  have weight : hammingNorm first = k := by simp [first, card_image_of_injective _ (Fin.castLE_injective fits)]
  have row : fixedWeight n k = law fun τ : Equiv.Perm (Fin n) => first ∘ ⇑τ⁻¹ := by
    rw [law_comp law_inv fun τ : Equiv.Perm (Fin n) => first ∘ τ, law_perm_eq_fixedWeight, weight]
  set Y : Finset (Fin r → Fin n) := {y | Injective y ∧ ∀ j : Fin r, y j ∈ A j}
  have pos : (0 : ℝ) < n.descFactorial r := Nat.cast_pos.2 (Nat.descFactorial_pos.2 (few.trans fits))
  calc _ ≤ #Y / (n.descFactorial r : ℝ) := by
        rw [prod_div_distrib, prod_const, card_range]
        exact div_le_div₀ (Nat.cast_nonneg _) (by exact_mod_cast prod_le_card_injective A r) pos
          (by exact_mod_cast Nat.descFactorial_le_pow n r)
    _ = (law fun (τ : Equiv.Perm (Fin n)) j => τ (Fin.castLE (few.trans fits) j)).pr (· ∈ Y) := by
        rw [Law.pr_mem, sum_congr rfl fun y mem =>
          (mass_law_perm_comp (Fin.castLE_injective _) y).trans (ite_eq_left (mem_filter.1 mem).2.1)]
        simp [div_eq_mul_inv, Y]
    _ ≤ _ := by
        rw [row, pr_law, pr_law]
        refine Law.pr_mono _ fun τ mem => ⟨_, (mem_filter.1 mem).2.1, fun j => ⟨(mem_filter.1 mem).2.2 j, ?_⟩⟩
        exact (mark_apply _ _).trans (ite_eq_left (mem_image.2 ⟨j.castLE few, mem_univ _, by simp⟩))

/-- The probability that a uniform row leads from `F` to `E`. -/
theorem le_pr_links (F P E : Finset (Fin n)) {h : ℕ} (few : h + 2 ≤ k) (fits : k ≤ n) {f x z : ℝ} (hx : 0 ≤ x) (hz : 0 ≤ z)
    (entry : f ≤ #F) (inside : x * n + k ≤ #P) (exit : z * n + k ≤ #E) :
    f / n * z * x ^ h ≤ (fixedWeight n k).pr fun a => ∃ q ∈ F, ∃ q' ∈ E, Links P h a q q' := by
  have pos : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
  have factor {c j : ℕ} {x : ℝ} (hx : 0 ≤ x) (le : j ≤ k) (large : x * n + k ≤ c) : x ≤ ((c - j : ℕ) : ℝ) / n := by
    have le' : (j : ℝ) ≤ k := Nat.cast_le.2 le
    rw [le_div_iff₀ pos, Nat.cast_sub (Nat.cast_le.1 (by linarith [mul_nonneg hx pos.le] : (j : ℝ) ≤ c))]
    linarith
  refine le_trans ?_ ((le_pr_positions (fun | 0 => F | 1 => E | _ + 2 => P) few fits).trans (Law.pr_mono _ ?_))
  · rw [prod_range_succ', prod_range_succ']
    have others : x ^ h ≤ ∏ j ∈ range h, (((#P - (j + 2) : ℕ) : ℝ) / n) :=
      le_of_eq_of_le (by simp) (prod_le_prod₀ (f := fun _ => x) (fun _ _ => hx) fun j mem =>
        factor hx (by have := mem_range.1 mem; omega) inside)
    calc _ = x ^ h * z * (f / n) := by ring
      _ ≤ x ^ h * z * (#F / n) := by gcongr
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul others (factor hz (by omega) exit) hz ((pow_nonneg hx _).trans others))
          (div_nonneg (Nat.cast_nonneg _) pos.le)
  · rintro a ⟨y, distinct, hy⟩
    refine ⟨y ⟨0, by omega⟩, (hy ⟨0, _⟩).1, y ⟨1, by omega⟩, (hy ⟨1, _⟩).1, distinct.ne (Fin.ne_of_val_ne zero_ne_one), (hy _).2,
      (hy _).2, ?_⟩
    refine (card_fin h).ge.trans (card_le_card_of_injOn (fun j => y j.succ.succ) (fun j _ => ?_) fun i _ j _ same => ?_)
    · exact mem_filter.2 ⟨(hy j.succ.succ).1, distinct.ne (Fin.ne_of_val_ne (by simp)), distinct.ne (Fin.ne_of_val_ne (by simp)),
        (hy _).2⟩
    · simpa using distinct same

/-- Suppose that, while fewer than `f` exits have been found, each sample brings a new one with probability at least `p`. Then
`m` samples are unlikely to bring fewer than `f`, if `f ≤ m p / 2`. -/
theorem pr_few_exits_le {α β : Type} [DecidableEq β] (μ : Law α) (exits : α → Finset β) (m : ℕ) {f p : ℝ} (nonneg : 0 ≤ f)
    (new : ∀ S : Finset β, #S < f → p ≤ μ.pr fun a => ¬exits a ⊆ S) (enough : f ≤ m * p / 2) :
    ((μ.iid (Fin m)).pr fun x => #(univ.biUnion fun j => exits (x j)) < f) ≤ exp (-(m * p / 8)) := by
  have pos := log_two_pos
  -- Each new exit halves the bound.
  suffices from_any : ∀ S : Finset β, ((μ.iid (Fin m)).pr fun x => #(S ∪ univ.biUnion fun j => exits (x j)) < f) ≤
      exp ((f - #S) * log 2 - m * p / 2) by
    refine le_trans (by simpa using from_any ∅) (exp_le_exp.2 (show f * log 2 - m * p / 2 ≤ _ from ?_))
    nlinarith [log_two_lt_d9]
  clear enough
  have full (m : ℕ) (S : Finset β) (le : f ≤ #S) : ((μ.iid (Fin m)).pr fun x => #(S ∪ univ.biUnion fun j => exits (x j)) < f) = 0 :=
    Law.pr_eq_zero _ fun x => not_lt.2 (le.trans (Nat.cast_le.2 (card_le_card subset_union_left)))
  induction m with (intro S; rcases le_or_gt f #S with le | lt; exact (full _ S le).trans_le (exp_pos _).le)
  | zero => exact (Law.pr_le_one _ _).trans (one_le_exp (by simpa using mul_nonneg (sub_nonneg.2 lt.le) pos.le))
  | succ m ih =>
    set B := exp ((f - #S) * log 2 - m * p / 2) with hB
    calc _ ≤ μ.ex fun a => if ¬exits a ⊆ S then B / 2 else B := by
          rw [Law.iid, Law.pi_finCons, Law.pr_bind]
          refine Law.ex_mono _ fun a => ?_
          rw [Law.pr_map]
          refine le_trans (Law.pr_congr _ fun x => ?_).le ((ih (S ∪ exits a)).trans ?_)
          · rw [show S ∪ (univ.biUnion fun j => exits ((Fin.cons a x : Fin (m + 1) → α) j)) =
              S ∪ exits a ∪ univ.biUnion fun j => exits (x j) by ext; simp [Fin.exists_fin_succ]]
          · split_ifs with old
            · rw [union_eq_left.2 old]
            · have more : (#S : ℝ) + 1 ≤ #(S ∪ exits a) := by
                exact_mod_cast card_lt_card ⟨subset_union_left, fun h => old (subset_union_right.trans h)⟩
              rw [show B / 2 = exp ((f - #S) * log 2 - m * p / 2 - log 2) by rw [exp_sub _ (log 2), exp_log two_pos]]
              exact exp_le_exp.2 (by nlinarith)
      _ ≤ B * (-(p / 2) + 1) := by rw [Law.ex_ite]; nlinarith [new S lt, show 0 < B from exp_pos _]
      _ ≤ B * exp (-(p / 2)) := mul_le_mul_of_nonneg_left (add_one_le_exp _) (exp_pos _).le
      _ = _ := by rw [hB, ← exp_add]; push_cast; ring_nf

variable {m m' h : ℕ} {P : Finset (Fin n)} {index : Fin m' → Fin m} {F : Frontier n m} {f x : ℝ}

/-- The set `Fᵢ` of the positions that the search has reached. -/
def reached (F : Frontier n m) : Finset (Fin n) := {q | (F q).isSome}

theorem mem_reached_advance {group : Fin m' → Str n} {q' : Fin n} :
    q' ∈ reached (advance P h index group F) ↔ ∃ j, ∃ q ∈ reached F, Links P h (group j) q q' := by
  simp only [reached, mem_filter]
  simp [advance, apply_ite Option.isSome, and_comm]

/-- **Inequality (6.1).** A step multiplies the size of the frontier by a quarter of `Dᵢ = (m' / n) x ^ h`, up to the size `n / 4`. -/
theorem pr_advance_small_le (few : h + 2 ≤ k) (large : 4 * k ≤ n) (hx : 0 ≤ x) (inside : x * n + k ≤ #P) (entry : f ≤ #(reached F))
    {f' : ℝ} (nonneg : 0 ≤ f') (cap : f' ≤ n / 4) (growth : f' ≤ m' / n * x ^ h * f / 4) :
    (((fixedWeight n k).iid (Fin m')).pr fun group => #(reached (advance P h index group F)) < f') ≤
      exp (-(m' / n * x ^ h * f / 16)) := by
  classical
  let exits (a : Str n) : Finset (Fin n) := {q' | ∃ q ∈ reached F, Links P h a q q'}
  have same (group : Fin m' → Str n) : reached (advance P h index group F) = univ.biUnion fun j => exits (group j) := by
    ext; simp [mem_reached_advance, exits]
  simp only [same]
  refine (pr_few_exits_le _ exits m' (p := f / n * (1 / 2) * x ^ h) nonneg (fun S small => ?_) (growth.trans_eq (by ring))).trans_eq
    (by ring_nf)
  have room : 1 / 2 * (n : ℝ) + k ≤ #Sᶜ := by
    have total : (#S : ℝ) + #Sᶜ = n := by exact_mod_cast (card_add_card_compl S).trans (Fintype.card_fin n)
    have : 4 * (k : ℝ) ≤ n := by exact_mod_cast large
    linarith
  exact (le_pr_links _ P Sᶜ few (by omega) hx (by norm_num) entry inside room).trans <| Law.pr_mono _
    fun a ⟨q, hq, q', hq', links⟩ old => mem_compl.1 hq' (old (mem_filter.2 ⟨mem_univ _, q, hq, links⟩))

/-- The last step probably reaches the set `E` in which the path has to end. -/
theorem pr_advance_misses_le (few : h + 2 ≤ k) (fits : k ≤ n) (hx : 0 ≤ x) (inside : x * n + k ≤ #P) (entry : f ≤ #(reached F))
    {E : Finset (Fin n)} (exit : x * n + k ≤ #E) :
    (((fixedWeight n k).iid (Fin m')).pr fun group => ¬∃ q' ∈ E, q' ∈ reached (advance P h index group F)) ≤
      exp (-(m' / n * x ^ h * f * x)) :=
  calc _ ≤ ((fixedWeight n k).iid (Fin m')).pr fun group => ∀ j, ¬∃ q ∈ reached F, ∃ q' ∈ E, Links P h (group j) q q' :=
        Law.pr_mono _ fun _ miss j ⟨q, hq, q', hq', links⟩ => miss ⟨q', hq', mem_reached_advance.2 ⟨j, q, hq, links⟩⟩
    _ ≤ exp (-(m' * (f / n * x * x ^ h))) := by
        rw [Law.pr_iid_forall _ fun a => ¬∃ q ∈ reached F, ∃ q' ∈ E, Links P h a q q', Law.pr_not, Fintype.card_fin]
        exact (one_sub_pow_le_exp_neg_mul (Law.pr_le_one _ _) _).trans <| exp_le_exp.2 <| neg_le_neg <|
          mul_le_mul_of_nonneg_left (le_pr_links _ P E few fits hx hx entry inside exit) (Nat.cast_nonneg _)
    _ = _ := by ring_nf

end Homomorphic
