import CollisionNP.Tickets
import CollisionNP.ArthurMerlin
import Shared.Probability.Concentration.Chebyshev

/-!
# Merlin can prove that a set is large (Lemma 7.2)

The paper quotes the protocol of Goldwasser and Sipser. It is proved here with the paper's own lottery. To show that a set
has `c` members, Merlin sends a tuple of `t` members that survives with the weight `1 / c ^ t`. If the claim is true,
about one such tuple survives. If the set is slightly smaller, there are far fewer tuples, and probably none survives.
-/

noncomputable section

namespace CollisionNP

open Complexity Finset

/-! ## Whether anything survives -/

namespace IsLottery

variable {Z : Type} {H : Law (Z → ℚ)} {A : Set Z} {δ p : ℝ} {S : Finset Z}

/-- Where few survivors are expected, there is probably none. -/
theorem pr_survivor_le (h : IsLottery H A δ) (nonneg : 0 ≤ p) : (H.pr fun g => ∃ z ∈ S, g z ≤ p) ≤ #S * p :=
  H.pr_exists_mem_le_card_mul S fun z _ => h.pr_le z p nonneg

/-- Where half a survivor is expected there often is one, by the second moment. -/
theorem le_pr_survivor (h : IsLottery H A δ) (inside : ∀ z ∈ S, z ∈ A) (le : p ≤ 1) (many : 1 / 2 ≤ #S * (p - δ)) :
    1 / 3 ≤ H.pr fun g => ∃ z ∈ S, g z ≤ p := by
  classical
  let survives (z : Z) (g : Z → ℚ) : ℝ := if g z ≤ p then 1 else 0
  let X (g : Z → ℚ) : ℝ := ∑ z ∈ S, survives z g
  have one (z : Z) : H.ex (survives z) = H.pr fun g => g z ≤ p := (H.pr_eq _).symm
  have mean : 1 / 2 ≤ H.ex X := by
    refine many.trans (le_of_le_of_eq ?_ (H.ex_sum S survives).symm)
    simpa only [sum_const, nsmul_eq_mul, one] using sum_le_sum (s := S) fun z _ => h.le_pr z p le
  have variance : H.variance X ≤ H.ex X := by
    rw [H.variance_sum_of_uncorrelated S survives fun z hz z' hz' ne => ?_, H.ex_sum S survives]
    · exact sum_le_sum fun z _ => Law.variance_le_ex _ _ fun g => by unfold survives; split_ifs <;> norm_num
    rw [one, one, ← h.indep z (inside z hz) z' (inside z' hz') ne, Law.pr_eq]
    exact H.ex_congr fun g => by unfold survives; split_ifs <;> simp_all
  rw [Law.variance_eq] at variance
  have pos : 0 < H.ex fun g => X g ^ 2 := by nlinarith [H.variance_nonneg X, H.variance_eq X]
  calc 1 / 3 ≤ H.ex X ^ 2 / H.ex fun g => X g ^ 2 := (le_div_iff₀ pos).2 (by nlinarith)
    _ ≤ H.pr (X · ≠ 0) := H.second_moment X
    _ ≤ _ := H.pr_mono fun g some => (exists_ne_zero_of_sum_ne_zero some).imp fun z hz => ⟨hz.1, (ite_ne_right_iff.1 hz.2).1⟩

end IsLottery

/-! ## The protocol of Goldwasser and Sipser -/

section
variable {U : Type} {S : Finset U} {c t J ℓ b : ℕ}

/-- The tuples of `t` members of `S`. -/
def tuples (S : Finset U) (t : ℕ) : Finset (Fin t → U) := Fintype.piFinset fun _ => S

@[simp] theorem card_tuples : #(tuples S t) = #S ^ t := Fintype.card_piFinset_const S t

variable [Coded U]

/-- Some tuple of `t` members of `S` survives with the weight `1 / c ^ t`. -/
def TupleSurvives (S : Finset U) (c t : ℕ) (key : Key ℓ b) : Prop := ∃ u ∈ tuples S t, ticket key u ≤ 1 / (c ^ t : ℕ)

theorem pr_tupleSurvives : (unif (Key ℓ b)).pr (TupleSurvives S c t) =
    (law fun (key : Key ℓ b) (u : Fin t → U) => ticket key u).pr fun g => ∃ u ∈ tuples S t, g u ≤ 1 / (c : ℝ) ^ t :=
  Law.pr_congr (unif (Key ℓ b)) fun key => exists_congr fun u => and_congr_right fun _ => by
    rw [← Rat.cast_le (K := ℝ)]
    simp

theorem tupleSurvives_complete (short : ∀ u : Fin t → U, codeLength u ≤ ℓ) (fine : 2 * c ^ t ≤ 2 ^ b) (pos : 0 < c)
    (large : c ≤ #S) : 1 / 3 ≤ (unif (Key ℓ b)).pr (TupleSurvives S c t) := by
  have one : (1 : ℝ) ≤ c ^ t := by exact_mod_cast Nat.one_le_pow t c pos
  have rounding : (1 : ℝ) / 2 ^ b ≤ 1 / (2 * c ^ t) := one_div_le_one_div_of_le (by positivity) (by exact_mod_cast fine)
  have half : (1 : ℝ) / c ^ t = 2 * (1 / (2 * c ^ t)) := by field_simp
  rw [pr_tupleSurvives]
  refine (isLottery_ticket _ ℓ b).le_pr_survivor (fun u _ => short u) ((div_le_one (by positivity)).2 one) ?_
  calc (1 : ℝ) / 2 = c ^ t * (1 / (2 * c ^ t)) := by field_simp
    _ ≤ _ := mul_le_mul (by rw [card_tuples]; exact_mod_cast Nat.pow_le_pow_left large t) (by linarith) (by positivity)
      (Nat.cast_nonneg _)

theorem tupleSurvives_sound (small : (J + 1) * #S < J * c) : (unif (Key ℓ b)).pr (TupleSurvives S c (5 * J)) ≤ 1 / 6 := by
  have hJ : 0 < J := Nat.pos_of_mul_pos_right (Nat.zero_lt_of_lt small)
  have hc : 0 < c := Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt small)
  rw [pr_tupleSurvives]
  refine ((isLottery_ticket _ ℓ b).pr_survivor_le (by positivity)).trans ?_
  rw [card_tuples, Nat.cast_pow]
  generalize #S = s at small
  have ratio : (1 + 1 / J : ℝ) * s ≤ c := by
    field_simp
    exact_mod_cast small.le
  have bernoulli : 6 ≤ (1 + 1 / J : ℝ) ^ (5 * J) :=
    le_trans (by push_cast; field_simp; norm_num)
      (one_add_mul_le_pow (le_trans (by norm_num) (by positivity : (0 : ℝ) ≤ _)) _)
  have power := pow_le_pow_left₀ (by positivity) ratio (5 * J)
  rw [mul_pow] at power
  rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith [mul_le_mul_of_nonneg_right bernoulli (by positivity : (0 : ℝ) ≤ s ^ (5 * J))]

end

variable {α : Type} {e : α → Tree} {β : α → Type} [∀ a, Coded (β a)] {S : ∀ a, Finset (β a)} {c J t : α → ℕ}

theorem Provable.mem_tuples (mem : Provable (ext e β) fun x => x.2 ∈ S x.1) (ht : PTime e t) :
    Provable (ext e fun a => Fin (t a) → β a) fun x => x.2 ∈ tuples (S x.1) (t x.1) :=
  Provable.congr (p := fun x => ∀ i, x.2 i ∈ S x.1) (by polytime) fun _ => Fintype.mem_piFinset

/-- **Goldwasser and Sipser.** If membership in `S` has proofs, then Merlin can prove that `S` has `c` members, and he cannot
overstate its size by a factor of `1 + 1 / J`. The number `c` is in binary. -/
theorem goldwasser_sipser (mem : Provable (ext e β) fun x => x.2 ∈ S x.1) (short : Bounded e β) (hβ : Recognized e β)
    (hc : BTime e c) (hJ : PTime e J) : AMProvable e (fun a => c a ≤ #(S a)) fun a => (J a + 1) * #(S a) < J a * c a := by
  have ht : PTime e fun a => 5 * J a := by ptime
  obtain ⟨ℓ, hℓ, fits⟩ := exists_padding (show Bounded e fun a => Fin (5 * J a) → β a by ptime)
  obtain ⟨b, hb, fine⟩ := (show BTime e fun a => 2 * c a ^ (5 * J a) by polytime).exists_length
  replace mem := mem.mem_tuples ht
  refine .of_gap (μ := fun a => unif (Key (ℓ a) (b a))) (q := fun a key => c a ≠ 0 → TupleSurvives (S a) (c a) (5 * J a) key)
    (.unif (.prod (.matrix (.fin hb) (.fin hℓ)) (.cube hb))) (by unfold TupleSurvives; polytime) (.const 1) (.const 6)
    (fun _ => by decide) (fun a large => ?_) fun a small => ?_
  · obtain zero | pos := (c a).eq_zero_or_pos
    · norm_num [zero]
    · exact le_trans (by norm_num)
        ((tupleSurvives_complete (fits a) (fine a).le pos large).trans (Law.pr_mono _ fun _ h _ => h))
  · have pos : c a ≠ 0 := fun zero => by simp [zero] at small
    exact (Law.pr_mono _ fun _ h => h pos).trans ((tupleSurvives_sound small).trans (by norm_num))

/-! ## Sums -/

/-- If Merlin can prove the lower bounds `1, …, f` and none above `F`, then he can prove between `f` and `F` bounds. -/
theorem card_claims {b f : ℕ} {F : ℝ} (q : Str b → Prop) [DecidablePred q] (fits : f ≤ 2 ^ b) (nonneg : 0 ≤ F)
    (complete : ∀ v, num v + 1 ≤ f → q v) (sound : ∀ v, q v → ¬F < (num v + 1 : ℕ)) : f ≤ #{v | q v} ∧ #{v | q v} ≤ F := by
  constructor
  · rw [← min_eq_right fits, ← card_num_lt]
    exact card_le_card fun v hv => mem_filter.2 ⟨mem_univ v, complete v (mem_filter.1 hv).2⟩
  · refine le_trans (Nat.cast_le.2 (le_trans ?_ (min_le_right (2 ^ b) _))) (Nat.floor_le nonneg)
    rw [← card_num_lt]
    exact card_le_card fun v hv => mem_filter.2 ⟨mem_univ v, Nat.le_floor (not_lt.1 (sound v (mem_filter.1 hv).2))⟩

/-- **Lemma 7.2.** Suppose that for each of exponentially many terms Merlin can prove the lower bound `f`, and none above
`F`. Then he can prove the lower bound `∑ f` on their sum, and none above `(1 + 1 / J) ∑ F`. -/
theorem AMProvable.sum [∀ a, Fintype (β a)] {f : ∀ a, β a → ℕ} {F : ∀ a, β a → ℝ} {M : α → ℕ}
    (h : AMProvable (ext (ext e β) fun _ => Binary ℕ) (fun x => x.2.val ≤ f x.1.1 x.1.2) fun x => F x.1.1 x.1.2 < x.2.val)
    (short : Bounded e β) (hβ : Recognized e β) (hM : BTime e M) (le : ∀ a u, f a u ≤ M a) (nonneg : ∀ a u, 0 ≤ F a u)
    (hc : BTime e c) (hJ : PTime e J) :
    AMProvable e (fun a => c a ≤ ∑ u, f a u) fun a => (J a + 1) * ∑ u, F a u < J a * c a := by
  classical
  obtain ⟨b, hb, fits⟩ := hM.exists_length
  have pairs : Bounded e fun a => β a × Str (b a) := by ptime
  have read : Recognized e fun a => β a × Str (b a) := by ptime
  have claim : BTime (ext e fun a => β a × Str (b a)) fun x => num x.2.2 + 1 := by polytime
  obtain ⟨W, q, hq, complete, sound⟩ := AMProvable.setup (yes := fun a (x : β a × Str (b a)) => num x.2 + 1 ≤ f a x.1)
    (no := fun a x => F a x.1 < (num x.2 + 1 : ℕ))
    (h.pull (fun x : Σ a, β a × Str (b a) => ⟨⟨x.1, x.2.1⟩, ⟨num x.2.2 + 1⟩⟩)
      ((ptree_ext.node PTime.var.fst).node claim)) pairs
  have count (s : W.State) : #{x | q s x} = ∑ u, #{v | q s (u, v)} := by
    simp only [card_filter, Fintype.sum_prod_type]
  have each (s u) := card_claims (fun v => q s (u, v)) ((le _ u).trans (fits _).le) (nonneg _ u)
    (fun v => complete s (u, v)) fun v => sound s (u, v)
  refine W.descends <| (goldwasser_sipser (S := fun s => {x | q s x}) (hq.congr fun _ => by simp) (pairs.pull _ W.reads)
    (read.pull _ W.reads) (hc.pull _ W.reads) (hJ.pull _ W.reads)).mono (fun s large => ?_) fun s small => ?_
  · exact large.trans ((sum_le_sum fun u _ => (each s u).1).trans (count s).ge)
  · have : (#{x | q s x} : ℝ) ≤ ∑ u, F (W.input s) u := by
      rw [count, Nat.cast_sum]
      exact sum_le_sum fun u _ => (each s u).2
    exact_mod_cast (mul_le_mul_of_nonneg_left this (by positivity)).trans_lt small

/-- **Lemma 7.2**, for small terms with a lower certificate. -/
theorem LowerCertified.amProvable_sum [∀ a, Fintype (β a)] {K : ∀ a, β a → ℕ} {M : α → ℕ}
    (h : LowerCertified (ext e β) fun x => K x.1 x.2) (short : Bounded e β) (hβ : Recognized e β) (hM : PTime e M)
    (le : ∀ a u, K a u ≤ M a) (hc : BTime e c) (hJ : PTime e J) :
    AMProvable e (fun a => c a ≤ ∑ u, K a u) fun a => (J a + 1) * ∑ u, K a u < J a * c a := by
  have term : Provable (ext (ext e β) fun _ => Binary ℕ) fun x => x.2.val ≤ K x.1.1 x.1.2 :=
    (h.le _ ptree_ext (.minBinary (BTime.val .var) hM.succ.weaken.weaken)).congr fun x => by
      have := le x.1.1 x.1.2
      omega
  exact (AMProvable.sum (F := fun a u => K a u) (term.amProvable.mono (fun _ => id) fun _ h => not_le.2 (Nat.cast_lt.1 h))
    short hβ hM.btime le (fun _ _ => Nat.cast_nonneg _) hc hJ).mono (fun _ => id) fun _ h => by exact_mod_cast h

end CollisionNP
