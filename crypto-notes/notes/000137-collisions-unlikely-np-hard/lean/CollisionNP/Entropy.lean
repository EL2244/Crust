import CollisionNP.Bounds

/-!
# Entropy supplies the upper bound (Lemma 10.1)

Merlin cannot prove that a given fiber is small, but he can prove that the fibers are small on average. If `N y` is the
size of the fiber over `y`, and `μ` is the mean of `log N (f x)`, then

  `∑ y, φ (N y) = 2 ^ n * (n + 2 - μ)`,  where  `φ N = N * (n + 2 - log N)`.

Thanks to the added `2`, the function `φ` is increasing. So lower bounds on the fibers give lower bounds on the terms,
Lemma 7.2 adds them up, and the result is an upper bound on `μ`.
-/

noncomputable section

namespace CollisionNP

open Complexity Finset

namespace Entropy

/-- What a fiber of size `N` contributes to the sum. -/
def φ (n N : ℕ) : ℝ := N * (n + 2 - Real.logb 2 N)

/-- An integer that Arthur can compute, just below `J * φ n N`. -/
def ψ (n J N : ℕ) : ℕ := N * (J * (n + 2) - Nat.clog 2 (N ^ J))

section
variable {n m J M N : ℕ}

theorem logb_le (h : N ≤ 2 ^ n) : Real.logb 2 N ≤ n := by
  obtain rfl | pos := N.eq_zero_or_pos
  · simp
  · exact (Real.logb_le_iff_le_pow one_lt_two (Nat.cast_pos.2 pos)).2 (by exact_mod_cast h)

theorem φ_nonneg (h : N ≤ 2 ^ n) : 0 ≤ φ n N := mul_nonneg (Nat.cast_nonneg N) (by linarith [logb_le h])

/-- `φ` is increasing, because `log e < 2`. -/
theorem φ_mono (le : M ≤ N) (h : N ≤ 2 ^ n) : φ n M ≤ φ n N := by
  obtain rfl | pos := M.eq_zero_or_pos
  · simpa [φ] using φ_nonneg h
  have hM : (0 : ℝ) < M := Nat.cast_pos.2 pos
  replace le : (M : ℝ) ≤ N := Nat.cast_le.2 le
  have slope : Real.logb 2 (N / M) ≤ 2 * (N / M - 1) := by
    have := mul_le_mul_of_nonneg_left Real.half_lt_log_two.le (Real.logb_nonneg one_lt_two ((one_le_div hM).2 le))
    rw [Real.logb_mul_log one_lt_two] at this
    linarith [Real.log_le_sub_one_of_pos (div_pos (hM.trans_le le) hM)]
  rw [Real.logb_div (hM.trans_le le).ne' hM.ne', div_sub_one hM.ne', ← mul_div_assoc, le_div_iff₀ hM] at slope
  unfold φ
  linarith [mul_nonneg (sub_nonneg.2 le) (sub_nonneg.2 (logb_le h))]

/-- To overstate a fiber by a factor `1 + 1 / J` overstates `φ` by no more, because `φ N / N` is decreasing. -/
theorem φ_le_of_overstated (le : J * M ≤ (J + 1) * N) (h : N ≤ 2 ^ n) : J * φ n M ≤ (J + 1) * φ n N := by
  obtain honest | overstated := le_or_gt M N
  · linarith [mul_le_mul_of_nonneg_left (φ_mono honest h) (J.cast_nonneg (α := ℝ)), φ_nonneg h]
  obtain rfl | pos := N.eq_zero_or_pos
  · obtain rfl : J = 0 := by simpa [overstated.ne'] using le
    simp [φ]
  have logs := Real.logb_two_le_logb_two (Nat.cast_pos.2 pos) (Nat.cast_le.2 overstated.le)
  simp only [φ, ← mul_assoc]
  calc _ ≤ J * M * (n + 2 - Real.logb 2 N) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast le) (by linarith [logb_le h])

theorem ψ_near (h : N ≤ 2 ^ n) : J * φ n N - N ≤ ψ n J N ∧ ψ n J N ≤ J * φ n N := by
  have lower := Real.logb_le_clog (N ^ J) 2
  have upper := Real.clog_lt_logb_add_one (N ^ J) 2
  rw [Nat.cast_pow, Real.logb_pow, Nat.cast_ofNat] at lower upper
  have fits : Nat.clog 2 (N ^ J) < J * n + 1 := by
    have := mul_le_mul_of_nonneg_left (logb_le h) (J.cast_nonneg (α := ℝ))
    exact_mod_cast (by linarith : (Nat.clog 2 (N ^ J) : ℝ) < J * n + 1)
  rw [ψ, φ, Nat.cast_mul, Nat.cast_sub (by rw [Nat.mul_add]; omega)]
  push_cast
  exact ⟨by linarith [mul_le_mul_of_nonneg_left upper.le (N.cast_nonneg (α := ℝ))],
    by linarith [mul_le_mul_of_nonneg_left lower (N.cast_nonneg (α := ℝ))]⟩

/-- The size of the fiber over `y`. -/
abbrev size (f : Str n → Str m) (y : Str m) : ℕ := #{x | f x = y}

theorem card_le (S : Finset (Str n)) : #S ≤ 2 ^ n := by simpa using card_le_univ S

/-- The Shannon entropy of `f x`, plus `2`. -/
def plusTwo (f : Str n → Str m) : ℝ := (unif (Str n)).ex fun x => n + 2 - Real.logb 2 (size f (f x))

theorem plusTwo_nonneg (f : Str n → Str m) : 0 ≤ plusTwo f :=
  Law.ex_nonneg _ _ fun x => by linarith [logb_le (N := size f (f x)) (card_le _)]

theorem plusTwo_le (f : Str n → Str m) : plusTwo f ≤ n + 2 :=
  Law.ex_le_const _ fun _ => sub_le_self _ (Real.logb_natCast_nonneg one_le_two _)

/-- The fibers partition the inputs. -/
theorem sum_size_mul (f : Str n → Str m) (g : Str m → ℝ) : ∑ y, size f y * g y = 2 ^ n * (unif (Str n)).ex (g ∘ f) := by
  have := (sum_fiberwise' univ f g).trans (sum_eq_card_mul_ex_unif (g ∘ f))
  simpa using this

theorem sum_φ (f : Str n → Str m) : ∑ y, φ n (size f y) = 2 ^ n * plusTwo f := sum_size_mul f _

theorem le_sum_ψ (f : Str n → Str m) (J : ℕ) : 2 ^ n * (J * plusTwo f - 1) ≤ ∑ y, (ψ n J (size f y) : ℝ) := by
  have total : ∑ y, (size f y : ℝ) = 2 ^ n := by simpa [Function.comp_def] using sum_size_mul f fun _ => 1
  refine le_trans ?_ (sum_le_sum fun y _ => (ψ_near (N := size f y) (card_le _)).1)
  rw [sum_sub_distrib, ← mul_sum, sum_φ, total]
  linarith

end

variable {α : Type} {e : α → Tree} {n m J c : α → ℕ}

/-- One term: Merlin names a size, and proves that the set is about that large. -/
theorem amProvable_term {S : ∀ a, Finset (Str (n a))} (mem : PDec (ext e fun a => Str (n a)) fun x => x.2 ∈ S x.1)
    (hn : PTime e n) (hJ : PTime e J) (hc : BTime e c) :
    AMProvable e (fun a => c a ≤ ψ (n a) (J a) #(S a)) fun a => (J a + 1) * φ (n a) #(S a) < c a := by
  have large := goldwasser_sipser (e := ext e fun a => Str (n a + 1)) (S := fun x => S x.1) (c := fun x => num x.2)
    (.of_pdec (mem.pull _ (ptree_ext.ext_map fun a => Str (n a)))) (by ptime) (by ptime) (by ptime) hJ.weaken
  have check : PDec (ext e fun a => Str (n a + 1)) fun x => num x.2 ≤ 2 ^ n x.1 ∧ c x.1 ≤ ψ (n x.1) (J x.1) (num x.2) := by
    have size : BTime (ext e fun a => Str (n a + 1)) fun x => num x.2 := by ptime
    exact (PDec.leBinary size (.powNat (.const 2) hn.weaken)).and (.leBinary hc.weaken (size.mulNat
      (PTime.subNat (by ptime) (BTime.clog (.const 2) (size.powNat hJ.weaken))).btime))
  refine (AMProvable.ex (yes := fun a N => (num N ≤ 2 ^ n a ∧ c a ≤ ψ (n a) (J a) (num N)) ∧ num N ≤ #(S a))
    (no := fun a N => num N ≤ 2 ^ n a ∧ c a ≤ ψ (n a) (J a) (num N) → (J a + 1) * #(S a) < J a * num N)
    (large.and (.of_pdec check)) (by ptime) (by ptime)).mono (fun a h => ⟨bin _ #(S a), ?_⟩) fun a h N claim => ?_
  · rw [num_bin ((card_le _).trans_lt (Nat.pow_lt_pow_right one_lt_two (Nat.lt_succ_self _)))]
    exact ⟨⟨card_le _, h⟩, le_rfl⟩
  · exact not_le.1 fun le => h.not_ge <|
      (Nat.cast_le.2 claim.2).trans ((ψ_near claim.1).2.trans (φ_le_of_overstated le (card_le _)))

/-- All the terms, added up by Lemma 7.2. -/
theorem amProvable_total {f : ∀ a, Str (n a) → Str (m a)} (hf : PTime (ext e fun a => Str (n a)) fun x => f x.1 x.2)
    (hn : PTime e n) (hm : PTime e m) (hJ : PTime e J) (hc : PTime e c) :
    AMProvable e (fun a => c a + 1 ≤ J a * plusTwo (f a)) fun a => (J a + 1) ^ 2 * plusTwo (f a) < J a * c a := by
  have fiber : PDec (ext (ext (ext e fun a => Str (m a)) fun _ => Binary ℕ) fun x => Str (n x.1.1))
    fun x => f x.1.1.1 x.2 = x.1.1.2 := by ptime
  have term := amProvable_term (e := ext (ext e fun a => Str (m a)) fun _ => Binary ℕ)
    (S := fun y => {x | f y.1.1 x = y.1.2})
    (fiber.congr fun _ => by simp) hn.weaken.weaken hJ.weaken.weaken (BTime.val .var)
  have cube : BTime e fun a => 2 ^ n a := .powNat (.const 2) hn
  refine (AMProvable.sum (f := fun a y => ψ (n a) (J a) (size (f a) y)) (F := fun a y => (J a + 1) * φ (n a) (size (f a) y))
    term (by ptime) (by ptime) (cube.mulNat (hJ.mulNat (hn.addNat (.const 2))).btime)
    (fun a y => Nat.mul_le_mul (card_le _) (Nat.sub_le ..)) (fun a y => mul_nonneg (by positivity) (φ_nonneg (card_le _)))
    (cube.mulNat hc.btime) hJ).mono (fun a large => ?_) fun a small => ?_
  · exact_mod_cast (mul_le_mul_of_nonneg_left (le_sub_iff_add_le.2 large) (by positivity)).trans (le_sum_ψ (f a) (J a))
  · rw [← mul_sum, sum_φ]
    push_cast
    linarith [mul_lt_mul_of_pos_left small (by positivity : (0 : ℝ) < 2 ^ n a)]

end Entropy

open Entropy in
/-- **Lemma 10.1.** Merlin can prove upper bounds on the mean logarithm of the size of a fiber. -/
theorem provableAbove_meanLogFiber {α : Type} {e : α → Tree} {n m : α → ℕ} {f : ∀ a, Str (n a) → Str (m a)}
    (hn : PTime e n) (hm : PTime e m) (hf : PTime (ext e fun a => Str (n a)) fun x => f x.1 x.2) :
    ProvableAbove e fun a => (unif (Str (n a))).ex fun x => Real.logb 2 #{x' | f a x' = f a x} := by
  have entropy : ProvableBelow e fun a => plusTwo (f a) := by
    refine .of_slack (b := fun a => n a + 2) (s := fun a => 3 * (n a + 2) + 1) (by ptime) (by ptime)
      (fun a => plusTwo_nonneg _) (fun a => by exact_mod_cast plusTwo_le (f a))
      ((amProvable_total (e := ext e fun _ => ℕ × ℕ) (f := fun x => f x.1) (c := fun x => x.2.2 + 3 * (n x.1 + 2))
        (hf.pull _ (ptree_ext.ext_map fun a => Str (n a))) hn.weaken hm.weaken PTime.var.fst (by ptime)).mono ?_ ?_)
    · intro x large
      push_cast at large ⊢
      linarith
    · rintro ⟨a, G, k⟩ ⟨pos, small⟩
      have one : (1 : ℝ) ≤ G := by exact_mod_cast pos
      push_cast at small ⊢
      linarith [mul_lt_mul_of_pos_left small (one_pos.trans_le one), mul_le_mul_of_nonneg_right one (plusTwo_nonneg (f a)),
        mul_le_mul_of_nonneg_left (plusTwo_le (f a)) (G.cast_nonneg (α := ℝ))]
  refine (entropy.add_int (hn.addNat (.const 2)).natCastInt.negInt).congr fun a => ?_
  rw [plusTwo, Law.ex_sub, Law.ex_const]
  push_cast
  ring

end CollisionNP
