import SixRounds.Definitions
import Shared.Cryptography.Ideal.Permutations

/-!
# What cannot be found in an ideal cipher

The distinguisher and the simulator together are one algorithm that queries the cipher. With few queries, no algorithm finds four
encryptions in which the second words of the plaintexts sum to zero, and so do the first words of the ciphertexts.
-/

noncomputable section
namespace SixRounds
open Cryptography
open scoped Pointwise

variable {Q R X Y α β : Type}

/-! ## The ideal world as one algorithm -/

/-- The distinguisher and the simulator together. -/
def jointly (S : Simulator Q R X Y) : QueryAlg (X ⊕ Q) (Y ⊕ R) α → S.State → QueryAlg X Y α
  | .ret a, _ => .ret a
  | .ask (.inl x) k, s => .ask x fun y => jointly S (k (.inl y)) s
  | .ask (.inr z) k, s => (S.step s z).bind fun p => jointly S (k (.inr p.1)) p.2

/-- Whatever the simulator answers, the output of the distinguisher satisfies `post`, provided that `seen` holds of its cipher
queries and their answers. -/
def Ensures (seen : X × Y → Prop) : QueryAlg (X ⊕ Q) (Y ⊕ R) α → (α → Prop) → Prop
  | .ret a, post => post a
  | .ask (.inl x) k, post => ∀ y, seen (x, y) → Ensures seen (k (.inl y)) post
  | .ask (.inr _) k, post => ∀ w, Ensures seen (k (.inr w)) post

theorem Ensures.bind {seen : X × Y → Prop} {D : QueryAlg (X ⊕ Q) (Y ⊕ R) α} {k : α → QueryAlg (X ⊕ Q) (Y ⊕ R) β}
    {mid : α → Prop} {post : β → Prop} (h : Ensures seen D mid) (hk : ∀ a, mid a → Ensures seen (k a) post) :
    Ensures seen (D.bind k) post := by
  induction D with
  | ret a => exact hk a h
  | ask z _ ih =>
    cases z
    · exact fun y hy => ih _ (h y hy)
    · exact fun w => ih _ (h w)

/-- The guarantee applies to a run of the ideal world. -/
theorem Ensures.run {seen : X × Y → Prop} {D : QueryAlg (X ⊕ Q) (Y ⊕ R) α} {post : α → Prop} (h : Ensures seen D post)
    {S : Simulator Q R X Y} {f : X → Y} {s : S.State} (all : ∀ p ∈ (jointly S D s).trace f, seen p) :
    post (S.run f D s) := by
  induction D generalizing s with
  | ret a => exact h
  | ask z _ ih =>
    cases z
    · exact ih _ (h _ (all _ (by simp [jointly]))) fun p hp => all p (by simp [jointly, hp])
    · exact ih _ (h _) fun p hp => all p (by simp [jointly, hp])

theorem length_asked_jointly (S : Simulator Q R X Y) (f : X → Y) {D : QueryAlg (X ⊕ Q) (Y ⊕ R) α} {c : ℕ}
    (h : D.CostsAtMost (Sum.elim 1 0) c) (s : S.State) : ((jointly S D s).asked f).length ≤ S.queries f D s + c := by
  induction D generalizing s c with
  | ret a => exact Nat.zero_le _
  | ask z k ih =>
    obtain x | z := z
    · have one : 1 ≤ c := h.1
      have := ih (.inl (f x)) (h.2 _) s
      simp [jointly, Simulator.queries] at this ⊢
      omega
    · have := ih (.inr ((S.step s z).run f).1) (h.2 _) ((S.step s z).run f).2
      simp [jointly, Simulator.queries] at this ⊢
      omega

/-! ## Four encryptions with two vanishing sums -/

variable {κ n : ℕ}

/-- A key, a plaintext and a ciphertext. -/
abbrev Triple (κ n : ℕ) : Type := Str κ × (Str n × Str n) × (Str n × Str n)

/-- `T` contains four encryptions in which the second words of the plaintexts sum to zero, and so do the first words of the
ciphertexts. Before that, the ciphertexts pass through `g`, which stands for the missing rounds if there are any. -/
def HasQuartet (g : Str n × Str n → Str n × Str n) (T : Finset (Triple κ n)) : Prop :=
  ∃ U ⊆ T, U.card = 4 ∧ ∑ t ∈ U, t.2.1.2 = 0 ∧ ∑ t ∈ U, (g t.2.2).1 = 0

variable {g : Str n × Str n → Str n × Str n}

/-- The sums of `φ` over three members of `T`. -/
def sumsOfThree (T : Finset (Triple κ n)) (φ : Triple κ n → Str n) : Finset (Str n) := 3 • T.image φ

theorem card_sumsOfThree {T : Finset (Triple κ n)} {m : ℕ} (h : T.card < m) (φ : Triple κ n → Str n) :
    (sumsOfThree T φ).card ≤ m ^ 3 := Finset.card_nsmul_le.trans (Nat.pow_le_pow_left (Finset.card_image_le.trans h.le) 3)

/-- In the encryption that completes a quartet, both words are sums of three earlier ones. -/
theorem HasQuartet.last {T : Finset (Triple κ n)} {t : Triple κ n} (h : HasQuartet g (insert t T)) (before : ¬HasQuartet g T) :
    t.2.1.2 ∈ sumsOfThree T (·.2.1.2) ∧ (g t.2.2).1 ∈ sumsOfThree T fun u => (g u.2.2).1 := by
  obtain ⟨U, sub, four, plain, cipher⟩ := h
  have mem : t ∈ U := by
    by_contra ht
    exact before ⟨U, fun u hu => (Finset.mem_insert.1 (sub hu)).resolve_left fun e => ht (e ▸ hu), four, plain, cipher⟩
  obtain ⟨a, b, c, ab, ac, bc, rest⟩ := Finset.card_eq_three.1 (show (U.erase t).card = 3 by simp [mem, four])
  have old : {a, b, c} ⊆ T := rest ▸ Finset.subset_insert_iff.1 sub
  have key (φ : Triple κ n → Str n) (zero : ∑ u ∈ U, φ u = 0) : φ t ∈ sumsOfThree T φ := by
    rw [← Finset.add_sum_erase _ _ mem, rest, Finset.sum_insert (by simp [ab, ac]), Finset.sum_pair bc] at zero
    rw [eq_neg_of_add_eq_zero_left zero, ZModModule.neg_eq_self, sumsOfThree, three_nsmul]
    refine Finset.add_mem_add ?_ (Finset.add_mem_add ?_ ?_) <;> exact Finset.mem_image_of_mem φ (old (by simp))
  exact ⟨key _ plain, key _ cipher⟩

/-- An algorithm with `m` queries to an ideal cipher rarely sees a quartet. -/
theorem pr_hasQuartet_le {A : QueryAlg (Str κ × Bool × (Str n × Str n)) (Str n × Str n) α} {m : ℕ} (hA : A.AtMost m)
    (inj : Function.Injective g) (room : 2 * m ≤ 2 ^ n * 2 ^ n) :
    ((idealCipher _ _).pr fun f => HasQuartet g ((A.trace f).map tripleOf).toFinset) ≤ 2 * m ^ 4 / 2 ^ n := by
  have words : Fintype.card (Str n) = 2 ^ n := by simp
  have blocks : Fintype.card (Str n × Str n) = 2 ^ n * 2 ^ n := by rw [Fintype.card_prod, words]
  have pos : 0 < 2 ^ n * 2 ^ n := by positivity
  have count {B : Set (Str n × Str n)} {s : Finset (Str n × Str n)} {g} (inj : Function.Injective g) (h : ∀ x ∈ B, g x ∈ s) :
    Nat.card B ≤ s.card := (Set.ncard_le_ncard_of_injOn g h inj.injOn s.finite_toSet).trans (Set.ncard_coe_finset s).le
  refine (hA.pr_bad_le_idealCipher (bad := HasQuartet g) (b := m ^ 3 * 2 ^ n) (by omega) ?_ ?_ ?_).trans ?_
  · rintro ⟨U, sub, four, -⟩
    simp [Finset.subset_empty.1 sub] at four
  · intro T k x few before
    refine (count (s := sumsOfThree T (fun u => (g u.2.2).1) ×ˢ Finset.univ) inj fun y h =>
      Finset.mem_product.2 ⟨(HasQuartet.last h before).2, Finset.mem_univ _⟩).trans ?_
    rw [Finset.card_product, Finset.card_univ, words]
    exact Nat.mul_le_mul_right _ (card_sumsOfThree few _)
  · intro T k y few before
    refine (count (s := Finset.univ ×ˢ sumsOfThree T (·.2.1.2)) Function.injective_id fun x h =>
      Finset.mem_product.2 ⟨Finset.mem_univ _, (HasQuartet.last h before).1⟩).trans ?_
    rw [Finset.card_product, Finset.card_univ, words, mul_comm]
    exact Nat.mul_le_mul_right _ (card_sumsOfThree few _)
  · have room' : (2 * m : ℝ) ≤ 2 ^ n * 2 ^ n := by exact_mod_cast room
    have pos' : (0 : ℝ) < 2 ^ n * 2 ^ n := by positivity
    rw [blocks, Nat.cast_sub (by omega)]
    push_cast
    rw [div_le_div_iff₀ (by linarith) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left room' (by positivity : (0 : ℝ) ≤ m ^ 4)]

end SixRounds
