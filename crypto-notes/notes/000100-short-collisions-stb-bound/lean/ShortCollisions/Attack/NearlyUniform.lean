import ShortCollisions.Runs.Model

/-!
# Functions that look random to a few queries

The known attack needs only that each new answer is uniform up to a factor of two. That is true of a random function, and of the
inner part of a random permutation. So one analysis serves for Merkle–Damgård hashing and for the sponge.
-/

noncomputable section
namespace ShortCollisions.Attack
open Fintype Equiv

variable {X V G : Type}

/-- The inner part of a permutation's output. A sponge iterates this compression function, since each block can give the outer
part of the input any value. -/
def innerPart (π : Perm (G × V)) (x : V × G) : V := (π x.swap).2

/-- Given a permutation's values on `K`, its value at another point is uniform among those that are left. -/
theorem pr_perm_new [Fintype X] {K : Finset X} {x : X} (new : x ∉ K) (y : X) (E : Perm X → Prop)
    (known : ∀ π π' : Perm X, (∀ k ∈ K, π' k = π k) → E π → E π') :
    (card X - K.card) * ((unif (Perm X)).pr fun π => π x = y ∧ E π) = (unif (Perm X)).pr fun π => π.symm y ∉ K ∧ E π := by
  classical
  symm
  rw [Law.pr_eq_sum_fiber _ _ fun π : Perm X => π.symm y, ← Nat.cast_sub K.card_le_univ, ← Finset.card_compl, ← nsmul_eq_mul,
    ← Finset.sum_const, ← Finset.sum_subset (Finset.subset_univ Kᶜ)]
  · refine Finset.sum_congr rfl fun x' hx' => ?_
    have new' := Finset.mem_compl.1 hx'
    rw [← pr_unif_comp (law_mul_right (swap x x'))]
    refine Law.pr_congr _ fun π => ?_
    have fixed (k) (hk : k ∈ K) : (π * swap x x') k = π k :=
      congrArg π (swap_apply_of_ne_of_ne (ne_of_mem_of_not_mem hk new) (ne_of_mem_of_not_mem hk new'))
    have moved : (π * swap x x').symm y = x' ↔ π x = y := by rw [symm_apply_eq, Perm.mul_apply, swap_apply_right, eq_comm]
    exact ⟨fun h => ⟨moved.1 h.1, known _ _ (fun k hk => (fixed k hk).symm) h.2.2⟩,
      fun h => ⟨moved.2 h.1, by rwa [moved.2 h.1], known _ _ fixed h.2⟩⟩
  · exact fun x' _ old => Law.pr_eq_zero _ fun π h => old (Finset.mem_compl.2 (h.1 ▸ h.2.1))

variable [Fintype V]

/-- Given the answers at `K`, no answer at another point is more than twice as likely as for a random function. An answer that has
occurred only once is at least half as likely. -/
structure NearlyUniform (μ : Law (X → V)) : Prop where
  upper (H₀ : X → V) {K : Finset X} {x : X} (new : x ∉ K) (v : V) (few : K.card ≤ card V) :
    (μ.pr fun H => H x = v ∧ ∀ k ∈ K, H k = H₀ k) ≤ 2 / card V * μ.pr fun H => ∀ k ∈ K, H k = H₀ k
  lower (H₀ : X → V) {K : Finset X} {x : X} (new : x ∉ K) (k₀ : X) (once : ∀ k ∈ K, H₀ k = H₀ k₀ → k = k₀) :
    (μ.pr fun H => ∀ k ∈ K, H k = H₀ k) ≤ 2 * card V * μ.pr fun H => H x = H₀ k₀ ∧ ∀ k ∈ K, H k = H₀ k

/-- The probability of prescribed answers at `K`. -/
theorem NearlyUniform.pr_agree_le {μ : Law (X → V)} (near : NearlyUniform μ) (H₀ : X → V) {K : Finset X} (few : K.card ≤ card V) :
    (μ.pr fun H => ∀ k ∈ K, H k = H₀ k) ≤ (2 / card V) ^ K.card := by
  classical
  induction K using Finset.induction_on with
  | empty => simp
  | insert x K new ih =>
    rw [Finset.card_insert_of_notMem new] at few ⊢
    simp only [Finset.forall_mem_insert, pow_succ']
    exact (near.upper H₀ new _ (by omega)).trans
      (mul_le_mul_of_nonneg_left (ih (by omega)) (div_nonneg zero_le_two (Nat.cast_nonneg _)))

/-- A random function is nearly uniform. -/
theorem nearlyUniform_unif [Finite X] [Nonempty V] : NearlyUniform (unif (X → V)) := by
  classical
  have pos : (0 : ℝ) < card V := Nat.cast_pos.2 card_pos
  have uniform (H₀ : X → V) {K : Finset X} {x : X} (new : x ∉ K) (v : V) :
      ((unif (X → V)).pr fun H => H x = v ∧ ∀ k ∈ K, H k = H₀ k) = 1 / card V * (unif (X → V)).pr fun H => ∀ k ∈ K, H k = H₀ k := by
    have both := pr_agree_function (Function.update H₀ x v) (insert x K)
    rw [Finset.card_insert_of_notMem new, pow_succ', ← pr_agree_function H₀ K] at both
    refine Eq.trans (Law.pr_congr _ fun H => ?_) both
    rw [Finset.forall_mem_insert, Function.update_self]
    exact and_congr_right fun _ => forall₂_congr fun k hk => by rw [Function.update_of_ne (ne_of_mem_of_not_mem hk new)]
  refine ⟨fun H₀ K x new v _ => ?_, fun H₀ K x new k₀ _ => ?_⟩ <;> rw [uniform H₀ new]
  · exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right one_le_two pos.le) (Law.pr_nonneg _ _)
  · rw [← mul_assoc, mul_one_div, mul_div_cancel_right₀ _ pos.ne']
    exact le_mul_of_one_le_left (Law.pr_nonneg _ _) one_le_two

/-- An inner part is as likely as the number of outer parts that are left for it. -/
theorem pr_innerPart_new [Fintype G] (H₀ : V × G → V) {K : Finset (V × G)} {x : V × G} (new : x ∉ K) (v : V) :
    (card G * card V - K.card) * ((law innerPart).pr fun H => H x = v ∧ ∀ k ∈ K, H k = H₀ k) =
      (unif (Perm (G × V))).ex fun π => (count fun ρ => (π.symm (ρ, v)).swap ∉ K) * ind (∀ k ∈ K, innerPart π k = H₀ k) := by
  classical
  have mem (p : G × V) : p ∈ K.image Prod.swap ↔ p.swap ∈ K :=
    Finset.mem_image.trans ⟨fun ⟨k, hk, e⟩ => e ▸ hk, fun h => ⟨_, h, rfl⟩⟩
  simp only [count, Finset.sum_mul, ← ind_and, Law.ex_sum, ex_ind]
  rw [law, Law.pr_map, Law.pr_eq_sum_fiber _ _ fun π : Perm (G × V) => (π x.swap).1, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ρ _ => ?_
  have next := pr_perm_new (mt (mem x.swap).1 new) (ρ, v) (fun π => ∀ k ∈ K, innerPart π k = H₀ k)
    fun π π' same h k hk => (congrArg Prod.snd (same _ (Finset.mem_image_of_mem _ hk))).trans (h k hk)
  rw [Finset.card_image_of_injective _ Prod.swap_injective, card_prod, Nat.cast_mul] at next
  simpa only [mem, Prod.ext_iff, and_assoc, innerPart] using next

/-- The inner part of a random permutation is nearly uniform. -/
theorem nearlyUniform_innerPart [Fintype G] [Nonempty V] (two : 2 ≤ card G) : NearlyUniform (law (innerPart (V := V) (G := G))) := by
  have pos : (0 : ℝ) < card V := Nat.cast_pos.2 card_pos
  have two : (2 : ℝ) ≤ card G := by exact_mod_cast two
  refine ⟨fun H₀ K x new v few => ?_, fun H₀ K x new k₀ once => ?_⟩
  · have left : _ ≤ card G * (law innerPart).pr fun H => ∀ k ∈ K, H k = H₀ k := (pr_innerPart_new H₀ new v).le.trans
      ((Law.ex_mono _ fun π => mul_le_mul_of_nonneg_right (count_le_card _) (ind_nonneg _)).trans (Law.ex_const_mul _ _ _).le)
    have room : (2 : ℝ) * K.card ≤ card G * card V := mul_le_mul two (Nat.cast_le.2 few) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    rw [div_mul_eq_mul_div, le_div_iff₀ pos]
    refine le_of_mul_le_mul_left ?_ (two_pos.trans_le two)
    linarith [mul_le_mul_of_nonneg_right room ((law innerPart).pr_nonneg fun H => H x = v ∧ ∀ k ∈ K, H k = H₀ k)]
  · have left : (card G - 1) * ((law innerPart).pr fun H => ∀ k ∈ K, H k = H₀ k) ≤ _ :=
      le_trans ((Law.ex_const_mul _ _ fun π => ind (∀ k ∈ K, innerPart π k = H₀ k)).ge.trans (Law.ex_mono _ fun π => ?one))
        (pr_innerPart_new H₀ new (H₀ k₀)).ge
    case one =>
      rw [mul_comm, mul_comm (count _)]
      refine ind_mul_le_ind_mul fun agree => sub_le_iff_le_add.2 ?_
      rw [← count_true, ← count_eq (π k₀.swap).1]
      refine count_le_add fun ρ _ => not_or_of_imp fun old => ?_
      rw [← once _ old ((agree _ old).symm.trans (by simp [innerPart]))]
      simp
    refine le_of_mul_le_mul_left ?_ (two_pos.trans_le two)
    linarith [mul_le_mul_of_nonneg_right two ((law innerPart).pr_nonneg fun H => ∀ k ∈ K, H k = H₀ k),
      mul_nonneg K.card.cast_nonneg ((law innerPart).pr_nonneg fun H => H x = H₀ k₀ ∧ ∀ k ∈ K, H k = H₀ k)]

end ShortCollisions.Attack
