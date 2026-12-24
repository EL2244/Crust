import LossyFunctions.Hashing.LossyKeys
import Shared.Cryptography.OneWay.LinearHash

/-!
# A function with few values can be shortened

This is Peikert and Waters' step from lossiness to hashing. If a function has at most `2 ^ n` values, then a random
linear map to `3 n` bits almost surely keeps them all apart. So it shortens the output without adding a collision.
-/

noncomputable section
namespace LossyFunctions
open Complexity Cryptography Filter Function

/-- The key of a hash function may be of any type that is made of bits. -/
theorem hashExists_of_keys {K : ℕ → Type} [∀ n, Bits (K n)] [∀ n, Coded (K n)] [∀ n, Coded (Idx (K n))] {m : ℕ → ℕ}
    {keys : ∀ n, Law (K n)} {h : ∀ n, K n → Str (m n + 1) → Str (m n)}
    (resists : Polynomially fun n => CollisionResistant (keys n) (h n)) (hK : PSpace enc K) (hm : PTime enc m)
    (samplable : Samplable keys) (fast : Efficient fun n => uncurry (h n)) :
    CollisionResistantHashExists Polynomially := by
  obtain ⟨W⟩ := exists_writing hK
  obtain ⟨H, fast, same⟩ := (W.readable.prod (.id (X := fun n => Str (m n + 1)))).extend hm fast
  have write : Efficient W.write := efficient_iff.2 W.ptime_write
  refine ⟨_, m, fun n => (keys n).map (W.write n), fun n key x => H n (key, x), hm.polyTime,
    by efficient [samplable.call, write.call], fast, resists.imp (.of_forall fun n S ε resists A hA => ?_)⟩
  simpa only [Law.pr_map, fun key x => same n (key, x), uncurry] using resists _ (hA.comp_proj (W.isProj n))

variable {K X Y : Type} [Bits K] [Bits X] [Bits Y] [Faithful Y]

/-- A random linear map seldom identifies two elements of a small set. -/
theorem pr_linearHash_identifies (V : Set Y) (m : ℕ) :
    ((unif (Idx Y → Str m)).pr fun B => ∃ y : V × V, y.1.val ≠ y.2 ∧ linearHash B y.1.val = linearHash B y.2.val) ≤
      Nat.card V ^ 2 / 2 ^ m := by
  have : Finite Y := .of_injective _ (Faithful.inj (α := Y))
  let _ := Fintype.ofFinite V
  refine (Law.pr_exists_le_card_mul_const _ (p := 1 / 2 ^ m) fun y => ?_).trans_eq ?_
  · by_cases same : y.1.val = y.2
    · rw [Law.pr_eq_zero _ fun _ h => h.1 same]
      positivity
    · exact (Law.pr_mono _ fun B h => by rw [h.2, LinearBits.add_self]).trans
        ((pr_eq_of_unif (law_linearHash_add same) 0).trans_le (by simp))
  · rw [Fintype.card_prod, Nat.card_eq_fintype_card]
    push_cast
    ring

/-- A collision of the shortened function is almost surely one of `f`. -/
theorem collisionResistant_shortened {keys : Law K} {f : K → X → Y} {S : ℕ} {ε : ℝ} (n : ℕ)
    (few : ∀ key ∈ keys.support, Nat.card (Set.range (f key)) ≤ 2 ^ n) (resists : CollisionResistant keys f S ε) :
    CollisionResistant (keys.prod (unif (Idx Y → Str (3 * n)))) (fun key x => linearHash key.2 (f key.1 x)) S
      (ε + 1 / 2 ^ n) := by
  intro A hA
  refine (Law.pr_le_add _ (F := fun key => (A key).1 ≠ (A key).2 ∧ f key.1 (A key).1 = f key.1 (A key).2)
    (G := fun key => ∃ y : Set.range (f key.1) × Set.range (f key.1),
      y.1.val ≠ y.2 ∧ linearHash key.2 y.1.val = linearHash key.2 y.2.val) fun key collision =>
    (em _).imp (⟨collision.1, ·⟩) fun ne => ⟨(⟨_, _, rfl⟩, ⟨_, _, rfl⟩), ne, collision.2⟩).trans (add_le_add ?_ ?_)
  · rw [Law.pr_prod']
    exact Law.ex_le_const _ fun B => resists _ (hA.comp_proj (.prodMk .id (.const B)))
  · rw [Law.pr_prod]
    obtain ⟨key, mem, worst⟩ := keys.exists_mem_ex_le fun key => (Nat.card (Set.range (f key)) : ℝ) ^ 2 / 2 ^ (3 * n)
    calc _ ≤ _ := (Law.ex_mono _ fun key => pr_linearHash_identifies (Set.range (f key)) (3 * n)).trans worst
      _ ≤ ((2 : ℝ) ^ n) ^ 2 / 2 ^ (3 * n) := by gcongr; exact_mod_cast few key mem
      _ = 1 / 2 ^ n := by rw [pow_mul']; field_simp

/-- **A collision-resistant function with few values gives a hash function.** -/
theorem hashExists_of_few_values {k l : ℕ → ℕ} {keys : ∀ n, Law (Str (k n))} {f : ∀ n, Str (k n) → Str n → Str (l n)}
    (resists : Polynomially fun n => CollisionResistant (keys n) (f n))
    (few : ∀ᶠ n in atTop, ∀ key ∈ (keys n).support, Nat.card (Set.range (f n key)) ≤ 2 ^ (n / 3))
    (samplable : Samplable keys) (fast : Efficient fun n => uncurry (f n)) :
    CollisionResistantHashExists Polynomially := by
  -- The hash function takes `3 n + 1` bits to `3 n`.
  have longer : ∀ᶠ n in atTop, n ≤ (3 * n + 1) ^ 1 := .of_forall fun n => by rw [pow_one]; omega
  have shortened : Polynomially fun n =>
      CollisionResistant ((keys (3 * n + 1)).prod (unif (Idx (Str (l (3 * n + 1))) → Str (3 * n))))
        fun key x => linearHash key.2 (f (3 * n + 1) key.1 x) := by
    refine polynomially_of_reduction (Level.comp resists (by monotonic) longer) (.const 0) .inv_two_pow ?_
    filter_upwards [(tendsto_of_le_pow longer).eventually few] with n few S ε
    rw [show (3 * n + 1) / 3 = n by omega] at few
    exact collisionResistant_shortened n few
  have samplable : Samplable fun n => keys (3 * n + 1) := by efficient [samplable.call]
  have fast : Efficient fun n => uncurry (f (3 * n + 1)) := by efficient [fast.call₂]
  have hk := samplable.length
  have hl := fast.length (x := fun _ => (fun _ => 0, fun _ => 0)) (by ptime)
  exact hashExists_of_keys shortened (by ptime) (by ptime) (by efficient [samplable.call]) (by efficient [fast.call₂])

end LossyFunctions
