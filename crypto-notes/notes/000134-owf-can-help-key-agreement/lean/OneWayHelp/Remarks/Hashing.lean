import OneWayHelp.Main
import OneWayHelp.Remarks.Guessing
import OneWayHelp.Remarks.Statements
import OneWayHelp.Remarks.Substrings

/-!
# Collision-resistant hash functions help key agreement

A hash function that halves its input is one-way: an inverter cannot tell which of the many preimages we started from,
so it almost always returns another. Our protocol can then use this one-way function.
-/

noncomputable section
namespace OneWayHelp
open Complexity Cryptography Filter

set_option synthInstance.maxSize 2048

namespace HashFamily

section
variable {ℓ m : ℕ} (H : HashFamily ℓ m) (n : ℕ)

/-- A key, and the hash of `x` under it. -/
def image (k : Str m) (x : Str (2 * ℓ)) : Str n := joined n k (H.hash (k, x))

/-- **The one-way function.** Its input begins with the coins for a key and with a string to hash. -/
def oneWay (v : Str n) : Str n := H.image n (H.gen (substring 0 m v)) (substring m (2 * ℓ) v)

/-- **The reduction** hashes a random `x`, and asks the inverter `I` for a preimage. -/
def collide (I : Str n → Str n) (x : Str (2 * ℓ)) (k : Str m) : Str (2 * ℓ) × Str (2 * ℓ) :=
  (x, substring m (2 * ℓ) (I (H.image n k x)))

/-- A string can rarely be recovered from half as many bits. -/
theorem pr_recovered_le (h : Str (2 * ℓ) → Str ℓ) (g : Str ℓ → Str (2 * ℓ)) :
    ((unif (Str (2 * ℓ))).pr fun x => x = g (h x)) ≤ 1 / 2 ^ ℓ :=
  calc _ ≤ (unif (Str (2 * ℓ))).pr fun x => ∃ y, x = g y := Law.pr_mono _ fun x eq => ⟨h x, eq⟩
    _ ≤ _ := Law.pr_exists_le_card_mul_const _ fun y => (pr_unif_eq (g y)).le
    _ = _ := by simp [two_mul, pow_add]

theorem inverts_le (fits : m + 2 * ℓ ≤ n) (I : Str n → Str n) :
    inverts (H.oneWay n) I ≤ (law (H.collide n I)).ex H.collides + 1 / 2 ^ ℓ := by
  have each (k : Str m) : ((unif _).pr fun x => H.oneWay n (I (H.image n k x)) = H.image n k x) ≤
      ((unif _).pr fun x => x ≠ (H.collide n I x k).2 ∧ H.hash (k, x) = H.hash (k, (H.collide n I x k).2)) +
        1 / 2 ^ ℓ := by
    refine le_trans (Law.pr_le_add _ fun x preimage => or_iff_not_imp_right.2 fun other => ⟨other, ?_⟩)
      (add_le_add le_rfl (pr_recovered_le (fun x => H.hash (k, x)) fun y => substring m _ (I (joined n k y))))
    have key := congrArg (substring 0 m) preimage
    have value := congrArg (substring m ℓ) preimage
    simp only [oneWay, image, substring_joined_left (show m ≤ n by omega)] at key
    simp only [oneWay, image, substring_joined_right (show m + ℓ ≤ n by omega), key] at value
    exact value.symm
  refine (pr_substrings fits fun ρ x => H.oneWay n (I (H.image n (H.gen ρ) x)) = H.image n (H.gen ρ) x).trans_le
    ((Law.ex_mono _ fun ρ => each (H.gen ρ)).trans_eq ?_)
  rw [Law.ex_add, Law.ex_const]
  exact congrArg (· + _) (Law.ex_comm ..)

end

/-! ## Running time -/

section
variable {α Q A : Type} [Coded Q] [Coded A] {e : α → Tree} {O : α → Q → A} {ℓ m n : α → ℕ}
  {H : ∀ a, HashFamily (ℓ a) (m a)} (hH : Offers e H O)
include hH

@[polytime] theorem oTime_gen {x : ∀ a, Str (m a)} (hx : PTime e x) : OTime e (fun a => (H a).gen (x a)) O :=
  (oTree_snd <| hH.call (fun a => Sum.inl (x a)) (ptree_tagged hx) :)

@[polytime] theorem oTime_hash {x : ∀ a, Str (m a) × Str (2 * ℓ a)} (hx : PTime e x) :
    OTime e (fun a => (H a).hash (x a)) O := (oTree_snd <| hH.call (fun a => Sum.inr (x a)) (ptree_tagged hx) :)

variable (hℓ : PTime e ℓ) (hm : PTime e m) (hn : PTime e n)
include hℓ hm hn

theorem offers_oneWay : Offers e (fun a => (H a).oneWay (n a)) O :=
  offers_function.2 (by unfold oneWay image; oracletime)

theorem offersRandom_collide {I : ∀ a, Str (n a) → Str (n a)} (hI : Offers e I O) :
    OffersRandom e (fun a => law ((H a).collide (n a) (I a))) O := by
  replace hI := offers_function.1 hI
  have coins : OPPT e (fun a => unif (Str (2 * ℓ a))) O := .unif (by ptime)
  have run : OTime (ext (ext e fun a => Str (2 * ℓ a)) fun p => Str (m p.1))
      (fun p => (H p.1.1).collide (n p.1.1) (I p.1.1) p.1.2 p.2) fun p => O p.1.1 := by
    unfold collide image
    oracletime
  exact coins.offersRandom (fun a => (H a).collide (n a) (I a)) run

end

/-! ## The reduction at all lengths -/

variable (c : ℕ)

/-- The one-way function on `n` bits uses a hash function whose key and input fit into them. -/
def toFunction (H : (CRHF c).Candidate) (n : ℕ) : Str n → Str n := (H ((c + 3).nthRoot n)).oneWay n

theorem shortAnswers : ShortAnswers (∀ ℓ, HashFamily ℓ (ℓ ^ c)) fun r => r :=
  shortAnswers_family ⟨0, Sum.inl 0⟩ .nat
    (by ptime : Recognized enc fun ℓ : ℕ => Str (ℓ ^ c) ⊕ Str (ℓ ^ c) × Str (2 * ℓ))
    (by ptime : Bounded enc fun ℓ : ℕ => Str (ℓ ^ c) ⊕ Str ℓ)

theorem blackBox_toFunction : BlackBox (toFunction c) :=
  have hn : PTime (fun p : (CRHF c).Candidate × ℕ => enc p.2) fun p => p.2 := PTree.self
  have hℓ := hn.nthRoot (c + 3)
  (shortAnswers c).blackBox presentable_functions
    (offers_oneWay (((shortAnswers c).offers _ Prod.fst).apply hℓ) hℓ (hℓ.powConst c) hn :)

theorem reduces : Reduces (OWF .ordinary) (CRHF c) (toFunction c) .univ := by
  refine reduces_of_lengthwise (fun f n => inverts (f n)) (fun H ℓ => (H ℓ).collides)
    (fun _ _ _ => id) (fun _ _ _ => id) (fun _ _ _ => Law.pr_nonneg ..) (fun H ℓ n I => law ((H ℓ).collide n I))
    (fun _ _ _ _ _ _ _ _ _ _ _ hH hℓ hn hI => offersRandom_collide (hH.apply hℓ) hℓ (hℓ.powConst c) hn hI)
    (c + 3).nthRoot (Nat.lt_pow_nthRoot_add_one (Nat.succ_ne_zero _)) ?_
  filter_upwards [eventually_ge_atTop (2 ^ (c + 3))] with n large H I
  refine inverts_le _ n (le_trans ?_ (Nat.pow_nthRoot_le (n := c + 3) (.inl (by omega)))) I
  have two := (Nat.le_nthRoot_iff (by omega)).2 large
  generalize (c + 3).nthRoot n = ℓ at two
  have cube : 1 + 2 * ℓ ≤ ℓ ^ 3 := by nlinarith [Nat.mul_le_mul two two]
  rw [pow_add]
  nlinarith [Nat.one_le_pow c ℓ (by omega)]

end HashFamily

/-! ## The protocol with a hash function -/

open Basic HashFamily in
theorem hashFunctionsAreNotUseless : HashFunctionsAreNotUseless := by
  intro c ε range 𝒵 mem
  obtain ⟨G⟩ := exists_generator
  obtain ⟨k, two, seed⟩ := G.exists_exponent
  let C (x : ((CRHF c).joint helper).Candidate) := construction G k (toFunction c x.1, x.2)
  have short := (shortAnswers c).prod_id shortAnswers_helper
  have presentable : Presentable ((CRHF c).joint helper).Adversary := ⟨⟨0, Sum.inr (Sum.inr 0)⟩, .nat,
    (by ptime : Recognized enc fun ℓ : ℕ => Str (2 * ℓ) × Str (2 * ℓ)).sum presentable_attacks.answer⟩
  have hx := short.offers (fun p : _ × ℕ => enc p.2) Prod.fst
  have built : IsConstruction (KA ε .ordinary) ((CRHF c).joint helper) C :=
    ⟨short.blackBox presentable_exchanges (((blackBox_construction G k).offers
        (((blackBox_toFunction c).offers hx.fst).pair hx.snd)).apply (i := Prod.snd) PTree.self :),
      fun x valid ℓ => (range.imperfect ℓ).trans (le_agreement G two (x := (toFunction c x.1, x.2)) valid.2 ℓ)⟩
  have composed (d : ℕ) : Reduces (KA ε .ordinary) ((CRHF c).joint helper) C {d} :=
    (Basic.reduces G two seed ε _ d).replace (HashFamily.reduces c) ⟨blackBox_toFunction c, fun _ _ => trivial⟩
  refine not_useless_of_helps noFullyBlackBoxReduction noSemiBlackBoxReduction range mem ⟨C, built, fun d => ?_⟩
    ⟨C, built, preservesSecurity_of_reduces composed short presentable⟩
  obtain ⟨S, efficient, works⟩ := (composed d).exists_machine short presentable
    (shortAnswers_eavesdroppers (ptime_keyLength k)) (fun E ℓ t => (E ℓ t).take (keyLength k ℓ)) (fun _ _ => rfl)
    fun _ _ _ succeeds => Frequently.mono succeeds fun _ h => h.trans (guessed_le_take ..)
  exact ⟨S, efficient, works d rfl⟩

end OneWayHelp
