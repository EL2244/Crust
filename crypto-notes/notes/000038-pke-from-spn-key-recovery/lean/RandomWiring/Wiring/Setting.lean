import RandomWiring.Wiring.Forests
import RandomWiring.Wiring.Rare
import Shared.LinearAlgebra.Estimates

/-!
# The estimates in terms of exponents

There are `m = h a` positions, and `d` is the integer part of `D = log m / log a`. The number `g` is about `√D / 10`, so
that `a ^ g` absorbs all constants and all powers of `D`. The later files reveal the wiring with the four tools
below: a small search is a forest, a given address is isolated, large sets of free ports meet, and a search leaves most
of a given set of ports free.
-/

namespace RandomWiring.Exploration
open Finset Address

variable {a h d g k : ℕ} {P : Windows} {B : Seed a h} {W W₀ : Wiring a h}

/-- The inequalities (12.1) in integers, and what it means for `m` to be large if there are `n` initial columns. -/
structure Large (a h : ℕ) (P : Windows) (n d g : ℕ) : Prop where
  two_le : 2 ≤ a
  pow_le : a ^ d ≤ h * a
  le_pow : h * a ≤ a ^ (d + 1)
  levels : 10 ≤ g ∧ P.ℓ₁ + 7 * P.H₁ ≤ d ∧ d ≤ P.ℓ₁ + 8 * P.H₁ ∧ d + 10 * g ≤ P.ℓ₂ ∧ P.ℓ₂ ≤ d + P.H₂ ∧
    10 * P.H₂ ≤ P.H₁ ∧ 30 * P.H₁ ≤ d ∧ 10 * P.H₁ ≤ P.J ∧ 2 * P.J ≤ d ∧ P.L = 8 * P.H₂
  few_initial : n ≤ g
  absorbs : 4 * a * (n + 2 * (2 * d + 1)) ^ 2 ≤ a ^ g
  small_ball : ∀ H, g ≤ H → (n + 2 * (n * (a + a)) * (2 * a - 1) ^ (2 * H)) * a ≤ a ^ (3 * H)

/-- The wiring is uniform, given that it agrees with `W₀` on the seed, and `m` is large. -/
structure Setting (B : Seed a h) (W₀ : Wiring a h) (P : Windows) (d g : ℕ) : Prop
    extends Large a h P #B.columns d g where
  closed : MateClosed W₀ B.ports

/-- The ports at which the step `s` would leave the columns that lie straight on from `τ` along the sequences in `I`. -/
noncomputable def exits (W : Wiring a h) (τ : Address a h) (s : Step a) (I : Finset (List (Fin a))) :
    Finset (Socket a h) :=
  I.image fun ω => ((τ.straight ω).step s).departure W

section
variable {τ : Address a h} {s : Step a} {I : Finset (List (Fin a))} {S : Finset (Address a h)}

theorem card_exits (mem : ∀ ω ∈ I, τ.straight ω ∈ S) (isolated : ∀ ω ∈ I, B.Isolated S W (τ.straight ω)) :
    #(exits W τ s I) = #I :=
  card_image_of_injOn fun ω inI ω' inI' same => by
    have columns := congrArg Prod.fst same
    exact τ.straight_injective ((isolated ω' inI').2 _ (mem ω inI) columns)

theorem exits_free (search : B.IsSearch S) (isolated : ∀ ω ∈ I, B.Isolated S W (τ.straight ω))
    (new : ∀ ω ∈ I, (τ.straight ω).step s ∉ S) {kind : Bool} (direction : (τ.step s).descends = kind) :
    exits W τ s I ⊆ ofKind a h kind \ (B.ports ∪ known W S) := by
  intro x mem
  obtain ⟨ω, inI, rfl⟩ := mem_image.1 mem
  refine mem_sdiff.2 ⟨mem_ofKind.2 ?_, search.departure_free (isolated ω inI) (new ω inI)⟩
  rw [isLeft_departure, ← direction]
  cases s <;> simp only [descends, descends_straight]

end

namespace Setting
variable (X : Setting B W₀ P d g) {S : Finset (Address a h)} {B' : Seed a h}
include X

theorem card_ball_le {H : ℕ} (tall : g ≤ H) : #(B.ball (2 * H)) ≤ a ^ (3 * H) :=
  ((B.card_ball_le X.two_le _).trans (Nat.le_add_left _ _)).trans
    ((Nat.le_mul_of_pos_right _ (by have := X.two_le; omega)).trans (X.small_ball H tall))

theorem card_ports_le : #B.ports ≤ a ^ g := by
  have subset : B.ports ⊆ B.columns ×ˢ univ := fun x mem => mem_product.2 ⟨B.column_mem x mem, mem_univ _⟩
  refine ((card_le_card subset).trans ?_).trans X.absorbs
  rw [card_product, mul_comm]
  exact Nat.mul_le_mul (by simp; omega) ((Nat.le_add_right _ _).trans (Nat.le_self_pow (by decide) _))

theorem card_known_le {c : ℕ} (few : #S ≤ a ^ c) : #(known W S) ≤ a ^ (c + 1) :=
  (Exploration.card_known_le W S).trans (Nat.mul_le_mul few X.two_le)

theorem exp_le {x : ℝ} (le : x ≤ -(a ^ g : ℕ)) : Real.exp x ≤ 1 / (a : ℝ) ^ d := by
  have a_pos : (0 : ℝ) < a := Nat.cast_pos.2 (by have := X.two_le; omega)
  have small : a * d ≤ a ^ g :=
    (Nat.mul_le_mul (by omega) (le_trans (by omega) (Nat.le_self_pow (n := 2) (by decide) _))).trans X.absorbs
  refine (Real.exp_le_exp.2 le).trans ?_
  rw [Real.exp_neg, ← one_div]
  refine one_div_le_one_div_of_le (pow_pos a_pos d) ?_
  calc (a : ℝ) ^ d ≤ Real.exp a ^ d := pow_le_pow_left₀ a_pos.le (by linarith [Real.add_one_le_exp a]) d
    _ = Real.exp (a * d) := by rw [mul_comm, Real.exp_nat_mul]
    _ ≤ _ := Real.exp_le_exp.2 (by exact_mod_cast small)

/-- A small search is a forest. It may also start from one column besides the initial ones. -/
theorem forest (ports : B'.ports = B.ports) (columns : #B'.columns ≤ #B.columns + 1) (search : B'.IsSearch S) {c : ℕ}
    (few : #S ≤ a ^ c) (le : g + c * 2 + k ≤ d) : Rare a (given B.ports W₀) k fun W => ¬B'.IsForest S W := by
  have pos : 0 < a ^ c := Nat.pow_pos (by have := X.two_le; omega)
  have size : #B'.columns + #S ≤ (#B.columns + 2 * (2 * d + 1)) * a ^ c :=
    calc _ ≤ (#B.columns + 1) * a ^ c + a ^ c := Nat.add_le_add (columns.trans (Nat.le_mul_of_pos_right _ pos)) few
      _ = (#B.columns + 2) * a ^ c := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
  rw [← ports]
  refine (Seed.pr_not_forest (ports ▸ X.closed) search).trans (div_le_inv_pow X.two_le ?_ X.pow_le le)
  grw [size, mul_pow, ← mul_assoc, X.absorbs, ← pow_mul, pow_add]

/-- A given address is isolated in a set of much fewer than `m` addresses. -/
theorem isolated {α : Address a h} (short : α ∈ B.ball (2 * d)) (others : S ⊆ B.ball (2 * d)) {c : ℕ} (few : #S ≤ a ^ c)
    (le : c + 1 + g + k ≤ d) : Rare a (given B.ports W₀) k fun W => ¬B.Isolated S W α :=
  have size : #(insert α S) ≤ a ^ (c + 1) :=
    (card_insert_le α S).trans (add_le_pow X.two_le few (le_refl (a ^ 0)) (by omega))
  (Seed.pr_not_isolated X.closed (insert_subset short others)).trans
    (div_le_inv_pow X.two_le (mul_le_pow X.two_le size X.absorbs le_rfl) X.pow_le le)

/-- **Two searches meet.** A failure is rare if, after every good outcome of a search, it requires that no wire joins
two large sets of free ports. -/
theorem meet (search : B'.IsSearch S) {good failure : Wiring a h → Prop} (lt : k < d)
    (likely : Rare a (given B.ports W₀) (k + 1) fun W => ¬good W)
    (sets : ∀ W₁, good W₁ → (∃ W, SameOn S W₁ W ∧ failure W) → ∃ inputs outputs,
      inputs ⊆ ofKind a h true \ (B.ports ∪ known W₁ S) ∧ outputs ⊆ ofKind a h false \ (B.ports ∪ known W₁ S) ∧
      a ^ (g + (d + 1)) ≤ #inputs * #outputs ∧
      ∀ W, SameOn S W₁ W → ∀ x ∈ inputs, W.mate x ∈ outputs → ¬failure W) :
    Rare a (given B.ports W₀) k failure := by
  refine (search.pr_le good (c := 1 / (a : ℝ) ^ d) (by positivity) fun W₁ agree isGood => ?_).trans
    (add_le_inv_pow X.two_le (inv_pow_anti X.two_le lt) likely)
  have same (W) (mem : W ∈ (given (B.ports ∪ known W₁ S) W₁).support) : SameOn S W₁ W :=
    search.sameOn (agree_of_mem_given mem)
  by_cases possible : ∃ W, SameOn S W₁ W ∧ failure W
  case neg =>
    rw [Law.pr_eq_zero_iff.2 fun W mem fails => possible ⟨W, same W mem, fails⟩]
    positivity
  obtain ⟨inputs, outputs, free, free', many, wire⟩ := sets W₁ isGood possible
  have m_pos : (0 : ℝ) < (h * a : ℕ) := Nat.cast_pos.2 ((Nat.pow_pos (by have := X.two_le; omega)).trans_le X.pow_le)
  have fraction : (#outputs : ℝ) / (h * a : ℕ) ≤ 1 :=
    (div_le_one m_pos).2 (Nat.cast_le.2 ((card_le_card (free'.trans sdiff_subset)).trans (card_ofKind _).le))
  refine (Law.pr_mono_support _ fun W mem fails x inX inY => wire W (same W mem) x inX inY fails).trans ?_
  refine (pr_no_wire_le (X.closed.reveal agree (mateClosed_known W₁ S)) free free').trans ?_
  refine (Real.one_sub_pow_le_exp_neg_mul fraction _).trans (X.exp_le (neg_le_neg ?_))
  rw [← mul_div_assoc, le_div_iff₀ m_pos]
  exact_mod_cast (mul_le_pow X.two_le (le_refl (a ^ g)) X.le_pow le_rfl).trans many

/-- A search of a small fraction of all columns is very unlikely to arrive at a fraction `1 / a` of a set of free
ports. -/
theorem few_used {K O : Finset (Socket a h)} {W₁ : Wiring a h} {n : ℕ} (closed : MateClosed W₁ K)
    (search : B'.IsSearch S) (free : ∀ x ∈ O, x ∉ K) (avoids : ∀ W, Agree K W₁ W → ∀ α ∈ S, α.departure W ∉ O)
    (few_revealed : #K ≤ a ^ (d - g)) (few : #S ≤ a ^ (d - g)) (size : #O ≤ a ^ (n + 1)) (lt : g < n) :
    Rare a (given K W₁) d fun W => a ^ n ≤ #(O ∩ known W S) := by
  have := X.levels
  have two : 2 ≤ a ^ 1 := (pow_one a).symm ▸ X.two_le
  have m_pos : (0 : ℝ) < (h * a : ℕ) := Nat.cast_pos.2 ((Nat.pow_pos (by have := X.two_le; omega)).trans_le X.pow_le)
  have room : #K + #S * 2 ≤ a ^ (d - 1) :=
    add_le_pow X.two_le few_revealed (mul_le_pow X.two_le few two le_rfl) (by omega)
  have moment := Seed.ex_exp_used closed search free avoids ((mul_le_pow X.two_le two room (by omega)).trans X.pow_le)
  have mean : (#S : ℝ) * (4 * #O / (h * a : ℕ)) ≤ (a ^ (n - 1) : ℕ) := by
    have four : 4 ≤ a ^ 2 := mul_le_pow X.two_le two two le_rfl
    have product : #S * (4 * #O) ≤ a ^ (n - 1 + d) :=
      mul_le_pow X.two_le few (mul_le_pow X.two_le four size le_rfl) (by omega)
    rw [← mul_div_assoc, div_le_iff₀ m_pos]
    exact_mod_cast product.trans ((pow_add a (n - 1) d).trans_le (Nat.mul_le_mul_left _ X.pow_le))
  have gap : ((a ^ (n - 1) : ℕ) : ℝ) + (a ^ g : ℕ) ≤ (a ^ n : ℕ) := by
    exact_mod_cast add_le_pow X.two_le (le_refl (a ^ (n - 1))) (le_refl (a ^ g)) (k := n) (by omega)
  have markov := (given K W₁).pr_ge_le (φ := fun W => Real.exp #(O ∩ known W S)) (fun _ => (Real.exp_pos _).le)
    (Real.exp_pos (a ^ n : ℕ))
  refine Rare.imp (markov.trans ?_) fun W many => Real.exp_le_exp.2 (Nat.cast_le.2 many)
  grw [moment, ← Real.exp_nat_mul, ← Real.exp_sub]
  exact X.exp_le (by linarith)

end Setting
end RandomWiring.Exploration
