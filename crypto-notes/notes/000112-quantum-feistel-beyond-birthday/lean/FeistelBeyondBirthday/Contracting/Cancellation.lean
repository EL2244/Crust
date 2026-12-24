import FeistelBeyondBirthday.Contracting.Pieces
import Shared.Probability.Independence

/-! # A bias needs every plaintext to collide (Section 3.1; Lemma 9.5, Step 1)

The network has `ℓ + (n + 1)` rounds, and round `ℓ + i` generates word `i` of the ciphertext. Take a piece of a test whose last word in
block `a` is word `i`. If plaintext `a` reads an entry alone in round `ℓ + i`, that word is fresh and random, and the piece averages
to zero. -/

noncomputable section
namespace FeistelBeyondBirthday.Contracting
open Equiv Finset Function

variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] {n ℓ t D : ℕ} {φ : (Fin t → Block G n) → ℝ}
  {X : Fin t → Block G n} {a : Fin t} {i : Fin (n + 1)} {tables : Fin (ℓ + (n + 1)) → Law (Table G n)}
  {good : (Fin (ℓ + (n + 1)) → Table G n) → Prop}

/-- Plaintext `a` of the tuple `X` collides with another one in round `h`. -/
def Colliding {r : ℕ} (key : Fin r → Table G n) (X : Fin t → Block G n) (a : Fin t) (h : ℕ) : Prop :=
  ∃ a' ≠ a, input key h (X a') = input key h (X a)

/-- Adding `g` to an entry that plaintext `a` reads alone adds `g` to its word, and changes nothing else that the piece looks at. -/
theorem apply_add_to_entry (ends : EndsAt a i φ) {key : Fin (ℓ + (n + 1)) → Table G n} (alone : ¬Colliding key X a (ℓ + i)) (g : G) :
    φ (network contractingRound (update key (Fin.natAdd ℓ i) (key (Fin.natAdd ℓ i) + Pi.single (input key (ℓ + i) (X a)) g)) ∘ X) =
      φ (network contractingRound key ∘ X + oneWord a i g) := by
  set key' := update key (Fin.natAdd ℓ i) (key (Fin.natAdd ℓ i) + Pi.single (input key (ℓ + i) (X a)) g) with hkey'
  have others (a') (ne : a' ≠ a) : network contractingRound key' (X a') = network contractingRound key (X a') :=
    state_apply_congr (fun j => by
      by_cases hj : j = Fin.natAdd ℓ i
      · have : input key (ℓ + i) (X a') ≠ input key (ℓ + i) (X a) := fun h => alone ⟨a', ne, h⟩
        simp [hkey', hj, this]
      · rw [hkey', update_of_ne hj]) le_rfl
  have word (key : Fin (ℓ + (n + 1)) → Table G n) (j : Fin (n + 1)) :
      network contractingRound key (X a) j = state key (ℓ + j) (X a) 0 + key (Fin.natAdd ℓ j) (input key (ℓ + j) (X a)) :=
    (state_shift le_rfl (by omega) (by simp; omega) _).trans (state_succ_last (Fin.natAdd ℓ j).2 _)
  let y := network contractingRound key' (X a) - (network contractingRound key (X a) + Pi.single i g)
  have later (j) : y j = 0 ∨ Ignores a j φ := (le_or_gt j i).imp (fun le => by
    have same : state key' (ℓ + j) = state key (ℓ + j) :=
      firstRounds_congr _ fun h hh => update_of_ne (by rintro rfl; simp at hh; omega) ..
    simp only [y, Pi.sub_apply, Pi.add_apply, word, input, same]
    by_cases eq : j = i <;> simp [hkey', eq, input, add_assoc]) (ends.2 j)
  rw [← apply_add_single later (_ + oneWord a i g)]
  refine congrArg φ (funext fun a' => ?_)
  by_cases eq : a' = a <;> simp [oneWord, eq, others, y]

/-- On an event that is known before round `ℓ + i` and leaves plaintext `a` alone there, the piece averages to zero. -/
theorem ex_alone_eq_zero (indep : ∀ j, (tables j).KWiseUniform D) (hD : t ≤ D) (ends : EndsAt a i φ)
    (E : (Fin (ℓ + (n + 1)) → Table G n) → Prop) [DecidablePred E] (known : DependsOn E {j | j.val < ℓ + i})
    (alone : ∀ key, E key → ¬Colliding key X a (ℓ + i)) :
    ((Law.pi tables).ex fun key => if E key then φ (network contractingRound key ∘ X) else 0) = 0 := by
  let j := Fin.natAdd ℓ i
  rw [Law.ex_pi_update _ j]
  refine (Law.ex_congr _ fun key => ?_).trans (Law.ex_const _ 0)
  have before (f) (h : Fin (ℓ + (n + 1))) (lt : h.val < ℓ + i) : update key j f h = key h :=
    update_of_ne (by rintro rfl; exact lt_irrefl _ lt) ..
  have iff (f) : E (update key j f) ↔ E key := (known (before f)).to_iff
  by_cases hE : E key
  swap
  · simp [iff, hE]
  let F (f : Table G n) := φ (network contractingRound (update key j f) ∘ X)
  -- The plaintexts read at most `D` entries of this table, so it may as well be uniform.
  have uniform : (tables j).map F = law F :=
    (indep j).map_eq_law (S := univ.image fun a => input key (ℓ + i) (X a)) (card_image_le.trans (by simpa)) fun f f' same =>
      congrArg φ (funext fun a => state_apply_congr (fun h => by
        by_cases eq : h = j
        · rw [eq, update_self, update_self]
          exact same _ (mem_image.2 ⟨a, mem_univ _, (congrFun (input_congr (before f')) _).symm⟩)
        · rw [update_of_ne eq, update_of_ne eq]) le_rfl)
  have fresh (f : Table G n) : ((unif G).ex fun g => F (f + Pi.single (input key (ℓ + i) (X a)) g)) = 0 := by
    refine (Law.ex_congr _ fun g => ?_).trans (ends.1 (network contractingRound (update key j f) ∘ X))
    simpa [F, j, input_congr (before f)] using apply_add_to_entry ends (alone _ ((iff f).2 hE)) g
  calc _ = (unif (Table G n)).ex F := by simpa [iff, hE] using congrArg (·.ex id) uniform
    _ = (unif G).ex fun g => (unif (Table G n)).ex fun f => F (f + Pi.single (input key (ℓ + i) (X a)) g) := by
      simp only [ex_unif_comp (law_add_right _) F, Law.ex_const]
    _ = 0 := by rw [Law.ex_comm]; simp [fresh]

open Classical in
/-- Only the keys under which every plaintext collides contribute to the mean of a piece. -/
theorem ex_eq_ex_colliding (indep : ∀ j, (tables j).KWiseUniform D) (hD : t ≤ D) (known : DependsOn good {j | j.val < ℓ})
    {i : Fin t → Fin (n + 1)} (ends : ∀ a, EndsAt a (i a) φ) (S : Finset (Fin t)) :
    ((Law.pi tables).ex fun key => if good key then φ (network contractingRound key ∘ X) else 0) =
      (Law.pi tables).ex fun key =>
        if good key ∧ ∀ a ∈ S, Colliding key X a (ℓ + i a) then φ (network contractingRound key ∘ X) else 0 := by
  induction S using Finset.induction_on_max_value i with
  | empty => simp
  | insert a S _ last ih =>
    have colliding {key key' : Fin (ℓ + (n + 1)) → Table G n} (same : ∀ j : Fin _, j.val < ℓ + i a → key j = key' j) {a'}
        (le : i a' ≤ i a) : Colliding key X a' (ℓ + i a') ↔ Colliding key' X a' (ℓ + i a') := by
      rw [Colliding, Colliding, input_congr fun j _ => same j (by omega)]
    have alone := ex_alone_eq_zero (X := X) indep hD (ends a)
      (fun key => (good key ∧ ∀ a ∈ S, Colliding key X a (ℓ + i a)) ∧ ¬Colliding key X a (ℓ + i a))
      (fun key key' same => by
        simp only [known fun j hj => same j (Nat.lt_add_right _ hj), colliding same le_rfl,
          forall₂_congr fun a' ha' => colliding same (last a' ha')]) fun _ h => h.2
    rw [ih, ← sub_eq_zero, ← Law.ex_sub]
    refine (Law.ex_congr _ fun key => ?_).trans alone
    by_cases h : Colliding key X a (ℓ + i a) <;> simp [h]

/-- **The bias is at most the probability that every plaintext collides**, up to a factor `n + 1` for each. -/
theorem biasAtMost_of_pr_colliding_le (indep : ∀ j, (tables j).KWiseUniform D) (hD : t ≤ D) (known : DependsOn good {j | j.val < ℓ})
    (pos : 0 < (Law.pi tables).pr good) {P : ℝ} (hP : 0 ≤ P)
    (rare : ∀ X : Fin t → Block G n, X.Injective → ∀ i : Fin t → Fin (n + 1),
      (((Law.pi tables).cond good).pr fun key => ∀ a, Colliding key X a (ℓ + i a)) ≤ P) :
    BiasAtMost (((Law.pi tables).cond good).map (network contractingRound)) t ((n + 1) ^ t * P) := by
  classical
  set keys := (Law.pi tables).cond good with hkeys
  set μ := keys.map (network contractingRound)
  let K : ((Fin t → Block G n) → ℝ) →+ (Fin t → Block G n) → ℝ :=
    .mk' (fun φ X => if X.Injective then transition μ φ X else 0) fun φ ψ => funext fun X => by
      by_cases h : X.Injective <;> simp [h, transition, Law.ex_add]
  intro φ test
  have agree : transition μ φ = K φ := funext fun X => (ite_eq_left_iff.2 fun h => ((test.transition μ).eq_zero X h).symm).symm
  rw [agree]
  refine shrinks_of_pieces (K := K) hP (fun i φ ends => ?_) test
  have row (X) : K φ X ^ 2 ≤ P * μ.ex fun π => φ (π ∘ X) ^ 2 := by
    have nonneg := μ.ex_nonneg (fun π => φ (π ∘ X) ^ 2) fun _ => sq_nonneg _
    by_cases hX : X.Injective
    swap
    · simpa [K, hX] using mul_nonneg hP nonneg
    have : K φ X = keys.ex fun key =>
        (if ∀ a, Colliding key X a (ℓ + i a) then 1 else 0) * φ (network contractingRound key ∘ X) := by
      refine (ite_eq_left hX).trans ?_
      rw [transition, Law.ex_map, hkeys, Law.ex_cond pos, Law.ex_cond pos, ex_eq_ex_colliding indep hD known ends univ]
      simp [ite_and]
    rw [this]
    refine (keys.ex_mul_sq_le _ _).trans (mul_le_mul_of_nonneg_right (le_of_eq_of_le ?_ (rare X hX i)) nonneg)
    rw [Law.pr_eq]
    exact keys.ex_congr fun _ => by split_ifs <;> norm_num
  refine (sum_le_sum fun X _ => row X).trans_eq ?_
  rw [← mul_sum, ← μ.ex_sum, μ.ex_congr fun π => sum_perm_comp π fun X => φ X ^ 2, μ.ex_const]

end FeistelBeyondBirthday.Contracting
