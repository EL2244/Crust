import CostOfPrivacy.Statements
import CostOfPrivacy.Counting.AlmostAll

/-!
# Short messages suffice for weak privacy (Section 12)

In both protocols the common randomness is a guess `w` at the input, with an arbitrary tuple `v` of messages that
decodes to `f w`. A party whose input was guessed sends its message from `v`, so every tuple with the right output is
possible. The other parties must overrule them, whatever `v` is.
-/

noncomputable section

namespace CostOfPrivacy

open Finset

namespace WeakPrivacy

variable {k n : ℕ}

/-- Any way for the parties to overrule a wrong guess gives a weakly private protocol. -/
theorem exists_weaklyPrivate {M : Type} [Fintype M] {f : Fn k n} {bits : ℕ} (size : Fintype.card M = 2 ^ bits)
    (dec : (Fin k → M) → Bit) (object : Inputs k n → (Fin k → M) → Fin k → Str n → M) (some : ∃ w v, dec v = f w)
    (overrule : ∀ w v x, x ≠ w → dec (fun i => if x i = w i then v i else object w v i (x i)) = f x) :
    ∃ π : PSM k n, π.WeaklyPrivate f ∧ ∀ i, π.length i = bits := by
  let guesses : Finset (Inputs k n × (Fin k → M)) := {r | dec r.2 = f r.1}
  let π : PSM k n :=
    { Msg := fun _ => M, Rand := _, dec
      rand := unifOn guesses (let ⟨w, v, h⟩ := some; ⟨(w, v), mem_filter.2 ⟨mem_univ _, h⟩⟩)
      enc := fun i y r => if y = r.1 i then r.2 i else object r.1 r.2 i y }
  have possible (x) (u : Fin k → M) : u ∈ (π.messages x).support ↔ dec u = f x := by
    refine Law.mem_support_map.trans ?_
    simp only [π, support_unifOn, guesses, mem_filter, mem_univ, true_and]
    refine ⟨?_, fun h => ⟨(x, u), h, funext fun i => ite_eq_left rfl⟩⟩
    rintro ⟨⟨w, v⟩, h, rfl⟩
    by_cases guessed : x = w
    · simpa [guessed] using h
    · exact overrule w v x guessed
  refine ⟨π, ⟨fun x => (Law.pr_eq_zero_iff.2 fun u hu => not_not.2 ((possible x u).1 hu)).le, fun x x' h => ?_⟩,
    fun i => ?_⟩
  · exact Finset.ext fun u => (possible x u).trans (h ▸ possible x' u).symm
  · simp [PSM.length, π, Nat.card_eq_fintype_card, size]

/-! ## A tournament among many parties

The message of party `i` is a pair `(c, z)` of `k`-bit strings. The bit `c j` is its penny against party `j`, and the
spare place `c i` holds the bit that the paper calls `bᵢ`. -/

/-- Party `i` wins at matching pennies against party `j`. The earlier of the two wants the pennies to match. -/
abbrev Beats (v : Fin k → Str k × Str k) (i j : Fin k) : Prop := (v i).1 j = (v j).1 i + if i < j then 0 else 1

theorem not_beats {v : Fin k → Str k × Str k} {i j : Fin k} (h : Beats v i j) : ¬Beats v j i := by
  revert h
  unfold Beats
  rcases lt_trichotomy i j with lt | rfl | lt
  · rw [ite_eq_left lt, ite_eq_right lt.not_gt]; exact (by decide : ∀ a b : Bit, a = b + 0 → ¬b = a + 1) _ _
  · simp
  · rw [ite_eq_left lt, ite_eq_right lt.not_gt]; exact (by decide : ∀ a b : Bit, a = b + 1 → ¬b = a + 0) _ _

/-- A party with the most wins belongs to every nonempty team that beats all the rest. -/
theorem exists_winner (hk : 0 < k) (v : Fin k → Str k × Str k) :
    ∃ winner, ∀ Team : Fin k → Prop, (∃ i, Team i) → (∀ i j, Team i → ¬Team j → Beats v i j) → Team winner := by
  let wins (i : Fin k) : Finset (Fin k) := {j | Beats v i j}
  have mem {i j} : j ∈ wins i ↔ Beats v i j := mem_filter.trans (and_iff_right (mem_univ _))
  obtain ⟨winner, -, most⟩ := exists_max_image univ (fun i => #(wins i)) ⟨⟨0, hk⟩, mem_univ _⟩
  refine ⟨winner, fun Team ⟨i, hi⟩ beats => by_contra fun outside => (most i (mem_univ i)).not_gt ?_⟩
  refine card_lt_card ⟨fun j hj => ?_, fun sub => ?_⟩
  · exact mem.2 (beats i j hi fun inside => not_beats (mem.1 hj) (beats j winner inside outside))
  · have self := mem.1 (sub (mem.2 (beats i winner hi outside)))
    exact not_beats self self

/-! ## One game between two parties -/

/-- A bit of one's own, a copy of the other party's bit, a penny, a proposed output, and an input. -/
abbrev Message (n : ℕ) := Bit × Bit × Bit × Bit × Str n

/-- The referee believes the winner of the pennies if it knows the other party's bit, and otherwise uses the inputs. -/
def referee (f : Fn 2 n) : Message n → Message n → Bit
  | (b₁, b₁', c₁, g₁, z₁), (b₂, b₂', c₂, g₂, z₂) =>
    if c₁ = c₂ then (if b₁' = b₂ then g₁ else f ![z₁, z₂]) else if b₂' = b₁ then g₂ else f ![z₁, z₂]

/-- What Alice and Bob send on an input `z` that differs from the guess `w`. -/
def objections (f : Fn 2 n) (w : Inputs 2 n) (z : Str n) : Message n → Message n → Fin 2 → Message n
  | (b₁, _, c₁, _), (b₂, _, c₂, _) => ![(b₁ + 1, b₂, c₂, f ![z, w 1], z), (b₂ + 1, b₁, c₁ + 1, f ![w 0, z], z)]

end WeakPrivacy

open WeakPrivacy

/-- **Proposition 12.1.** The parties that object beat all the others, so the winner is one of them. -/
theorem weak_privacy_many_parties : WeakPrivacyManyParties := by
  intro k f hk
  choose winner wins using exists_winner hk
  let dec (v : Fin k → Str k × Str k) : Bit := f fun i _ => (v i).1 i + (v (winner v)).2 i
  let object (w : Inputs k 1) (v : Fin k → Str k × Str k) (i : Fin k) (_ : Str 1) : Str k × Str k :=
    (fun j => (v j).1 i + if i < j then 0 else 1, fun j => (v j).1 j + w j 0)
  rw [show (2 * k : ℝ) = (k + k : ℕ) by push_cast; ring]
  refine exists_weaklyPrivate (by rw [Fintype.card_prod, card_str, pow_add]) dec object ⟨_, 0, rfl⟩ fun w v x ne => ?_
  obtain ⟨u, sent⟩ : ∃ u, u = fun i => if x i = w i then v i else object w v i (x i) := ⟨_, rfl⟩
  have agrees {i} (h : x i = w i) : u i = v i := (congrFun sent i).trans (ite_eq_left h)
  have objects {i} (h : x i ≠ w i) : u i = object w v i (x i) := (congrFun sent i).trans (ite_eq_right h)
  have champion : x (winner u) ≠ w (winner u) := wins u (fun i => x i ≠ w i) (Function.ne_iff.1 ne) fun i j hi hj => by
    rw [Beats, objects hi, agrees (not_not.1 hj)]
  rw [← sent]
  refine congrArg f (funext fun i => ?_)
  rw [objects champion]
  by_cases h : x i = w i
  · rw [agrees h, h]
    exact (by decide : ∀ (b : Bit) (w : Str 1), (fun _ => b + (b + w 0)) = w) _ _
  · simp only [objects h, object, lt_irrefl, ite_false]
    exact (by decide : ∀ (b : Bit) (x w : Str 1), x ≠ w → (fun _ => b + 1 + (b + w 0)) = x) _ _ _ h

/-- **Remark 12.2.** A lone objector wins and is believed. If both object, neither knows the other's bit. -/
theorem weak_privacy_two_parties : WeakPrivacyTwoParties := by
  intro n f
  rw [show (n + 4 : ℝ) = (n + 4 : ℕ) by push_cast; rfl]
  refine exists_weaklyPrivate (M := Message n) (by simp only [Fintype.card_prod, card_str, ZMod.card]; ring)
    (fun v => referee f (v 0) (v 1)) (fun w v i z => objections f w z (v 0) (v 1) i)
    ⟨0, fun _ => (0, 0, 0, f 0, 0), by simp [referee]⟩ fun w v x ne => ?_
  have eta : ![x 0, x 1] = x := FinVec.etaExpand_eq x
  by_cases alice : x 0 = w 0 <;> by_cases bob : x 1 = w 1
  · exact (ne (funext (Fin.forall_fin_two.2 ⟨alice, bob⟩))).elim
  · simp [referee, objections, ← alice, bob, eta]
  · simp [referee, objections, alice, ← bob, eta]
  · simp [referee, objections, alice, bob, eta]

end CostOfPrivacy
