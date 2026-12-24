import AdaptiveCoinFlipping.Main

/-!
# Players who keep private coins

Given the transcript, the honest players' coins are still independent. So an adversary cannot tell the protocol from
one in which every message is drawn afresh, from its distribution given the transcript.
-/

noncomputable section

namespace AdaptiveCoinFlipping

open Function

variable {n : ℕ} {M R : Type} {coins : Fin n → Law R} {i : Fin n} {f : R → M} {A : Adversary n M}

/-- The laws of the coins, given that `f` of player `i`'s coins is `a`. -/
def reveal (coins : Fin n → Law R) (i : Fin n) (f : R → M) (a : M) : Fin n → Law R :=
  update coins i ((coins i).cond (f · = a))

theorem mem_support_reveal {a : M} (ha : a ∈ ((coins i).map f).support) {j : Fin n} {x : R} :
    x ∈ (reveal coins i f a j).support ↔ x ∈ (coins j).support ∧ (j = i → f x = a) := by
  have possible : 0 < (coins i).pr (f · = a) := Law.mass_pos ha
  by_cases h : j = i <;> simp [reveal, h, Law.mem_support_cond possible]

/-- Drawing the coins is the same as drawing a message and then the coins given that message. -/
theorem pi_map_eq_bind_reveal {α : Type} (g : M → (Fin n → R) → α) :
    ((Law.pi coins).map fun r => g (f (r i)) r) =
      ((coins i).map f).bind fun a => (Law.pi (reveal coins i f a)).map (g a) := by
  refine Law.ext' fun φ => ?_
  rw [Law.ex_map, Law.ex_pi_update coins i, Law.ex_bind]
  simp only [reveal, Law.pi_update, Law.bind_map, Law.ex_bind, update_self]
  rw [((coins i).map f).ex_comm]
  exact Law.ex_congr _ fun r => ((coins i).ex_ex_cond f fun a x => φ (g a (update r i x))).symm

namespace PrivateCoinProtocol

/-- The protocol whose `μ_h` is the distribution of the honest message given `h`. -/
def memoryless : PrivateCoinProtocol n M R → (coins : Fin n → Law R) → Protocol n M
  | output b, _ => .output b
  | message i f next, coins => .message i ((coins i).map f) fun a => (next a).memoryless (reveal coins i f a)

/-- An adversary obtains the same outcome from both protocols. The coins of corrupted players do not matter. -/
theorem outcome_memoryless (P : PrivateCoinProtocol n M R) {coins coins' : Fin n → Law R} {h : List M}
    (agree : ∀ j ∉ A.corrupted h, coins' j = coins j) :
    (P.memoryless coins').outcome A h = (Law.pi coins).map fun r => (P.run A r h).2 := by
  induction P generalizing coins coins' h with
  | output b => exact (Law.map_const _ b).symm
  | message i f next ih =>
    have agree' (a j) (hj : j ∉ A.corrupted (h ++ [a])) := agree j fun c => hj (A.stays_corrupted h a c)
    by_cases hi : i ∈ A.corrupted h <;> simp only [memoryless, Protocol.outcome, run, hi, ite_true, ite_false]
    · refine ih (A.send h) fun j hj => (update_of_ne ?_ _ _).trans (agree' _ j hj)
      rintro rfl
      exact hj (A.stays_corrupted h _ hi)
    · rw [pi_map_eq_bind_reveal fun a r => ((next a).run A r (h ++ [a])).2, agree i hi]
      refine Law.bind_congr _ fun a => ih a fun j hj => ?_
      by_cases e : j = i <;> simp [reveal, e, agree i hi, agree' a j hj]

/-- If the memoryless protocol allows the adversary, then some honest coins explain each transcript under attack. -/
theorem exists_honest_coins [Nonempty M] (P : PrivateCoinProtocol n M R) {h : List M} {r : Fin n → R}
    (allowed : (P.memoryless coins).Allows A h) (hr : ∀ j ∉ A.corrupted h, r j ∈ (coins j).support) :
    ∃ r' ∈ (Law.pi coins).support, P.run A r h = P.run .idle r' h := by
  induction P generalizing coins h with
  | output b => exact (Law.pi coins).support_nonempty.imp fun _ mem => ⟨mem, rfl⟩
  | message i f next ih =>
    let a := if i ∈ A.corrupted h then A.send h else f (r i)
    have ha : a ∈ ((coins i).map f).support := by
      by_cases hi : i ∈ A.corrupted h
      · simpa only [a, ite_eq_left hi] using allowed.1 hi
      · exact Law.mem_support_map.2 ⟨r i, hr i hi, (ite_eq_right hi).symm⟩
    obtain ⟨r', hr', same⟩ := ih a (allowed.2 a ha) fun j hj =>
      have honest : j ∉ A.corrupted h := fun c => hj (A.stays_corrupted h a c)
      (mem_support_reveal ha).2 ⟨hr j honest, by rintro rfl; exact (ite_eq_right honest).symm⟩
    simp only [Law.mem_support_pi, mem_support_reveal ha] at hr'
    refine ⟨r', Law.mem_support_pi.2 fun j => (hr' j).1, same.trans ?_⟩
    rw [← (hr' i).2 rfl]
    rfl

end PrivateCoinProtocol

theorem main_theorem_private_coins : MainTheoremPrivateCoins := by
  intro n M R _ P coins ε hε half
  obtain ⟨b, A, allowed, few, wins⟩ := main_theorem n M (P.memoryless coins) ε hε half
  rw [P.outcome_memoryless fun _ _ => rfl] at wins
  exact ⟨b, A, fun r hr => P.exists_honest_coins allowed fun j _ => Law.mem_support_pi.1 hr j, few, wins⟩

end AdaptiveCoinFlipping
