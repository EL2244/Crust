import RigidMatrices.Universal.Positions

/-!
# Look-up tables

A table is an array of keys and an array of values. A look-up is correct if its pair of key and value occurs in the
table, which the network can check. The table is a function if its keys increase, and this too is checked by look-ups.
-/

namespace RigidMatrices

open Finset Position

/-- A number at each position. -/
abbrev Words (μ ν : ℕ) : Type := Position μ ν → ℕ

namespace Words

variable {μ ν b : ℕ} {keys : Words μ ν}

/-- The numbers have `b` bits. -/
def Fit (b : ℕ) (X : Words μ ν) : Prop := ∀ x, X x < 2 ^ b

/-- Each pair of a question and its answer occurs in the table. -/
def LookUp (keys values questions answers : Words μ ν) : Prop := ∀ x, ∃ z, keys z = questions x ∧ values z = answers x

/-- Each key is larger than the one before it. -/
def Increasing (keys : Words μ ν) : Prop := ∀ z x, number z + 1 = number x → keys z < keys x

/-- With increasing keys, all look-ups are answered by one function. -/
theorem Increasing.exists_function (increasing : Increasing keys) (values : Words μ ν) :
    ∃ f : ℕ → ℕ, ∀ {questions answers}, LookUp keys values questions answers → ∀ x, answers x = f (questions x) := by
  have lt (z : Position μ ν) (gap : ℕ) : ∀ x, number z + gap + 1 = number x → keys z < keys x := by
    induction gap with
    | zero => exact increasing z
    | succ gap ih =>
      intro x e
      have before := number_ofNat (μ := μ) (ν := ν) (c := number z + gap + 1) (by have := number_lt x; omega)
      exact (ih _ before.symm).trans (increasing _ x (by omega))
  have injective : Function.Injective keys := fun z x e => number_injective <| by
    have := lt z (number x - number z - 1) x
    have := lt x (number z - number x - 1) z
    omega
  refine ⟨Function.extend keys values 0, fun h x => ?_⟩
  obtain ⟨z, key, value⟩ := h x
  rw [← key, ← value, injective.extend_apply]

/-- Any function has a table that answers a given set of questions, if these are no more than the positions. -/
theorem exists_keys (wide : μ + 2 * ν ≤ b) (asked : Finset ℕ) (small : ∀ a ∈ asked, a < 2 ^ b)
    (few : #asked ≤ 2 ^ (μ + 2 * ν)) :
    ∃ keys : Words μ ν, Fit b keys ∧ Increasing keys ∧ ∀ (f : ℕ → ℕ) {questions answers : Words μ ν},
      (∀ x, questions x ∈ asked ∧ answers x = f (questions x)) → LookUp keys (f ∘ keys) questions answers := by
  obtain ⟨all, contains, within, card⟩ := exists_subsuperset_card_eq (t := range (2 ^ b))
    (fun a h => mem_range.2 (small a h)) few (by simpa using Nat.pow_le_pow_right Nat.two_pos wide)
  refine ⟨fun x => all.orderEmbOfFin card ⟨number x, number_lt x⟩,
    fun x => mem_range.1 (within (orderEmbOfFin_mem ..)),
    fun z x e => (all.orderEmbOfFin card).strictMono (Fin.mk_lt_mk.2 (by omega)), fun f questions answers h x => ?_⟩
  obtain ⟨i, e⟩ : questions x ∈ Set.range (all.orderEmbOfFin card) := by
    rw [range_orderEmbOfFin]
    exact contains (h x).1
  exact ⟨ofNat i, by simp [number_ofNat i.2, e, (h x).2]⟩

/-- To see that the keys increase, look up the previous key at each position. The equations on `step` say that it is
0 at the first position and 1 at all others. -/
theorem increasing_iff (wide : μ + 2 * ν ≤ b) (fit : Fit b keys) :
    Increasing keys ↔ ∃ index, Fit b index ∧ ∃ step, Fit b step ∧ ∃ before, Fit b before ∧ ∃ key, Fit b key ∧
      ∃ above, Fit b above ∧ ∃ gap, Fit b gap ∧ index = (fun x => number x % 2 ^ (μ + 2 * ν)) ∧
        step * index = index ∧ before + step = index ∧
          LookUp index keys before key ∧ key + step = above ∧ above + gap = keys := by
  have small (x : Position μ ν) : number x < 2 ^ b := (number_lt x).trans_le (Nat.pow_le_pow_right Nat.two_pos wide)
  simp only [Nat.mod_eq_of_lt (number_lt _)]
  constructor
  · intro increasing
    let back (x : Position μ ν) : Position μ ν := ofNat (number x - 1)
    have number_back x : number (back x) = number x - 1 := number_ofNat (by have := number_lt x; omega)
    have le x : keys (back x) + min 1 (number x) ≤ keys x := by
      have := increasing (back x) x
      have := fun e => congrArg keys (number_injective (a₁ := back x) (a₂ := x) e)
      have := number_back x
      omega
    refine ⟨number, small, fun x => min 1 (number x), fun x => (min_le_right ..).trans_lt (small x),
      fun x => number (back x), fun _ => small _, fun x => keys (back x), fun _ => fit _,
      _, fun x => (le x).trans_lt (fit x),
      fun x => keys x - (keys (back x) + min 1 (number x)), fun x => (Nat.sub_le ..).trans_lt (fit x), rfl,
      funext fun x => ?_, funext fun x => ?_, fun x => ⟨back x, rfl, rfl⟩, rfl,
      funext fun x => Nat.add_sub_of_le (le x)⟩
    · rcases Nat.eq_zero_or_pos (number x) with h | h
      · simp [h]
      · simp [min_eq_left (show 1 ≤ number x from h)]
    · simp only [Pi.add_apply, number_back]; omega
  · rintro ⟨_, -, step, -, before, -, key, -, _, -, gap, -, rfl, one, previous, lookUp, rfl, sum⟩ z x e
    have one : step x = 1 := Nat.eq_of_mul_eq_mul_right (m := number x) (by omega) (by simpa using congrFun one x)
    have previous : before x + step x = number x := congrFun previous x
    have sum : key x + step x + gap x = keys x := congrFun sum x
    obtain ⟨z', (same : number z' = _), value⟩ := lookUp x
    obtain rfl : z' = z := number_injective (by omega)
    omega

end Words

end RigidMatrices
