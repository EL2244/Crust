import WalkingOut.SmallMemory.Turns
import Shared.Probability.Triangular

/-!
# Each coin is drawn in the turn that first uses it

Of the fresh coins of a turn, the speaker uses only a few. Together, the coins that are used are one key bit and one set
of coins for each run. They are as uniform as if they had all been drawn at the start.
-/

noncomputable section
namespace WalkingOut.InSequence
variable {F : Type} [Field F] {n k N : ℕ}

/-- The number of round `t` of run `j`. Bob's turn has twice this number, and Alice's is the one after. -/
def roundNumber (k j t : ℕ) : ℕ := (k + 2) * j + t

theorem roundNumber_eq (j : Fin N) (t : Fin (k + 2)) : roundNumber k j t = finProdFinEquiv (j, t) := Nat.add_comm ..

theorem roundNumber_mod (j : ℕ) {t : ℕ} (lt : t < k + 2) : roundNumber k j t % (k + 2) = t := by
  rw [roundNumber, Nat.mul_add_mod, Nat.mod_eq_of_lt lt]

/-! ## The coins that are used -/

/-- Bob draws his key bit in the very first turn. -/
def keyBit (ω : ℕ → Fresh F n k) : Bool := (ω 0).1

/-- In run `j`, Alice draws her bit in round 0, and the masks of each round in that round. -/
def alicesCoins (ω : ℕ → Fresh F n k) (j : ℕ) : Bool × AliceMasks F n k :=
  let drawn (t : ℕ) := (ω (2 * roundNumber k j t + 1)).2.1
  ((drawn 0).1, fun t => (drawn t).2 t)

/-- Bob draws the base code and his plan in round 0, each mask in its own round, and Dummy's coin at the end. -/
def bobsCoins (ω : ℕ → Fresh F n k) (j : ℕ) : BobCoins F n k :=
  let drawn (t : ℕ) := (ω (2 * roundNumber k j t)).2.2
  let (A, plan, _, _) := drawn 0
  let (_, _, _, coin) := drawn (k + 1)
  (A, plan, fun t => let (_, _, g, _) := drawn t; g t, coin)

/-! ## They are uniform -/

section
variable {I J X Y : Type} [Finite I] [Finite J] [Finite X] [Nonempty X] [Finite Y] [Nonempty Y]

variable (X) in
/-- From many uniform tables, each entry may be taken from a different one. -/
theorem law_choose_entries (pick : J → I) : (law fun (drawn : I → J → X) t => drawn (pick t) t) = unif (J → X) :=
  (law_equiv (.curry I J X) _).symm.trans (law_restrict (e := fun t => (pick t, t)) fun _ _ => congrArg Prod.snd)

variable (X) in
theorem law_choose_one (i : I) : (law fun drawn : I → X => drawn i) = unif X := law_apply (K := fun _ => X) i

/-- Within a run, a turn is given by a round and a speaker, and different runs have different turns. So if the coins of
one run are uniform, those of all `N + 1` runs are uniform and independent, also of the key bit. -/
theorem law_choose_runs {choice : (Fin (k + 2) × Fin 2 → X) → Y} (uniform : law choice = unif Y) (N : ℕ) :
    ((coinsOfTurns (Bool × X) (2 * ((N + 1) * (k + 2)))).map fun ω =>
      ((ω 0).1, fun j : Fin (N + 1) => choice fun (t, speaker) => (ω (2 * roundNumber k j t + speaker)).2)) =
      unif (Bool × (Fin (N + 1) → Y)) := by
  let turn : Fin (N + 1) × Fin (k + 2) × Fin 2 → ℕ := fun (j, t, speaker) => 2 * roundNumber k j t + speaker
  have distinct : turn.Injective := by
    rintro ⟨j, t, speaker⟩ ⟨j', t', speaker'⟩ same
    simp only [turn, roundNumber_eq] at same
    obtain ⟨rfl, rfl⟩ : j = j' ∧ t = t' := Prod.mk.inj (finProdFinEquiv.injective (by omega))
    rw [show speaker = speaker' by omega]
  have early (i) : turn i < 2 * ((N + 1) * (k + 2)) := by
    simp only [turn, roundNumber_eq]
    omega
  have all_runs := (law_equiv (.curry (Fin (N + 1)) _ X) _).trans (law_pi_unif fun _ => uniform)
  rw [← law_family_pair (law_choose_one Bool (0, 0, 0)) all_runs, ← unif_map, ← coinsOfTurns_map distinct early]
  rfl

end

/-- **The coins that are used are uniform and independent,** since each comes from one turn. -/
theorem coins_are_uniform [Finite F] (N : ℕ) : ((coinsOfTurns (Fresh F n k) (2 * ((N + 1) * (k + 2)))).map fun ω =>
    (keyBit ω, fun j : Fin (N + 1) => (alicesCoins ω j, bobsCoins ω j))) = unif _ := by
  let bob (t : Fin (k + 2)) : Fin (k + 2) × Fin 2 := (t, 0)
  let alice (t : Fin (k + 2)) : Fin (k + 2) × Fin 2 := (t, 1)
  have a := law_choose_one Bool (alice 0)
  have h := law_choose_entries (MoveIndex F n → Mask F n) fun t : Fin (k + 1) => alice t.castSucc
  have A := law_choose_one (Matrix (Fin k) (Fin (n - k)) F) (bob 0)
  have plan := law_choose_one (BobPlan k) (bob 0)
  have g := law_choose_entries (Mask F n) fun t : Fin (k + 1) => bob t.castSucc
  have coin := law_choose_one Bool (bob (.last _))
  -- These six are taken from different components of the fresh coins, so they are independent.
  have hers := law_family_pair a h
  have his := law_family_pair A (law_family_pair plan (law_family_pair g coin))
  have one_run := law_family_pair hers his
  exact law_choose_runs one_run N

end WalkingOut.InSequence
