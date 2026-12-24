import SmallMemory.Attacks.Reachable
import SmallMemory.Seed.OneRound

/-!
# Each name is in at most one row

The shuffle is a permutation, whatever its coins. So a search for `k` names has at most `k` wanted rows.
-/

noncomputable section
namespace SmallMemory.Attacks.Grover
open Finset
variable {M : ℕ}

theorem stage_injective (coins : ShuffleCoins) : ∀ rounds, Function.Injective (stage coins M rounds)
  | 0 => Function.injective_id
  | r + 1 => (SwapOrNot.involutive _ _).injective.comp (stage_injective coins r)

theorem shuffle_lt (coins : ShuffleCoins) (rounds : ℕ) {x : ℕ} (hx : x < M) : shuffle coins rounds M x < M := by
  induction M using Nat.strong_induction_on generalizing x with | _ M ih
  have : NeZero M := ⟨by omega⟩
  rw [shuffle]
  split_ifs with again
  · exact (ih _ (by omega) again).trans_le (Nat.div_le_self _ _)
  · exact ZMod.val_lt _

theorem shuffle_injective (coins : ShuffleCoins) (rounds : ℕ) {x y : ℕ} (hx : x < M) (hy : y < M)
    (e : shuffle coins rounds M x = shuffle coins rounds M y) : x = y := by
  induction M using Nat.strong_induction_on generalizing x y with | _ M ih
  have : NeZero M := ⟨by omega⟩
  have landed : (stage coins M rounds x).val = (stage coins M rounds y).val := by
    rw [shuffle.eq_1 _ _ M x, shuffle.eq_1 _ _ M y] at e
    split_ifs at e with again again' again'
    · exact ih _ (by omega) again again' e
    · exact absurd (e ▸ shuffle_lt coins rounds again) again'
    · exact absurd (e ▸ shuffle_lt coins rounds again') again
    · exact e
  simpa [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] using
    congrArg ZMod.val (stage_injective coins rounds (ZMod.val_injective M landed))

variable {n h t k : ℕ} {τ : Transcript n h}

/-- The contents that have one of the given names. -/
def named (names : Fin k → ZMod (size n h (t + 1))) : Set (Content n h t) := {c | ∃ x y, c = some (names x, y)}

theorem card_named_le (r : Run τ) (v : ℕ) (names : Fin k → ZMod (size n h (t + 1))) [DecidablePred (· ∈ named names)] :
    #{i | r.content t v i ∈ named names} ≤ k := by
  refine (card_le_card_of_injOn (t := univ.image names) (r.secrets.name t v) (fun i hi => ?_) fun i _ j _ e => ?_).trans
    (card_image_le.trans (by simp))
  · obtain ⟨x, y, found⟩ := (mem_filter.1 hi).2
    exact mem_image.2 ⟨x, mem_univ x, by unfold Run.content at found; grind⟩
  · have row (i : ZMod (size n h t)) : i.val < size n h (t + 1) := i.val_lt.trans_le (size_le_size_succ t)
    have same := congrArg ZMod.val e
    simp only [Run.secrets, Secrets.ofSeed, ZMod.val_natCast, Nat.mod_eq_of_lt (shuffle_lt _ _ (row _))] at same
    exact ZMod.val_injective _ (shuffle_injective _ _ (row i) (row j) same)

end SmallMemory.Attacks.Grover
