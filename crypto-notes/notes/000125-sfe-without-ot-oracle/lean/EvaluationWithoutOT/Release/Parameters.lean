import EvaluationWithoutOT.Release.Security
import EvaluationWithoutOT.Release.Independence
import EvaluationWithoutOT.Release.Adjacent

/-!
# The length of the tags

A tag has about `4 log κ` bits. So one tag can be guessed in polynomial time, which lets Eve keep up with any protocol,
whereas all the tags of a party cannot, which makes our protocols private.
-/

noncomputable section
namespace EvaluationWithoutOT.Release
open Complexity Shared Filter

variable (r : ℕ → ℕ)

/-- The oracle for `2 r + 1` rounds. After its masked input, each party sends `r - 1` tags. -/
def forRounds (κ : ℕ) : Release Tile where
  tile := FiniteTable.universal
  B := (Nat.log 2 κ + 1) * 4
  n := min (r κ) κ - 1

abbrev services (κ : ℕ) : Service Word Request (Reply Tile) := (forRounds r κ).service

/-- Protocol 7.2 for the table `T`. -/
def protocolFor (T : FiniteTable) (κ : ℕ) : QueryProtocol (Query Request) (Answer (Reply Tile)) ℕ :=
  (forRounds r κ).protocol κ T.line T.value

/-! ## Sizes -/

theorem polyBounded_B : PolyBounded fun κ => (forRounds r κ).B := by unfold forRounds; fun_prop

theorem polyBounded_n : PolyBounded fun κ => (forRounds r κ).n := by unfold forRounds; fun_prop

theorem polySize_services : PolySize (services r) := polySize (polyBounded_B r) (polyBounded_n r)

theorem one_tag_easy : PolyBounded fun κ => 2 ^ (forRounds r κ).B := .const_pow 2 4 fun _ => (Nat.mul_comm ..).le

theorem pow_lt_two_pow_B (κ : ℕ) : κ ^ 4 < 2 ^ (forRounds r κ).B :=
  (Nat.pow_lt_pow_left (Nat.lt_pow_succ_log_self Nat.one_lt_two κ) (by decide)).trans_eq (pow_mul ..).symm

theorem lt_two_pow_B (κ : ℕ) : κ < 2 ^ (forRounds r κ).B :=
  (Nat.le_self_pow (by decide) κ).trans_lt (pow_lt_two_pow_B r κ)

theorem all_tags_hard {κ : ℕ} (two : 2 ≤ r κ) (le : r κ ≤ κ) :
    (κ ^ r κ) ^ 2 ≤ 2 ^ ((forRounds r κ).B * (forRounds r κ).n) :=
  calc (κ ^ r κ) ^ 2 ≤ (κ ^ 4) ^ (min (r κ) κ - 1) := by
        rw [← pow_mul, ← pow_mul]; exact Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ _ := (Nat.pow_le_pow_left (pow_lt_two_pow_B r κ).le _).trans_eq (pow_mul ..).symm

/-! ## Our protocols -/

theorem protocol_runs (T : FiniteTable) : (sessionsOracle (services r)).Runs Set.univ (protocolFor r T) :=
  runs T.line (polyBounded_B r) (polyBounded_n r) T.value_bounded

variable {r}

theorem protocol_rounds (pos : ∀ κ, 0 < r κ) (T : FiniteTable) (κ : ℕ) : (protocolFor r T κ).rounds ≤ 2 * r κ + 1 :=
  show 2 * (min (r κ) κ - 1) + 3 ≤ _ by have := pos κ; omega

/-- There is no error once the inputs fit into a tag. -/
theorem protocol_correct {ω : Tables Word} (typical : Typical (services r) ω) (T : FiniteTable) :
    ∀ᶠ κ in atTop, ((protocolFor r T κ).run (oracle (services r) ω)).Computes T.entry := by
  have fits (p : Party) (n : ℕ) : ∀ᶠ κ in atTop, ∀ i : Fin n, T.line p (encode i) < 2 ^ (forRounds r κ).B :=
    eventually_all.2 fun _ => (eventually_ge_atTop _).mono fun κ large => large.trans_lt (lt_two_pow_B r κ)
  filter_upwards [fits alice T.rows, fits bob T.columns] with κ row column x y
  exact (correct (E := forRounds r κ) T.line rfl typical (row x) (column y)).trans
    (congrArg (fun z => Law.pure (z, z)) (T.value_tile x y))

/-- **Lemma 7.3.** Adjacent entries have the same tile, so to tell them apart a party must guess all the other's
tags. -/
theorem protocol_private (few : ∀ᶠ κ in atTop, r κ ≤ κ) (grows : Tendsto r atTop atTop) :
    ∀ j : Σ T : FiniteTable, Adjacent T.entry,
      (j.2.game (protocolFor r j.1)).HardUnderSources (services r) fun κ => κ ^ r κ := by
  rintro ⟨T, p, x, x', y, y', sameOutput, sameInput⟩
  have long : ∀ᶠ κ in atTop, 0 < κ ^ r κ ∧ (κ ^ r κ) ^ 2 ≤ 2 ^ ((forRounds r κ).B * (forRounds r κ).n) := by
    filter_upwards [grows.eventually_ge_atTop 2, few] with κ two le
    exact ⟨Nat.pow_pos (by omega), all_tags_hard r two le⟩
  have sameTile : T.tile x y = T.tile x' y' :=
    T.tile_adjacent sameOutput (by cases p; exacts [.inl sameInput, .inr sameInput])
  exact hard (E := forRounds r) (p := p) (xy := (encode x, encode y)) (xy' := (encode x', encode y')) T.line
    (polyBounded_B r) (polyBounded_n r) T.value_bounded (lt_two_pow_B r) long
    (by cases p <;> exact congrArg encode sameInput) fun _ => sameTile

/-! ## All protocols -/

variable (r) in
/-- **Theorem 7.4.** Eve can afford to guess a few tags, so she learns every tile that the parties compute together.
Since the tiles are rectangles, the views are then independent. -/
theorem eve_keeps_up : Records (services r) Set.univ HasGrowingRecord :=
  growing_record (E := forRounds r) (fun _ => FiniteTable.rectangular_universal)
    (fun _ => Nat.mul_pos (Nat.succ_pos _) (by decide)) (one_tag_easy r) (polyBounded_n r)

end EvaluationWithoutOT.Release
