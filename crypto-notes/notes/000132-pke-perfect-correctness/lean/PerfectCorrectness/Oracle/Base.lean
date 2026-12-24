import PerfectCorrectness.Oracle.Avoidance
import PerfectCorrectness.Oracle.Layout
import PerfectCorrectness.Oracle.Programs
import Shared.Complexity.Bits.Strings
import Shared.Probability.Birthday

/-!
# The oracle before any changes (Lemma 10.1)

We do not control how the later changes depend on the random tables. So the tables are chosen to resist every small circuit
together with *every* short list of changes. As with the paper's permutations, a public key has only one secret key.
-/

noncomputable section
namespace PerfectCorrectness.Separation
open Complexity Cryptography Function

variable {ℓ : ℕ}

/-- No circuit of size `4 ^ ℓ` guesses the key of the exchange `I` well, even if its oracle is `B` with `4 ^ ℓ` changes. -/
def Resists (B : Oracle) (I : Interface (Secret ℓ) (Public ℓ)) : Prop :=
  ∀ O, ∀ S ≤ 4 ^ ℓ, FewChanges B O S (4 ^ ℓ) → ∀ D, HasCircWith O.gates D S →
    ((unif (Secret ℓ × Secret ℓ)).pr fun p => D (I.seen p) = I.key p) ≤ 1 / 2 + 2 / (4 ^ ℓ : ℕ)

theorem Resists.congr {B B' : Oracle} {I : Interface (Secret ℓ) (Public ℓ)} (same : ∀ w, w.length ≤ 4 ^ ℓ → B w = B' w) :
    Resists B I ↔ Resists B' I :=
  forall₃_congr fun O S small => imp_congr_left <| by
    simp +contextual only [FewChanges, fun w (short : w.length ≤ S) => same w (short.trans small)]

theorem card_secret : Nat.card (Secret ℓ) = (4 ^ ℓ) ^ 16 := by
  rw [show 4 = 2 ^ 2 from rfl, ← pow_mul, ← pow_mul, Nat.card_fun]
  simp only [Nat.card_eq_fintype_card, ZMod.card, Fintype.card_fin]
  congr 1
  omega

theorem card_public : Nat.card (Public ℓ) = Nat.card (Secret ℓ) ^ 2 := by
  rw [Nat.card_fun, Nat.card_fun, ← pow_mul]
  simp only [Nat.card_eq_fintype_card, Fintype.card_fin]
  congr 1
  omega

theorem linear_le_four_pow (large : 5 ≤ ℓ) : 128 * ℓ ≤ 4 ^ ℓ := by
  induction ℓ, large using Nat.le_induction with
  | base => norm_num
  | succ ℓ _ ih => rw [pow_succ]; omega

/-- A union bound over the attackers. Here `B I` is any oracle that answers a string by asking the exchange `I` once. -/
theorem pr_not_resists_le (large : 5 ≤ ℓ) {B : Interface (Secret ℓ) (Public ℓ) → Oracle} (once : ∀ w, HasQueries (B · w) 1) :
    ((unif (Tables (Secret ℓ) (Public ℓ))).pr fun H => ¬Resists (B (exchange H)) (exchange H)) ≤ 1 / 2 ^ (ℓ + 3) := by
  have linear := linear_le_four_pow large
  have secrets := card_secret (ℓ := ℓ)
  unfold Resists
  generalize 4 ^ ℓ = Q at *
  obtain ⟨Z, _, run, fits, few, covers⟩ := exists_descriptions (X := Public ℓ × Public ℓ) (Q := Q) (by omega)
    (by simp only [len_prod, len_fun, len_F2, Fintype.card_fin]; omega)
  have := Fintype.ofFinite Z
  have pos : 0 < Q := by omega
  have one (z : Z) := pr_good_guesser_le (D := fun y I => run z y (B I)) (q := Q) (B := Q ^ 12)
    (fun y => ((few z y).comp once).mono (by simp)) card_public.ge (by omega) (Nat.pow_pos pos) <| by
      calc _ = 16 * Q ^ 15 := by ring
        _ ≤ Q * Q ^ 15 := Nat.mul_le_mul_right _ (by omega)
        _ = _ := by rw [secrets]; ring
  refine ((Law.pr_mono _ fun H fails => ?_).trans (Law.pr_exists_le_card_mul_const _ one)).trans ?_
  · simp only [not_forall, not_le] at fails
    obtain ⟨O, S, small, changes, D, circuit, good⟩ := fails
    obtain ⟨z, computes⟩ := covers _ O S small changes D circuit
    exact ⟨z, by simpa only [Guesses, computes] using good⟩
  · have bits : Q ^ 11 + (ℓ + 3) ≤ Q ^ 12 := calc
      _ ≤ Q ^ 11 + Q ^ 11 * (ℓ + 3) := Nat.add_le_add_left (Nat.le_mul_of_pos_left _ (Nat.pow_pos pos)) _
      _ = Q ^ 11 * (ℓ + 4) := by ring
      _ ≤ Q ^ 11 * Q := Nat.mul_le_mul_left _ (by omega)
    have count := ((Nat.mul_le_mul_right (2 ^ (ℓ + 3)) fits).trans (pow_add ..).ge).trans
      (Nat.pow_le_pow_right two_pos bits)
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← Nat.card_eq_fintype_card]
    exact_mod_cast count

/-- Different secrets of the first party have different public values. -/
def Distinct (H : Tables (Secret ℓ) (Public ℓ)) : Prop := Injective fun s => (H (.inl (false, s))).1

instance : Nonempty {H : Tables (Secret ℓ) (Public ℓ) // Distinct H} :=
  ⟨Sum.elim (fun p => (resize _ _ p.2, 0)) 0, resize_injective (by omega)⟩

/-- By the birthday bound, at least half of the tables have no collision. -/
theorem le_pr_distinct : 1 / 2 ≤ (unif (Tables (Secret ℓ) (Public ℓ))).pr Distinct := by
  have uniform := law_of_surjective (AddMonoidHom.mk' (fun (H : Tables (Secret ℓ) (Public ℓ)) s => (H (.inl (false, s))).1)
    fun _ _ => rfl) fun y => ⟨Sum.elim (fun p => (y p.2, 0)) 0, rfl⟩
  have fails := (pr_unif_comp uniform (¬Injective ·)).trans_le pr_not_injective_le_choose
  have pos : (0 : ℝ) < Fintype.card (Secret ℓ) := Nat.cast_pos.2 Fintype.card_pos
  rw [← Nat.card_eq_fintype_card (α := Public ℓ), card_public, Nat.card_eq_fintype_card, Nat.cast_choose_two, Nat.cast_pow,
    Law.pr_not] at fails
  replace fails : 1 - (unif _).pr Distinct ≤ 1 / 2 := fails.trans ((div_le_iff₀ (pow_pos pos 2)).2 (by nlinarith))
  linarith

/-- So a rare event is still rare among these tables. -/
theorem pr_distinct_le {E : Tables (Secret ℓ) (Public ℓ) → Prop} {δ : ℝ} (rare : (unif _).pr E ≤ δ) :
    ((unif {H : Tables (Secret ℓ) (Public ℓ) // Distinct H}).pr fun H => E H.1) ≤ 2 * δ := by
  have many := le_pr_distinct (ℓ := ℓ)
  have few := Nat.card_le_card_of_injective
    (fun H : {H : {H : Tables (Secret ℓ) (Public ℓ) // Distinct H} // E H.1} => (⟨H.1.1, H.2⟩ : {H // E H}))
    fun _ _ h => Subtype.ext (Subtype.ext (congrArg (·.1) h))
  have pos : (0 : ℝ) < Nat.card (Tables (Secret ℓ) (Public ℓ)) := Nat.cast_pos.2 Nat.card_pos
  have nonneg := (Law.pr_nonneg ..).trans rare
  rw [pr_unif', le_div_iff₀ pos] at many
  rw [pr_unif', div_le_iff₀ pos] at rare
  rw [pr_unif', div_le_iff₀ (Nat.cast_pos.2 Nat.card_pos)]
  exact ((Nat.cast_le.2 few).trans rare).trans (by nlinarith)

/-- What we need to know about the paper's oracle `𝒪₀`. -/
structure IsBase (G : Gaps) (B : Oracle) : Prop where
  silent : ∀ w, ¬G.Active (level w) → B w = false
  marked : ∀ w, G.Active (level w) → w.length % 96 = 1 → B w = true
  ideal : ∀ ℓ, G.Active ℓ → ∃ H, interface B ℓ = exchange H
  injective : ∀ ℓ, G.Active ℓ → Injective fun s => (interface B ℓ (false, s, 0)).1
  resists : ∀ ℓ ≥ 5, G.Active ℓ → Resists B (interface B ℓ)

/-- **Lemma 10.1.** Whatever the gaps and the hints are, the key exchanges can be chosen to resist all attackers at once. -/
theorem exists_base (G : Gaps) (hints : ℕ → Oracle) :
    ∃ B, IsBase G B ∧ ∀ j, HasHint B (96 * hintLevel (G.start j)) (hints j) := by
  let hint : Oracle := fun w => extend (fun j => hintLevel (G.start j)) hints default (level w) w
  let B (ω : ∀ ℓ, {H : Tables (Secret ℓ) (Public ℓ) // Distinct H}) : Oracle := layOut G hint fun ℓ => exchange (ω ℓ).1
  obtain ⟨ω, good⟩ : ∃ ω, ∀ ℓ, ¬(5 ≤ ℓ ∧ ¬Resists (B ω) (exchange (ω ℓ).1)) := by
    refine exists_avoiding _ (fun ℓ => ⟨4 ^ ℓ + ℓ, fun ω ω' same => ?_⟩) fun ℓ ω => ?_
    · have agree (w : List Bool) (short : w.length ≤ 4 ^ ℓ) : B ω w = B ω' w := by
        simp only [B, layOut, same (level w) ((Nat.div_le_self ..).trans (le_add_right short))]
      simp only [same ℓ (Nat.le_add_left ..), Resists.congr agree]
    by_cases large : 5 ≤ ℓ
    swap
    · simp [large]
    refine le_trans (Law.pr_mono _ fun H bad => ?_) <| (pr_distinct_le <| pr_not_resists_le large
      (B := fun I => layOut G hint (update (fun ℓ => exchange (ω ℓ).1) ℓ I)) fun w => ?_).trans_eq (by ring)
    · simpa only [B, update_self, apply_update fun ℓ (H : {H : Tables (Secret ℓ) (Public ℓ) // Distinct H}) => exchange H.1]
        using bad.2
    · obtain rfl | other := eq_or_ne (level w) ℓ
      · exact ((HasQueries.query (parse (level w) w)).map fun v =>
          layOut G hint (update (fun ℓ => exchange (ω ℓ).1) (level w) fun _ => v) w).congr fun I => by
            simp only [layOut, update_self, answer]
      · simp only [layOut, update_of_ne other]
        exact .const _
  refine ⟨B ω, ⟨fun w gap => ite_eq_left gap, fun w active mark => by simp [B, layOut, active, mark],
    fun ℓ active => ⟨_, interface_layOut active ..⟩, fun ℓ active => ?_, fun ℓ large active => ?_⟩, fun j w length => ?_⟩
  · rw [interface_layOut active]
    exact (ω ℓ).2
  · rw [interface_layOut active]
    exact not_not.1 fun bad => good ℓ ⟨large, bad⟩
  · have at_level : level w = hintLevel (G.start j) := by rw [level, length]; omega
    have apart : StrictMono fun j => hintLevel (G.start j) := fun i j lt =>
      (G.hintLevel_le lt).trans_lt (Nat.lt_two_pow_self.trans (G.lt_hintLevel j))
    have active : G.Active (level w) := at_level ▸ G.active_of_between ((G.stop_le j).trans_lt (G.lt_hintLevel j)) le_rfl
    refine (ite_eq_right (not_not.2 active)).trans ((ite_eq_left (by omega)).trans ?_)
    simp only [hint, at_level, apart.injective.extend_apply hints default j]

end PerfectCorrectness.Separation
