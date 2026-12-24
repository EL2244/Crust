import NoisyXor.Parities.Conversion
import NoisyXor.Parities.Lists
import NoisyXor.Parities.Votes
import Shared.Cryptography.Spaces

/-! # From a predictor to a list of keys

The key has `2 ^ k` blocks. A *guess* names, for each block, an interval on which it is balanced and one bit of advice.
Given a correct guess, the samples make parities, and the votes of the predictor reveal one block after the other. There
are only polynomially many guesses, so we try them all. -/

noncomputable section
namespace NoisyXor.Parities
open Complexity Cryptography Fintype

variable {G : GateSet} {k u w l M m s τ : ℕ} {μ δ δ' : ℝ} {P : Predicate k}

section
variable {X ι : Type} [Bits X] [Finite X] [Fintype ι] {tuple : Law (Fin k → X)}

theorem ListsKey.mono {t : ℕ} (h : ListsKey G tuple P ι m s δ) (hs : s ≤ t) (hδ : δ ≤ δ') : ListsKey G tuple P ι m t δ' :=
  let ⟨R, circuit, wrong⟩ := h; ⟨R, circuit.mono hs, wrong.trans hδ⟩

/-- All guesses are tried on the same samples. -/
theorem listsKey_of_guesses {correct : ι → (X → F2) → Prop} (nonneg : 0 ≤ δ)
    (finds : ∀ g, Makes G (correct g) (sample tuple P) Law.pure m s δ)
    (rare : ((unif (X → F2)).pr fun x => ∀ g, ¬correct g x) ≤ δ') : ListsKey G tuple P ι m (card ι * s) (δ + δ') := by
  classical
  choose R circuit close using finds
  refine ⟨fun seen => Law.pi (R · seen), .pi circuit, ?_⟩
  refine (Law.ex_le_add_pr _ nonneg (fun _ => Law.pr_le_one _ _) fun x some => ?_).trans (add_le_add le_rfl rare)
  obtain ⟨g, hg⟩ := not_forall_not.1 some
  calc _ ≤ (((sample tuple P x).iid (Fin m)).bind (R g)).pr (· ≠ x) := by
        simp only [Law.pr_bind]
        refine Law.ex_mono _ fun seen => le_of_le_of_eq ?_ (Law.pr_pi_apply (R · seen) g (· ≠ x))
        exact Law.pr_mono _ fun _ wrong => wrong g
    _ ≤ δ := ((close g x hg).pr_le _).trans (by rw [Law.pr_pure, ite_eq_right (not_not.2 rfl), zero_add])

end

/-- The number of samples that the reduction uses: blocks, times batches for each block, times parities in a batch, times
tries for one parity. An interval is a fraction `1 / 2 ^ (w + 1)` of a block, the predictor has correlation `2 ^ -l`, and
each step may fail with probability `2 ^ -E`. -/
def samplesUsed (k w l E M : ℕ) : ℕ := 2 ^ k * (2 * (2 ^ l) ^ 2 * E * (M * ((2 ^ k * 2 ^ (w + 1)) ^ k * E)))

/-- The errors of all steps add up to less than `2 ^ -J`. -/
theorem total_error {J steps : ℕ} (few : steps ≤ 2 * 2 ^ τ) (many : k + 4 ≤ J) :
    steps / 2 ^ (J + τ + 4) + 2 ^ k * (2 / 2 ^ (J + J)) ≤ (1 / 2 ^ (J + 2) : ℝ) :=
  calc _ ≤ 2 * 2 ^ τ / 2 ^ (J + τ + 4) + 2 ^ k * (2 / 2 ^ (J + (k + 4)) : ℝ) := by
        gcongr
        exacts [by exact_mod_cast few, one_le_two]
    _ = _ := by field_simp; ring

/-- **A predictor for the hidden parity gives a short list that contains the key.** -/
theorem HiddenParity.listsKey (hp : HiddenParity P μ) (model : Positions) {C : Batch hp.set u M × (hp.set → Str u) → F2}
    (hC : HasCircWith G C s) (predicts : 1 / 2 ^ l ≤ correlation μ C) (hM : 0 < M) (long : w + 2 ≤ u) (many : k + 4 ≤ 2 ^ w)
    (short : (k + 1) * (u + k + 1) ≤ τ) (few : (u + 1) * 2 ^ k ≤ τ)
    (affordable : samplesUsed k w l (2 ^ w + τ + 4) M ≤ 2 ^ τ) :
    ∃ (Guess : Type) (_ : Fintype Guess), card Guess ≤ 2 ^ τ ∧
      ListsKey G (model.tuple k (Fin (2 ^ (u + k)))) P Guess (samplesUsed k w l (2 ^ w + τ + 4) M) ((s + 41) * (2 ^ τ) ^ 7)
        (1 / 2 ^ (2 ^ w + 2)) := by
  have e : Fin (2 ^ k) × Str u ≃ Fin (2 ^ (u + k)) := equivFinOfCardEq (by simp [pow_add, mul_comm])
  let block (x : Str (2 ^ (u + k))) (h : Fin (2 ^ k)) (v : Str u) : F2 := x (e (h, v))
  obtain ⟨n, hn, interval, share, rare⟩ := exists_intervals (Y := Str u) (J := 2 ^ (w + 1)) (l := 2 ^ (u - (w + 2))) <| by
    rw [← pow_succ', ← pow_add, show w + 1 + (u - (w + 2) + 1) = u by omega]
    simp
  -- To learn block `h`, we place one argument `i` of the parity there.
  obtain ⟨i⟩ : Nonempty hp.set := hp.nonempty.to_subtype
  have first : Fin k ↪ Fin (2 ^ k) := ⟨_, Fin.castLE_injective Nat.lt_two_pow_self.le⟩
  let place (h : Fin (2 ^ k)) : Fin k ↪ Fin (2 ^ k) := first.trans (Equiv.swap (first i) h).toEmbedding
  let advice (x : Str (2 ^ (u + k))) (h : Fin (2 ^ k)) : F2 := ∑ a ∈ Finset.univ.erase i, block x (place h a) 0
  let correct (g : Fin (2 ^ k) → Fin n × F2) (x : Str (2 ^ (u + k))) : Prop :=
    ∀ h, Balanced (interval (g h).1) (block x h) ∧ advice x h = (g h).2
  have some_correct : ((unif _).pr fun x => ∀ g, ¬correct g x) ≤ card (Fin (2 ^ k)) * (2 / 2 ^ 2 ^ (w + 1)) := by
    refine le_trans (Law.pr_mono _ fun x none => ?_) (Law.pr_exists_le_card_mul_const _ fun h =>
      (pr_unif_comp (law_restrict (e := fun v => e (h, v)) fun _ _ same => by simpa using same) _).trans_le rare)
    by_contra! all
    choose start balanced using all
    exact none (fun h => (start h, advice x h)) fun h => ⟨balanced h, rfl⟩
  -- Everything that we count is at most `2 ^ τ`.
  have guesses : card (Fin (2 ^ k) → Fin n × F2) ≤ 2 ^ τ :=
    calc _ = (n * 2) ^ 2 ^ k := by simp
      _ ≤ (2 ^ u * 2) ^ 2 ^ k := by gcongr; simpa using hn
      _ ≤ 2 ^ τ := by rw [← pow_succ, ← pow_mul]; exact Nat.pow_le_pow_right two_pos few
  have key_length : 2 ^ k * 2 ^ u ≤ 2 ^ τ := (pow_add ..).ge.trans (Nat.pow_le_pow_right two_pos (by nlinarith))
  have arguments : hp.set.card ≤ k := (Finset.card_le_univ _).trans_eq (card_fin k)
  rw [samplesUsed] at affordable ⊢
  have factors {a b c d : ℕ} (h : a * (b * (c * d)) ≤ 2 ^ τ) (pos : 0 < a * (b * (c * d))) :
      a * (b * c) ≤ 2 ^ τ ∧ a ≤ 2 ^ τ ∧ b ≤ 2 ^ τ ∧ c ≤ 2 ^ τ ∧ d ≤ 2 ^ τ := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> refine (Nat.le_of_dvd pos ?_).trans h
    exacts [⟨d, by ring⟩, ⟨_, rfl⟩, ⟨a * c * d, by ring⟩, ⟨a * b * d, by ring⟩, ⟨a * b * c, by ring⟩]
  obtain ⟨parities, blocks, batches, batch, tries⟩ := factors affordable (by positivity)
  have sample_short : len ((Fin k → Fin (2 ^ (u + k))) × F2) ≤ τ := by simp [Nat.clog_pow]; nlinarith only [short]
  have parity_short : len ((hp.set → Str u) × F2) ≤ τ := by simp; nlinarith only [short, Nat.mul_le_mul_right u arguments]
  -- With a correct guess, samples make parities, parities make a block, and the blocks make the key.
  have makes_parity (g) (h) := hp.makes_parity (G := G) (good := correct g) model e (place h) (Nat.two_pow_pos (w + 1))
    (fun h => share (g h).1) (fun x hx h => (hx h).1) sample_short parity_short (E := 2 ^ w + τ + 4) (by rwa [card_fin])
  have finds_block (g) (h) := (makes_parity g h).block hC predicts le_rfl parity_short (by nlinarith only [short]) batch
    batches i (c := (g h).2) fun x hx => (hx h).2
  have assemble : IsProj fun (y : Fin (2 ^ k) → Str u → F2) a => y (e.symm a).1 (e.symm a).2 := by fun_prop
  have finds_key (g) := ((Makes.pi (finds_block g)).bind (assemble.with (s := 0)).prob).congr (target' := Law.pure)
    fun x _ => by simp [Law.pi_pure, place]
  have lists := listsKey_of_guesses (by positivity) finds_key some_correct
  simp only [card_fin] at lists
  refine ⟨_, inferInstance, guesses, lists.mono ?_ ?_⟩
  · calc _ ≤ 2 ^ τ * (2 ^ τ * ((s + 9 + 32) * (2 ^ τ) ^ 5) + 0) := by gcongr ?_ * (?_ * _ + _)
      _ = _ := by ring
  · refine le_of_eq_of_le ?_ (total_error ((Nat.add_le_add parities key_length).trans_eq (two_mul _).symm) many)
    rw [pow_succ 2 w, mul_two]
    push_cast
    ring

end NoisyXor.Parities
