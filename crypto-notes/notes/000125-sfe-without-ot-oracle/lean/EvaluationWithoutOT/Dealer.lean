import EvaluationWithoutOT.Dealer.Eavesdropper
import EvaluationWithoutOT.Dealer.Insider
import EvaluationWithoutOT.Dealer.Levels
import EvaluationWithoutOT.Dealer.Separates
import EvaluationWithoutOT.Dealer.Unguessable
import EvaluationWithoutOT.Learner

/-!
# Records relative to the dealer who leaks (Sections 3, 8.3 and 9)

If the referees' statements were public, the general eavesdropper would make the views independent as the protocol runs.
Nobody can follow her at the time, which is why the coin stays fair. But her final record can be sampled afterwards: by
either party with one leak in each level, and by an eavesdropper with a few more.

* `Oracle` defines the dealer, and `Knowledge` and `Laws` have its first properties.
* `Density` and `Referee`: a referee who rarely speaks makes the backup bits independent.
* `Analysis`, `Separates` and `Unguessable`: so a session with a referee suits the general eavesdropper.
* `Levels`: an attacker can afford a leak that the protocol cannot.
* `Imitation`, `Replay`, `Hints` and `Following`: with that leak, and a hint of where the parties stopped, she imitates
  the referees.
* `Insider`: a party has such a hint.
* `FewRecords`, `Reuse` and `Eavesdropper`: Eve takes hers from her previous pass, and recycles the leaks.
-/

namespace EvaluationWithoutOT.Dealer
open Shared

variable {Δ : ℕ → Dealer} {allowed : Set (Query Request)}

/-- The dealer's sessions have the properties that the general eavesdropper needs. -/
theorem learnable {μ : Law (Tables Addr)} {known : Finset Key} {level : ℕ → ℕ} {s t n Y : ℕ}
    (source : IsSpreadSource (services Δ) Y μ known) (small : s ≤ Y) (le : n ≤ Y)
    (level_le : ∀ κ ≤ s, level κ ≤ (Δ κ).levels) (short : ∀ κ ≤ s, (Δ κ).length ≤ t) :
    Learnable (services Δ) (fun κ => (Δ κ).analysis (level κ)) μ known s t n where
  source := source.mono le
  sound κ hκ := sound (level_le κ hκ) (short κ hκ)
  unguessable k hκ valid new := unguessable _ _ (le.trans (source.spread k (hκ.trans small) valid new).1)

/-- For `T` moves we run her with a parameter `t` that exceeds `T`, `p T` and the lengths of the words. A polynomial
`N` then bounds `t`, her cost `q t` and the price `c T` of the next level. -/
private theorem exists_sizes {length p q c : ℕ → ℕ} (hl : PolyBounded length) (hp : PolyBounded p) (hq : PolyBounded q)
    (hc : PolyBounded c) :
    ∃ N, PolyBounded N ∧ ∀ T, ∃ t, T + p T ≤ t ∧ (∀ κ ≤ T, length κ ≤ t) ∧ t + q t + c T ≤ N T := by
  obtain ⟨K, hK, mono, le⟩ := hl.exists_monotone
  have ht := (PolyBounded.id.add hp).add hK
  exact ⟨_, (ht.add (hq.comp ht)).add hc, fun T => ⟨T + p T + K T, Nat.le_add_right ..,
    fun κ hκ => ((le κ).trans (mono hκ)).trans (Nat.le_add_left ..), le_rfl⟩⟩

/-- **Lemmas 9.1 to 9.3.** With the real referees, a plan of polynomial size follows every dialogue, up to any inverse
polynomial error. It can spare `g` leaks if the dealer has that many wherever its keys cannot all be tried. -/
theorem exists_followable (length : PolyBounded fun κ => (Δ κ).length) (more : OneMoreLevel Δ allowed) {p : ℕ → ℕ}
    (hp : PolyBounded p) : ∃ N, PolyBounded N ∧ ∀ {T Y g μ known}, IsSpreadSource (services Δ) Y μ known → N T ≤ Y →
      (∀ κ, Y ≤ (Δ κ).keys → g ≤ (Δ κ).groups) →
      Followable Δ μ (allowed ∩ cheap (services Δ) T) T (N T) g (1 / (p T + 1)) := by
  obtain ⟨q, hq, learner⟩ := learner Addr Request (Option Reply) Observation
  obtain ⟨c, hc, more⟩ := more
  obtain ⟨N, hN, sizes⟩ := exists_sizes length hp hq hc
  refine ⟨N, hN, fun {T Y g μ known} source large groups V Msg D asks => ?_⟩
  obtain ⟨t, precise, short, bound⟩ := sizes T
  -- The parties keep to certain levels. Eve's plan is made for these.
  obtain ⟨level, next⟩ := more T
  replace asks : D.AsksOnly (analyzed (fun κ => (Δ κ).analysis (level κ)) T) := fun l v =>
    ⟨next.afforded (asks l v), Query.κ_le_of_cheap (asks l v).2⟩
  obtain ⟨plan, bounded, learns⟩ := learner (services Δ) (fun κ => (Δ κ).analysis (level κ)) μ known T t (by omega)
    (learnable source (by omega) (by omega) next.level_le short) V Msg D asks
  -- Wherever a key is unknown there are many keys, and hence there is a next level.
  have many (k : Key) (hκ : k.κ ≤ T) (valid) (new) := (source.spread k (by omega) valid new).1
  let X : Setting Δ μ Msg (N T) g :=
    { s := T, level, known, plan
      source := source.toIsSource.mono (by omega)
      bounded := bounded.mono (by omega) (by omega)
      s_le := by omega
      level_le := next.level_le
      length_le := fun κ hκ => (short κ hκ).trans (by omega)
      price_le := fun κ hκ l hl => (next.price_le κ hκ l hl).trans (by omega)
      spare := fun k hκ valid new =>
        ⟨next.spare _ hκ (Nat.le_trans (by omega) (many k hκ valid new)), groups _ (many k hκ valid new)⟩ }
  exact ⟨X, .of_learns (by omega) asks (fun i hi => learns i (by omega)) (by gcongr; omega)⟩

/-- **Section 9.5.** With one leak in each level, either party can make a record afterwards. -/
theorem insiderRecords (length : PolyBounded fun κ => (Δ κ).length) (more : OneMoreLevel Δ allowed)
    (groups : ∀ κ, 0 < (Δ κ).groups) : Records (services Δ) allowed HasInsiderRecord := by
  obtain ⟨N, poly, followable⟩ := exists_followable length more (p := fun T => 2 * T + 1) (by fun_prop)
  exact ⟨_, polyBounded_replayCost.comp poly, fun T μ known source =>
    (followable source (le_replayCost _) fun κ _ => groups κ).insiderRecord⟩

/-- **Section 9.7.** With twice as many leaks as a key has bits, an eavesdropper can. -/
theorem finalRecords (length : PolyBounded fun κ => (Δ κ).length) (more : OneMoreLevel Δ allowed)
    (groups : ∀ κ, 2 * Nat.log 2 (Δ κ).keys ≤ (Δ κ).groups) : Records (services Δ) allowed HasFinalRecord := by
  obtain ⟨N, poly, followable⟩ := exists_followable length more polyBounded_precision
  exact ⟨_, polyBounded_eveCost poly, fun T μ known source => Followable.finalRecord <|
    followable source (le_eveCost T _) fun κ many => (Nat.mul_le_mul_left 2 (Nat.log_mono_right many)).trans (groups κ)⟩

end EvaluationWithoutOT.Dealer
