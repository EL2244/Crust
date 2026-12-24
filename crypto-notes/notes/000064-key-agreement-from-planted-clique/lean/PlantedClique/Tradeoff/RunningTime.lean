import PlantedClique.Tradeoff.Definitions
import PlantedClique.Tradeoff.LinearTime
import Shared.Cryptography.Efficient

/-!
# The time of the parties, once their number of messages has been chosen

The machines of a family are given the number of messages together with the security parameter. Here the parties compute
that number themselves, and they still take polynomial time. If they first pass to a high root of the security
parameter, they take linear time for each message.
-/

namespace PlantedClique.Family

open Complexity Cryptography Filter

variable (F : Family)

/-! ## Polynomial time -/

/-- If the number of messages can be computed in polynomial time, the parties take polynomial time. -/
theorem isEfficient {R : ℕ → ℕ} (hR : PolyTime R) : Protocol.IsEfficient fun n => F.protocol (R n, n) := by
  have index : PTime enc fun n : ℕ => (R n, n) := hR.ptime.pair .self
  have coins : PTime enc fun n => F.coins (R n, n) := F.polyTime_coins.ptime.pull _ index
  have length : PTime enc fun n => F.length (R n, n) := F.polyTime_length.ptime.pull _ index
  obtain ⟨b, hb, short⟩ : Bounded enc fun n => Str (F.length (R n, n)) := by ptime
  obtain ⟨c, polynomial⟩ := (pbound_iff_polyBd.1 hb).le_canon
  exact {
    secretA := ⟨_, fun _ ρ => ρ, coins.polyTime, efficient_iff.2 .var, fun _ => (F.fair _).1⟩
    secretB := ⟨_, fun _ ρ => ρ, coins.polyTime, efficient_iff.2 .var, fun _ => (F.fair _).2⟩
    messages := by simpa only [F.messages_eq] using hR
    short := ⟨c, fun n m => (codeLength_eq m).trans_le ((short n m).trans (polynomial n))⟩
    sayA := efficient_iff.2 (F.sayA.call index.weaken .var)
    sayB := efficient_iff.2 (F.sayB.call index.weaken .var)
    keyA := efficient_iff.2 (F.keyA.call index.weaken .var)
    keyB := efficient_iff.2 (F.keyB.call index.weaken .var) }

/-! ## Linear time at a root -/

/-- Given `n`, the parties use its root `k` of order `2 ^ j` as their security parameter, and send `R k` messages. -/
abbrev atRoot (j : ℕ) (R : ℕ → ℕ) (n : ℕ) := F.protocol (R (root j n), root j n)

/-- A party's coins and the messages so far have polynomial length. -/
theorem short_inputs : ∃ b : ℕ × ℕ → ℕ, PBound enc b ∧ ∀ p (coins : Str (F.coins p)) (heard : List (Str (F.length p))),
    heard.length ≤ (F.protocol p).messages → codeLength (coins, heard) ≤ b p := by
  have := F.polyTime_coins.ptime
  have := F.polyTime_length.ptime
  obtain ⟨a, ha, secret⟩ : Bounded enc fun p => Str (F.coins p) := by ptime
  obtain ⟨b, hb, message⟩ : Bounded enc fun p => Str (F.length p) := by ptime
  refine ⟨fun (r, n) => a (r, n) + (r * (b (r, n) + 1) + 1) + 1, by ptime, fun (r, n) coins heard few => ?_⟩
  rw [F.messages_eq] at few
  calc codeLength (coins, heard) = (enc coins).size + (enc heard).size + 1 := codeLength_eq _
    _ ≤ a (r, n) + (heard.length * (b (r, n) + 1) + 1) + 1 :=
      Nat.succ_le_succ (add_le_add (secret _ coins) (size_enc_list_le fun m _ => message _ m))
    _ ≤ a (r, n) + (r * (b (r, n) + 1) + 1) + 1 := by gcongr

variable {R : ℕ → ℕ → ℕ}

/-- So at a high root, an efficient function of the coins and the messages takes time O(n). -/
theorem turnIn_atRoot (hR : PolyTime R.uncurry) {Y : ℕ × ℕ → Type} [∀ p, Coded (Y p)]
    {f : ∀ p, Str (F.coins p) → List (Str (F.length p)) → Y p} (hf : Efficient fun p => Function.uncurry (f p)) :
    ∀ᶠ j in atTop, ∀ r, ∀ᶠ c in atTop,
      TurnIn (fun n => c * (n + 1)) (fun n => (F.atRoot j (R r) n).messages) fun n => f (R r (root j n), root j n) := by
  let index : ℕ × ℕ → ℕ × ℕ := fun (r, k) => (R r k, k)
  have computed : PTime enc index := hR.ptime.pair PTime.self.snd
  have efficient : Efficient fun p => Function.uncurry (f (index p)) := efficient_iff.2 (hf.call computed.weaken .var)
  obtain ⟨b, hb, short⟩ := F.short_inputs
  filter_upwards [linearTime_at_root_of_short efficient (hb.pull _ computed)] with j fast r
  filter_upwards [fast r] with c ⟨M, runs⟩
  exact ⟨M, fun n coins heard few => runs n (coins, heard) (short _ coins heard few)⟩

/-- Parties who use a high root of `n` as their security parameter take time O(n) for each message. Their number of
messages may depend on a constant `r` and on that root, and the same roots serve for all `r`. -/
theorem partiesTake_atRoot (hR : PolyTime R.uncurry) :
    ∀ᶠ j in atTop, ∀ r, ∃ c, PartiesTake (fun n => c * (n + 1)) (F.atRoot j (R r)) := by
  have sizes : PolyTime fun (r, k) => (F.coins (R r k, k), (F.protocol (R r k, k)).messages) := by
    simp only [F.messages_eq]
    exact ((F.polyTime_coins.ptime.pull _ (hR.ptime.pair PTime.self.snd)).pair hR.ptime).polyTime
  filter_upwards [linearTime_at_root sizes, F.turnIn_atRoot hR F.sayA, F.turnIn_atRoot hR F.sayB,
    F.turnIn_atRoot hR F.keyA, F.turnIn_atRoot hR F.keyB] with j sizes sayA sayB keyA keyB r
  refine Eventually.exists (f := atTop) ?_
  filter_upwards [sizes r, sayA r, sayB r, keyA r, keyB r] with c sizes sayA sayB keyA keyB
  exact { fair := fun _ => F.fair _, sizes, sayA, sayB, keyA, keyB }

end PlantedClique.Family
