import WhiteBox.Protocols.Execution

/-!
# The 2L + 1 messages

Each message is the transcript so far, with zeros for what is still to come. Message 0 is Bob's. Alice adds address `i` in
message `2i + 1`, and Bob adds its entry in message `2i + 2`. Since the later tables do not depend on anything that Alice
says, we let Bob publish them in message 0.
-/

noncomputable section
namespace WhiteBox
open Complexity Cryptography

namespace Generator
variable {p : Params} (G : Generator p)

/-- The part of a transcript that is known after message `n`. -/
def upTo (n : ℕ) : G.Transcript → G.Transcript :=
  fun (W, r, c, s, later) => (W, r, first ((n + 1) / 2) c, first (n / 2) s, later)

/-- Bob's view, from his coins and a message. -/
def heard (b : G.BobCoins) : G.Transcript → G.Execution := fun (_, _, c, _, _) => (b, c)

/-- Bob answers all the addresses that he has heard. -/
def bobSays (b : G.BobCoins) (n : ℕ) (τ : G.Transcript) : G.Transcript := G.upTo n (G.transcript (G.heard b τ))

/-- Alice announces the next of the addresses `c`, unless the target has been passed. -/
def aliceSays (c : Addresses p) (n : ℕ) : G.Transcript → G.Transcript :=
  fun (W, r, _, s, later) => G.upTo n (W, r, first ((targetOf r).table + 1) c, s, later)

/-- The addresses that Alice meets when she encrypts `v` with the entries that she has heard. -/
def walk (v : Block p) : G.Transcript → Addresses p := fun (W, _, _, s, _) => accessPattern (G.round W) (constTables s) v

theorem upTo_last (τ : G.Transcript) : G.upTo (2 * p.L) τ = τ := by
  simp only [upTo]
  rw [first_of_le (by omega), first_of_le (by omega)]

/-- A message depends only on the addresses that have been sent. -/
theorem upTo_congr {b : G.BobCoins} {c c' : Addresses p} {n : ℕ}
    (same : ∀ ℓ : Fin p.L, ℓ.val < (n + 1) / 2 → ℓ.val ≤ (targetOf b.2).table → c ℓ = c' ℓ) :
    G.upTo n (G.transcript (b, c)) = G.upTo n (G.transcript (b, c')) := by
  simp only [upTo, transcript, conversation, first_first, Prod.mk.injEq, true_and, and_true, first_eq_iff]
  exact ⟨fun ℓ h => same ℓ (by omega) (by omega), fun ℓ h => congrArg _ (same ℓ (by omega) (by omega))⟩

theorem bobSays_zero (x : G.Execution) (τ : G.Transcript) : G.bobSays x.1 0 τ = G.upTo 0 (G.transcript x) :=
  G.upTo_congr fun _ h => absurd h (Nat.not_lt_zero _)

theorem bobSays_upTo (x : G.Execution) (i : ℕ) :
    G.bobSays x.1 (2 * i + 2) (G.upTo (2 * i + 1) (G.transcript x)) = G.upTo (2 * i + 2) (G.transcript x) :=
  G.upTo_congr fun ℓ sent before => (first_of_lt (by omega)).trans (first_of_lt (Nat.lt_succ_of_le before))

/-- After Alice's last message, Bob knows his output. -/
theorem bobOutput_heard (x : G.Execution) {n : ℕ} (late : 2 * p.L ≤ n + 1) :
    G.bobOutput (G.heard x.1 (G.upTo n (G.transcript x))) = G.bobOutput x :=
  G.bobOutput_congr fun ℓ before => (first_of_lt (by omega)).trans (first_of_lt (Nat.lt_succ_of_le before))

theorem aliceSays_upTo {x : G.Execution} {c : Addresses p} (i : ℕ)
    (same : ∀ ℓ : Fin p.L, ℓ.val ≤ i → ℓ.val ≤ (targetOf x.1.2).table → c ℓ = x.2 ℓ) :
    G.aliceSays c (2 * i + 1) (G.upTo (2 * i) (G.transcript x)) = G.upTo (2 * i + 1) (G.transcript x) := by
  simp only [aliceSays, upTo, transcript, conversation, first_first, Prod.mk.injEq, true_and, and_true]
  exact ⟨first_eq_iff.2 fun ℓ h => same ℓ (by omega) (Nat.le_of_lt_succ (lt_min_iff.1 h).2), congrArg (first · _) (by omega)⟩

/-- The entries so far give Alice her next address. -/
theorem aliceSays_walk (u : G.BobCoins × Block p) (i : ℕ) :
    let τ := G.transcript (G.execute u)
    G.aliceSays (G.walk u.2 (G.upTo (2 * i) τ)) (2 * i + 1) (G.upTo (2 * i) τ) = G.upTo (2 * i + 1) τ := by
  refine G.aliceSays_upTo i fun ℓ sent before => ?_
  simp only [walk, upTo, transcript, conversation, first_first]
  exact congrArg addr (state_announced (le_min (by simp; omega) before))

end Generator

namespace PGenerator
variable {α : Type} {e : α → Tree} {p : α → Params} {G : ∀ a, Generator (p a)} {π : Power} (h : PGenerator e G π) {n : α → ℕ}
  {τ : ∀ a, (G a).Transcript} {b : ∀ a, (G a).BobCoins}

@[ptime] theorem heard (hb : PTime e b) (hτ : PTime e τ) : PTime e fun a => (G a).heard (b a) (τ a) := hb.pair hτ.snd.snd.fst

include h

@[ptime] theorem upTo (hn : PTime e n) (hτ : PTime e τ) : PTime e fun a => (G a).upTo (n a) (τ a) := by
  simp only [Generator.upTo]; ptime

@[ptime] theorem bobSays (hb : PTime e b) (hn : PTime e n) (hτ : PTime e τ) :
    Time e (fun a => (G a).bobSays (b a) (n a) (τ a)) π := by unfold Generator.bobSays; relative

@[ptime] theorem aliceSays {c : ∀ a, Addresses (p a)} (hc : PTime e c) (hn : PTime e n) (hτ : PTime e τ) :
    PTime e fun a => (G a).aliceSays (c a) (n a) (τ a) := by simp only [Generator.aliceSays]; ptime

@[ptime] theorem walk {v : ∀ a, Block (p a)} (hv : PTime e v) (hτ : PTime e τ) :
    Time e (fun a => (G a).walk (v a) (τ a)) π := by simp only [Generator.walk]; relative

end PGenerator
end WhiteBox
