import Vrf.Hash.Audit.Main
import Vrf.Hash.Bias.Witness.Met
/-! # Tests that are passed, and premises at the page's sizes -/
noncomputable section
namespace Vrf.Hash.Audit.Witness
open Classical Common
theorem opens_honest {Salt Msg : Type} {k : Kind} (g : Pt k Salt Msg → Node) (ρ salt x) (c : Fin (2 ^ k.h)) (j) :
    let v : k.Heads := fun c' => head (M := Id) g ρ (c', j) x
    opens (M := Id) g (audit (M := Id) g ρ v salt) (c, j) (x, path (M := Id) (th (M := Id) g salt) join k.h v c) = true :=
  (opens_iff ..).2 ⟨path_length .., implied_path (nar g salt) join k.h (fun c' => head (M := Id) g ρ (c', j) x) c⟩
theorem accepts_honest {In N : Type} [DecidableEq N] (Th : Addr → In → N) (j h) (x : In) (c : Fin (2 ^ h)) :
    ∃ r p, accepts (M := Id) Th j h r c (x, p) = true :=
  ⟨_, _, (accepts_iff ..).2 ⟨path_length .., implied_path Th j h (fun _ => x) c⟩⟩
/-- Under each hash some proof is accepted at each slot of a tree of height 20, and some proof opens each position of each kind of key. -/
theorem passed : (∀ (Th : Addr → Half ⊕ Str 24 × Str 24 → Str 24) (c : Fin (2 ^ 20)), ∃ r, ∃ π : Half × List (Str 24),
      accepts (M := Id) Th .inr 20 r c (.inl π.1, π.2) = true) ∧
    ∀ (k : Kind) (Msg : Type) (g : Pt k Half Msg → Node) p, ∃ pk π, opens (M := Id) g pk p π = true :=
  ⟨fun Th c => let ⟨r, p, h⟩ := accepts_honest Th .inr 20 (.inl 0) c; ⟨r, (0, p), h⟩,
    fun _ _ g p => ⟨_, _, opens_honest g 0 0 0 p.1 p.2⟩⟩
open Quantum Quantum.Textbook Vrf.Core in
/-- Beacons and cut hashes are spread at 2^-128, or 2^-192 for nodes of 192 bits. A race of 2^80 calls has its secrets. One wanted output
on one-bit messages has chance 2^-256. Each audited scheme has keys, inputs and proofs. -/
theorem sized : (Spread (unif Half) (1 / 2 ^ 128) ∧ Spread ((unif Node).map (cut 16 ·)) (1 / 2 ^ 128)) ∧
    (Spread (unif Node) (1 / 2 ^ 192) ∧ Spread ((unif Node).map (cut 24 ·)) (1 / 2 ^ 192)) ∧
    (∃ q, q + 21 = 2 ^ 80 ∧ Nonempty (Fin (q + 1) ↪ Half)) ∧
    (∀ k : Kind, pr (unif (k.Pos × Bool → Node)) (Bias.Meets (· = [(((0, k.first), true), 0)])) ≤ 1 / 2 ^ 256) ∧
    ∀ (X : Type) k (e : Pt k Half Bytes ↪ X) draw,
      Nonempty (scheme e draw).PK ∧ Nonempty (scheme e draw).In ∧ Nonempty (scheme e draw).Proof :=
  ⟨⟨spread_unif _ (by rw [card_str, one_div]), spread_cut 16 16⟩, ⟨spread_unif _ (by rw [card_str]; norm_num), spread_cut 24 8⟩,
    ⟨2 ^ 80 - 21, by norm_num, Function.Embedding.nonempty_of_card_le (by simp)⟩, fun _ => Bias.Witness.wanted ..,
    fun _ k _ _ => ⟨⟨0⟩, ⟨((0, k.first), [])⟩, ⟨(0, [])⟩⟩⟩
end Vrf.Hash.Audit.Witness
