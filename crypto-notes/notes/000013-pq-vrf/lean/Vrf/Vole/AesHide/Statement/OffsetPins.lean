import Vrf.Vole.AesHide.Statement.QuantumMeaning
import Vrf.Vole.AesHide.Statement.QuantumPins
import Vrf.Vole.AesHide.Statement.Padded
/-! # What the claims on offsets and the counts need -/
noncomputable section
namespace Vrf.Vole.Cipher
open Classical Common Nizk
variable {P : Params}

/-- It asks for a proof, calls AES-128 once and names the answer. -/
def naive (s : P.St) : Lone P (Unit × Blk) := do
  let _ ← loneAsk s; let a : Blk ← loneHash (.inr (.inl (0, true, 0))); pure ((), a)
/-- **At the sizes of the crate's three sets** there are users with a true statement, and a player within the budget. For each player with 2^50
queries in 2^50 layers, 2^90 classical ones and 2^64 requests, OffsetFigure gives 2^-20, and Blind gives 2^-11. -/
def OffsetsMet : Prop := ∀ x ∈ [(9, 112, 136), (14, 117, 152), (7, 109, 136)], ∃ (P : Params) (_ : Fintype (Pt P)) (_ : Fintype P.St)
  (A : Users P Unit) (s : P.St), P.G = Crt.even x.1 x.2.1 ∧ P.c = x.2.2 ∧ A.Ok ∧ A.true' s ∧
  Plays 1 (2 ^ 50) (2 ^ 50) (2 ^ 90) (2 ^ 64) (naive s) ∧ ∀ p : Lone P (Unit × Blk), Plays 1 (2 ^ 50) (2 ^ 50) (2 ^ 90) (2 ^ 64) p →
    onOffsets Env.closed (fun δ => (veiled p).via (proving (A.at' δ) (ops P).prove)) (fun δ a => a.2 = (δ a.1).1) ≤ 1 / 2 ^ 20 ∧
    ∀ win, |onOffsets Env.closed (fun δ => (simulate 2 p).via (replies (A.at' δ))) win -
      onOffsets Env.closed (fun _ => (simulate 2 p).via A.mute) win| ≤ 1 / 2 ^ 11
/-- **The games can be won.** A player that is given the offsets names one after a real proof. A test of the owner's offset passes,
and gives the witness, and it fails among the replies without offsets. -/
def OffsetsWon : Prop := ∀ (P : Params) [Fintype P.St] (U : Type) [Fintype U] (A : Users P U) (s : P.St), A.Ok → A.true' s →
  let at' (δ : U → Off) : Wits (S := P.S) P.R fun _ : Empty => Unit := A.at' δ
  onOffsets Env.closed (fun δ => (veiled (loneAsk s >>= fun _ => pure (A.owner s, (δ (A.owner s)).1))).via (proving (at' δ) (ops P).prove))
    (fun δ a => a.2 = (δ a.1).1) = 1 ∧
  onOffsets Env.closed (fun δ => replies (at' δ) (.inl (.test s (δ (A.owner s)).1))) (fun δ r => r = some (A.wit s (δ (A.owner s)))) = 1 ∧
  onOffsets Env.closed (fun δ => A.mute (.inl (.test s (δ (A.owner s)).1))) (fun _ r => r ≠ none) = 0
/-- Each mark on one call of each kind: the side world, a plain oracle, a question on a statement, a test and a check. A query
with no proof before it does call the plain oracle. -/
def MarkPins : Prop := ∀ (P : Params) (G : Type) (RG : G → Type) (g : G) (z : Z P) (s : P.St) (δ : Blk) f j,
  let c : List (Probes P G) := [.inl (.other g), .inl (.hash z), .inl (.said s), .inl (.test s δ), .inr (s, f, δ)]
  let c' : List (Padded.Call P G) := [.inl (.inl (.inl g)), .inl (.inl (.inr z)), .inl (.inr s), .inr (.inl (s, δ)), .inr (.inr (s, j, f, δ))]
  c.map onSide = [true, false, false, false, false] ∧ c.map onPlain = [false, true, false, false, false] ∧
  c.map onTrial = [false, false, false, true, true] ∧ c.map onOracle = [true, true, false, true, true] ∧
  c'.map Padded.onSide = c.map onSide ∧ c'.map Padded.onPlain = c.map onPlain ∧ c'.map Padded.onTrial = c.map onTrial ∧
  c'.map (!Padded.onSaid ·) = c.map onOracle ∧ ∀ ν, ¬ Qrom.Reads onOracle onPlain (answer (RG := RG) ν [] z) 0
end Vrf.Vole.Cipher
