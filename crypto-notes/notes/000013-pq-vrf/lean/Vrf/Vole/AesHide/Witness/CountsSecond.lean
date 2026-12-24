import Vrf.Vole.AesHide.Proof.Keyed
import Vrf.Vole.AesHide.Proof.Tests
import Vrf.Vole.AesHide.Proof.Figures
import Vrf.Vole.AesHide.Proof.Quantum.Offset
import Vrf.Vole.AesHide.Proof.Quantum.Padded
import Vrf.Vole.AesHide.Proof.Quantum.PaddedCounts
/-! # Pins for the AES trees against quantum queries: replies, counts and bounds, written out -/
noncomputable section
namespace Vrf.Vole.Cipher
open Classical Common Nizk
variable {P : Params} {G α : Type} {RG : G → Type}

/-- A check gives the witness just for a right value, with and without pads. -/
theorem repliesSpelled (wit : Wits (S := P.S) P.R RG) (a : P.St → Padded.Pads P) (s : P.St) (δ y : Blk) (g : Padded.Group P)
    (f : Bits P.S.Wit → Blk) :
    replies wit (.inr (s, f, y)) = (·.bind fun x => if f x.1 = y then some x.1 else none) <$> Core.left (wit s) ∧
    Padded.replies wit a (.inr (.inl (s, δ))) = (·.bind fun x => if x.1 ∘ .inl = δ then some (x.1, a s) else none) <$> Core.left (wit s) ∧
    Padded.replies wit a (.inr (.inr (s, g, f, y))) =
      (·.bind fun x => if a s g + f x.1 = y then some (x.1, a s) else none) <$> Core.left (wit s) := by
  refine ⟨?_, ?_, ?_⟩ <;> simp only [replies, Padded.replies, Padded.Trial.Passes, Padded.Trial.st] <;> congr!
  all_goals exact congrArg (@ite _ _) (Subsingleton.elim _ _)
/-- Both simulators make at most 2^(ν + 1) - 2 trials and 2^ν oracle calls for a query, and count a request as 2 nvHide queries. -/
theorem countsSpelled [Fintype (Pt P)] [∀ g, Nonempty (RG g)] (ν : ℕ) (hν : 0 < ν) (p : Asker RG (V P) P.St Unit (Proof (ops P)) α)
    (j q d h n : ℕ) (hp : Plays j q d h n p) : let h' := h + n * (2 * nvHide P); let o : Padded.Call P G → Bool := fun c => !Padded.onSaid c
    (Qrom.Counted onOracle onTrial (j * (2 ^ (ν + 1) - 2)) q d ((2 ^ (ν + 1) - 2) * h') (simulate ν p) ∧
      Qrom.Counted onOracle onPlain (j * 2 ^ ν) q d (2 ^ ν * h') (simulate ν p) ∧ Law.Calls (· matches .inl (.said _)) (simulate ν p) n) ∧
    Qrom.Counted o Padded.onTrial (j * (2 ^ (ν + 1) - 2)) q d ((2 ^ (ν + 1) - 2) * h') (Padded.simulate ν p) ∧
      Qrom.Counted o Padded.onPlain (j * 2 ^ ν) q d (2 ^ ν * h') (Padded.simulate ν p) ∧ Law.Calls Padded.onSaid (Padded.simulate ν p) n :=
  have a := (tests P G α RG ν hν).2 p j q d h n hp; have b := (Padded.counts P G α RG ν hν).2 p j q d h n hp
  ⟨⟨a.1, a.2.1, a.2.2.1⟩, b.1, b.2.1, b.2.2.1⟩
/-- The bound with padded checks is the error of QuantumHides, for each player. -/
theorem paddedSpelled [Fintype (Pt P)] [Fintype P.St] [∀ g, Nonempty (RG g)] (ν : ℕ) (E : Env G RG) (wit : Wits (S := P.S) P.R RG)
    (p : Asker RG (V P) P.St Unit (Proof (ops P)) Prop) (j q d h n : ℕ) (ok : P.Ok) (ex : P.G.Exact) (gr : P.R.Graded (P.dm + 1))
    (hν : 0 < ν) (hE : Math.Steady E) (hw : wit.Valid) (off : ∀ s, Leaves (fun y => ∀ x ∈ y, x.1 ∘ .inl ≠ 0 ∧ x.1 ∘ .inl ≠ num 1) (wit s))
    (hp : Plays j q d h n p) : let 𝓔 := Core.beside E (ideal P)
    |𝓔.Pr ((veiled p).via (proving wit (ops P).prove)) -
      𝓔.Pr (sample (unif (P.St → Padded.Pads P)) >>= fun a => (Padded.simulate ν p).via (Padded.replies wit a))| ≤
      quantumErr P ν n (Core.work (j * q) d (h + n * npHide P : ℕ)) :=
  Padded.hides P ν G RG E wit p j q d h n ok ex gr hν hE hw off hp
/-- For keyed calls, a test passes just for the offset. An empty list of calls and one call for a node are not wild, and two equal
calls are. -/
theorem keyedSpelled {U J : Type} (s : Secret U J) (u : U) (k up x y δ : Blk) (b : F2) (Q ν : ℕ) :
    (tested (some s) (u, δ) = true ↔ s.1 u = δ) ∧ ¬ Wild Q ν s [] ∧ ¬ Wild (Q + 1) (ν + 1) s [⟨nodeCall u k up x b, y⟩] ∧
      Wild Q ν s [⟨nodeCall u k up x b, y⟩, ⟨nodeCall u k up x b, y⟩] := by
  refine ⟨by simp [tested], by simp [Wild], ?_, .inr (.inr (.inr (by simp)))⟩
  rintro (h | ⟨r, hr, h, -⟩ | ⟨k', h⟩ | h)
  · simp at h
  · cases List.mem_singleton.1 hr; exact h u k up x b rfl
  · exact absurd (h.trans_le List.countP_le_length) (by simp)
  · simp at h
/-- The bound for keyed calls, for players with b batches. -/
theorem keyedBound {U J : Type} [Fintype U] [Fintype J] (E : Env G RG) (a : G → Bool)
    (p : Prog (Qrom.Keyed.Call (fun _ : Blk => Blk) (Secret U J) (U × Blk) G) (Qrom.Keyed.Call.Reply (fun _ => Bool) RG) α)
    (q d h b Q ν : ℕ) W (hν : 0 < ν) (hE : Quantum.Tabled E a) (c : Qrom.Counted (Qrom.Keyed.Call.oracle a) Qrom.Keyed.Call.counted 1 q d h p)
    (hb : Law.Calls Qrom.Keyed.Call.batch p b) : let Pr := Qrom.Keyed.chance (unif _) tested E
    |Pr true p W - Pr false p W| ≤ √(8 * ν * Core.work q (max d b) h / 2 ^ 128) + 2 * Q * ν / 2 ^ 128 +
      Pr false p fun r => Wild Q ν r.2.1 r.2.2 :=
  keyedTrees U J G α RG E a p q d h b Q ν W hν hE c hb
/-- The bound on naming an offset holds for any number of users, padded checks serve finders too, and the wrapper of the classical
claim adds n nvHide queries. -/
theorem usersSpelled {U : Type} [Fintype (Pt P)] [Fintype P.St] [Fintype U] [∀ g, Nonempty (RG g)] (E : Env G RG) (A : Users P U) (ν : ℕ)
    (hE : Math.Steady E) (hA : A.Ok) (hν : 0 < ν) (ok : P.Ok) (ex : P.G.Exact) (gr : P.R.Graded (P.dm + 1)) :
    (∀ (p : Asker RG (V P) P.St Unit (Proof (ops P)) (U × Blk)) j q d h n, Plays j q d h n p →
      onOffsets E (fun δ => (veiled p).via (proving (A.at' δ) (ops P).prove)) (fun δ a => a.2 = (δ a.1).1) ≤
        2 * ν * Core.work (j * q) d (h + n * (2 * nvHide P) + 1 : ℕ) / (2 ^ 128 - 2) +
          quantumErr P ν n (Core.work (j * q) d (h + n * npHide P : ℕ))) ∧
    (∀ (wit : Wits (S := P.S) P.R RG) a (B : Finder P RG α),
      ((Padded.served ν B).via (Padded.replies wit a)).Same ((served ν B).via (replies wit))) ∧
    ∀ (B : Adv P RG Prop) q n, B.Fits q n → (wary B).Fits (q + n * nvHide P) n :=
  ⟨quantumOffset P G U RG E A ν hE hA hν ok ex gr, fun wit a => (Padded.alike P ν G α RG wit a ok).2, fun B => (waryFits P 0 G RG B).1⟩
end Vrf.Vole.Cipher
