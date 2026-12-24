import Vrf.Vole.Statement.CipherHide
import Vrf.Vole.Gadget.Statement
/-! # What Theorem C gives, and what it needs -/
noncomputable section
namespace Vrf.Vole.Cipher
open Classical Common Fintype Nizk
variable {P : Params}
abbrev Alone (P : Params) := Adv P fun _ : Empty => Unit
abbrev alone (P : Params) := Core.beside Env.closed (ideal P)
abbrev True' (s : P.St) (w : Bits P.S.Wit) : Prop := P.R.Holds (s, (), fun _ _ => ()) w
def ask {α : Type} (p : Prog (Z P) (V P) α) : Alone P α := p.via fun z => call (Ask.hash z)
def request (s : P.St) (w : Bits P.S.Wit) : Alone P (Option (Proof (ops P))) :=
  call (R := Ask.Reply _ (V P) (Proof (ops P))) (Ask.prove s w)

/-- The premises hold at the sizes of the crate's three sets, with a statement that has a witness for each offset. -/
def Premises : Prop := ∀ x ∈ [(9, 112, 136), (14, 117, 152), (7, 109, 136)], ∃ P : Params,
  P.G = Crt.even x.1 x.2.1 ∧ P.c = x.2.2 ∧ P.tl = 712 ∧ P.dm = 8 ∧ P.nq = 904 ∧ P.nh = 1280 ∧ P.thr = 2 ^ (x.2.1 - 64) / 9 ∧
  Finite P.St ∧ Finite P.Y ∧ Finite P.Lane ∧ P.Ok ∧ P.G.Exact ∧ P.R.Graded (P.dm + 1) ∧
  keys P ≤ 2 ^ 10 ∧ nvHide P ≤ 2 ^ 24 ∧ 2 ≤ card P.G.Chal ∧ ∃ s : P.St, (∀ δ, ∃ w, True' s w ∧ w ∘ .inl = δ) ∧ ∃ w, ¬ True' s w
/-- At such sets, with 2^64 proofs and ν = 2, the error is 2q / 2^128 and a term below 2^-35. -/
def Level : Prop := ∀ (P : Params) (q : ℕ), keys P ≤ 2 ^ 10 → nvHide P ≤ 2 ^ 24 → 2 ≤ card P.G.Chal → 2 ^ 41 ≤ P.thr →
  P.thr ≤ 2 ^ 64 → q ≤ 2 ^ 128 → hideErr P 2 q (2 ^ 64) ≤ 2 * q / 2 ^ 128 + 2 ^ (-35 : ℝ)

/-- With the guesses at uniform strings among the 2ν, the term in q is quadratic. -/
def Level₂ : Prop := ∀ (P : Params) (q : ℕ), keys P ≤ 2 ^ 10 → nvHide P ≤ 2 ^ 24 → 2 ≤ card P.G.Chal → 2 ^ 41 ≤ P.thr →
  P.thr ≤ 2 ^ 64 → q ≤ 2 ^ 126 → hideErr₂ P 2 q (2 ^ 64) ≤ (2 * q / 2 ^ 128) ^ 2 + 2 ^ (-35 : ℝ)

/-- A uniform offset is drawn and proved, and D names it from the proof. -/
def naming (s : P.St) (wit : Blk → Bits P.S.Wit) (D : Option (Proof (ops P)) → Prog (Z P) (V P) Blk) : Alone P Prop := do
  let δ ← sample (unif Blk); let π ← request s (wit δ); pure ((← ask (D π)) = δ)
/-- **A proof hides its offset.** In the real world D names it with the chance of 2ν guesses for each query. -/
def OffsetHidden : Prop := ∀ (P : Params) (ν q t : ℕ) s wit D, Finite P.St → Finite P.Y → Finite P.Lane → P.Ok → P.G.Exact →
  P.R.Graded (P.dm + 1) → 0 < ν → (∀ δ, True' s (wit δ) ∧ wit δ ∘ .inl = δ) → (∀ π, Law.Calls (fun _ => true) (D π) q) →
  (alone P).Pr ((system P t).real (naming s wit D)) ≤ (1 + 2 * ν * (q + nvHide P)) / 2 ^ 128 + hideErr P ν q 1

/-- The same with the smaller error, so that 2ν guesses for each query are the whole linear loss. -/
def OffsetHidden₂ : Prop := ∀ (P : Params) (ν q t : ℕ) s wit D, Finite P.St → Finite P.Y → Finite P.Lane → P.Ok → P.G.Exact →
  P.R.Graded (P.dm + 1) → 0 < ν → (∀ δ, True' s (wit δ) ∧ wit δ ∘ .inl = δ) → (∀ π, Law.Calls (fun _ => true) (D π) q) →
  (alone P).Pr ((system P t).real (naming s wit D)) ≤ (1 + 2 * ν * (q + nvHide P)) / 2 ^ 128 + hideErr₂ P ν q 1

/-- It knows the witness, hashes the coins again, and compares the top of tree i with the opening. -/
def replay (s : P.St) (w : Bits P.S.Wit) (i : Fin P.G.τ) : Alone P Prop := do
  let π ← request s w
  let a ← ask do aes256 (← hash (.coins (← hash (.salt s)) (w ∘ .inl))) i
  pure (∀ x ∈ π, (x.opening : P.G.Pos → Blk) ⟨i, 0⟩ = a ∨ (x.opening : P.G.Pos → Blk) ⟨i, 0⟩ = a + w ∘ .inl)
/-- The guesses are needed: with none, three queries tell the worlds apart. -/
def Unguessed : Prop := ∀ (P : Params) s w i, Finite P.St → Finite P.Y → Finite P.Lane → True' s w →
  1 - (faker P).stuck - 4 / 2 ^ 128 ≤ (system P 0).slack (alone P) (wary (replay s w i))
/-- In the real world, the wrapper of a B that rejects also rejects if B hashes the salt after the proof, and accepts if B hashes
the salt and then gets a proof. -/
def WaryPins : Prop := ∀ (P : Params) (t : ℕ) s w,
  (alone P).Pr ((system P t).real (wary (do let _ ← request s w; let _ ← ask (hash (.salt s)); pure False))) = 0 ∧
  (alone P).Pr ((system P t).real (wary (do let _ ← ask (hash (.salt s)); let _ ← request s w; pure False))) =
    (alone P).Pr ((system P t).real (do let _ ← ask (hash (.salt s)); pure ((← request s w).isSome = true)))
end Vrf.Vole.Cipher
