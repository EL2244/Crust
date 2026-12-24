import Vrf.Symmetric.ManyCrate.Statement
import Vrf.Symmetric.Statement.CrateIdeal
import Vrf.Symmetric.ManyPredict.Statement
/-! # The figure for many owners

The attacker calls Ascon's permutation in superposition, and the predictor passes these calls on. The term γ is what that permutation
adds to the chance that the predictor has at an ideal one. -/
noncomputable section
namespace Vrf.Symmetric.AsconVrf.Owners
open Classical Common Vole Vole.Cipher Qrom Quantum Fintype
open Vrf.Core hiding Played
open Keys (Key)
variable (In : Type) (u : Setting) (m : ℕ)
abbrev Caller := Attacker (outputs In u m).Pub (((Oracle In u ⊕ Point In) ⊕ (outputs In u m).Ask) ⊕ Bool × Block)
  (Two (Two (Two (Oracles In u) fun _ => Dg) (outputs In u m).Reply) fun _ => Block) Prop
/-- Tests and padded checks of the owner that they name. -/
def padded {In Gp : Type} {m : ℕ} (o : Option ((Fin m → Key) × (Fin m × In → Gp → Math.Bits 128)))
    (p : ((Fin m × In) × Math.Bits 128) ⊕ (Fin m × In) × Gp × (Key → Math.Bits 128) × Math.Bits 128) : Option (Key × (Gp → Math.Bits 128)) :=
  AsconVrf.padded (o.map fun k => (k.1 (p.elim (·.1.1) (·.1.1)), k.2)) p
/-- The owners of the game of prediction, whose keys and values call the permutation. -/
abbrev probedOn [Fintype In] := Ideal.probedBy ((keyedOn expand In (shared (params In u))).crowd m)
  (padded (In := In) (Gp := Padded.Group (params In u)) (m := m))
variable {In u m} (A : Caller In u m)
/-- It computes Ascon's permutation. -/
def Caller.real : Foe In u m := ⟨A.S, A.start, fun k => solve (both Ascon.P) (A.tree k)⟩
def Caller.watched (pk : Fin m → PK) (t : Own In m) :
    Prog _ (Two (Inner In u m) fun _ : Bool × Block => Block) (List ((Fin m × In) × Block)) :=
  (watching (onward (front pk t)) (fun L => Sum.elim (guess pk L) fun _ => none)
    (fun g => left (call (R := Inner In u m) (.inr (.inr g)))) (A.tree pk) []).shadow (Unrolled.beside unflag 0 A.start)
variable [Fintype In] [Fintype (Pt (params In u))] [Fintype (St In)] (ν : ℕ)
def reorder : (c : (Oracle In u ⊕ (probed In u m).Ask) ⊕ Bool × Block) →
    Prog _ (Two (OnP (V := V (params In u)) expand In) (probedOn In u m).Reply)
    (Two (Two (Oracles In u) (probed In u m).Reply) (fun _ => Block) c)
  | .inl (.inl c) => left (left (call c)) | .inr a => left (right (call a))
  | .inl (.inr r) => right (call (R := (probedOn In u m).Reply) r)
/-- **The predictor, with the calls of the permutation passed on.** -/
def predictorOn : (probedOn In u m).Player (List ((Fin m × In) × Block)) := fun pk => Prog.via reorder do
  let d ← left (left (each m fun i => (frameOf In u).read (pk i))); let t ← sample (unif (Own In m))
  Prod.fst <$> (A.watched pk t).serve (onward (back pk ν d)) []
/-- At Ascon's permutation the attacker keeps its counts, and the two predictors have one chance. The second has the counts of
PredictingAny128. -/
def CrateLands : Prop := ∀ (In : Type) [Fintype In] (u : Setting) [Fintype (Pt (params In u))] [Fintype (St In)] (m ν : ℕ)
  (A : Caller In u m) (q d h n : ℕ), 0 < ν → A.Caps (Sum.elim Sum.isLeft all) 1 q d h →
  (∀ k, Law.Calls (Sum.elim Sum.isRight fun _ => false) (A.tree k).skel n) →
  let S := probedOn In u m; let B := predictorOn A ν; let r := 2 ^ (ν + 1) - 2
  (A.real.Caps Sum.isLeft 1 q d h ∧ ∀ k, Law.Calls Sum.isRight (A.real.tree k).skel n) ∧
  (∀ g, (probed In u m).chance (aesWorld In u) ((probed In u m).predicts g) (predictor ν A.real) =
    S.chance (beside (aesWorld In u) (.fixed (both Ascon.P))) (S.predicts g) B) ∧
  Played S.mark onP r (3 * q) (3 * d) (r * (2 * h + n * (2 * nvHide (params In u)))) B ∧
  Played S.mark onChecksAny 1 (3 * q) (3 * d) (2 * h + 2 * n + 3 * m) B ∧ ∀ pk, Law.Calls requests (B pk) n
/-- The work counts requests as rounds, 2 nvHide calls for each, and 1280 calls for each key. -/
def idealWork (In : Type) (u : Setting) (m q d h n : ℕ) : ℝ :=
  work q (max d (n + 2 : ℕ)) (h + 1280 * m + n * (2 * nvHide (params In u)) + 1 : ℕ)
/-- **The figure,** for ν = 2. At an ideal permutation the predictor's chance p and the error of hiding e add to at most
499 W / 2^128 + z, where z is 2^-34 or 2^-54 with a share 2^-320 for each input of each owner. So in this W the bound on δ is again
10 + log₂ (4 d + 1) bits short. -/
def CrateJoined : Prop := ∀ (In : Type) [Fintype In] (u : Setting) [Fintype (Pt (params In u))] [Fintype (St In)] (m : ℕ)
  (A : Caller In u m) (q d h n : ℕ), u.Crate → u.Wired → A.Caps (Sum.elim Sum.isLeft all) 1 q d h →
  (∀ k, Law.Calls (Sum.elim Sum.isRight fun _ => false) (A.tree k).skel n) → n + m < 2 ^ 64 →
  let S := probedOn In u m; let W := idealWork In u m q d h n
  let p := S.chance (idealWorld expand In (ideal _)) (S.predicts (q + 1)) (predictorOn A 2)
  let γ := S.chance (beside (aesWorld In u) (.fixed (both Ascon.P))) (S.predicts (q + 1)) (predictorOn A 2) - p
  let e := quantumErr (params In u) 2 n (work q d (h + 1280 * m + n * npHide (params In u) : ℕ))
  let δ := (honestly In u m).delta (beside (aesWorld In u) (.random fun _ => unif Dg)) (fun _ => unif Dg) A.real.shadow
  ∀ s ∈ [(64, 34), (32, 54)], n ≤ 2 ^ s.1 → W ≤ 2 ^ 122 → let z : ℝ := 1 / 2 ^ s.2 + m * card In / 2 ^ 320
    p + e ≤ 499 * W / 2 ^ 128 + z ∧ δ ≤ √((4 * d + 1) * (499 * W / 2 ^ 128 + z + γ)) + keyErr m ∧
    ((4 * d + 1) * W ≤ 2 ^ 117 → (4 * d + 1) * z ≤ 1 / 2 ^ 8 → δ ≤ 1 / 2 + √((4 * d + 1) * γ) + keyErr m)
abbrev TesterOn (In : Type) (u : Setting) (m : ℕ) :=
  Attacker (outputs In u m).Pub (_ ⊕ Bool × Block) (Two (outputs In u m).Tests fun _ => Block) Prop
def TesterOn.real (A : TesterOn In u m) : QuantumTester In u m := ⟨A.S, A.start, fun k => solve (both Ascon.P) (A.tree k)⟩
/-- The tester inside Core's reduction, with the calls of the permutation passed on. -/
def TesterOn.answering (A : TesterOn In u m) (b : Bool) : Caller In u m :=
  let c := (outputs In u m).answers (fun _ => unif Dg) b
  A.inside ⟨c.σ, fun k => left (c.first k), onward c.host, fun a s => left (c.last a s)⟩
/-- **Pseudorandomness.** Each of the two players adds a root of CrateJoined. -/
def TesterJoined : Prop := ∀ (In : Type) [Fintype In] (u : Setting) [Fintype (Pt (params In u))] [Fintype (St In)] (m : ℕ)
  (A : TesterOn In u m) (q d h n : ℕ), u.Crate → u.Wired → A.Caps (Sum.elim Sum.isLeft all) 1 q d h →
  (∀ k, Law.Calls (Sum.elim Sum.isRight fun _ => false) (A.tree k).skel n) → n + m < 2 ^ 64 →
  let S := probedOn In u m; let W := idealWork In u m q d h n; let B b := predictorOn (A.answering b) 2
  let γ b := S.chance (beside (aesWorld In u) (.fixed (both Ascon.P))) (S.predicts (q + 1)) (B b) -
    S.chance (idealWorld expand In (ideal _)) (S.predicts (q + 1)) (B b)
  ∀ s ∈ [(64, 34), (32, 54)], n ≤ 2 ^ s.1 → W ≤ 2 ^ 122 →
    let root b := √((4 * d + 1) * (499 * W / 2 ^ 128 + (1 / 2 ^ s.2 + m * card In / 2 ^ 320) + γ b))
    |(outputs In u m).pseudorandom (beside (aesWorld In u) (.random fun _ => unif Dg)) (fun _ => unif Dg) A.real.shadow| ≤
      root true + root false + 2 * keyErr m
end Vrf.Symmetric.AsconVrf.Owners
