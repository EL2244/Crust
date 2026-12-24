import Vrf.Symmetric.Statement.CrateQuantum
import Vrf.Symmetric.Predict.Statement
/-! # The crate's game of prediction for an ideal permutation

An attacker may also call a permutation in superposition. When it computes Ascon's, it is an attacker of CrateQuantum. The
predictor passes these calls on, so the bound for an ideal permutation applies to it. -/
noncomputable section
namespace Vrf.Symmetric
open Classical Common Vrf.Core Vole Vole.Cipher Qrom Quantum Fintype

section Solve
variable {Q M G σ α : Type} {R : Q → Type} {RM : M → Type} {RG : G → Type} {S : Regs}
def solving (π : (m : M) → RM m) : (c : Q ⊕ M) → Prog Q R (Two R RM c) | .inl x => call x | .inr m => pure (π m)
/-- The tree that computes π in the place of the further calls. -/
def solve (π : (m : M) → RM m) : Tree S (Q ⊕ M) (Two R RM) α → Tree S Q R α
  | .ret a => .ret a
  | .draw p k => .draw p fun b => solve π (k b)
  | .ask (.inl x) k => .ask x fun r => solve π (k r)
  | .ask (.inr m) k => solve π (k (π m))
  | .act m op k => .act m op fun o => solve π (k o)
  | .layer l f k => .layer l (fun x => (f x).via (solving π)) (solve π k)
/-- A host with the further calls passed on. -/
def onward (h : (x : Q) → σ → Prog G RG (R x × σ)) : (c : Q ⊕ M) → σ → Prog (G ⊕ M) (Two RG RM) (Two R RM c × σ)
  | .inl x, s => left (h x s) | .inr m, s => (·, s) <$> right (call m)
end Solve

namespace AsconVrf
variable (In : Type) (u : Setting)
abbrev Caller' := Attacker (outputs In u).Pub (((Oracle In u ⊕ Point In) ⊕ (outputs In u).Ask) ⊕ Bool × Block)
  (Two (Two (Two (Oracles In u) fun _ => Dg) (outputs In u).Reply) fun _ => Block) Prop
/-- The owner of the game of prediction, whose key and values call the permutation. -/
abbrev probedOn [Fintype In] :=
  Ideal.probedBy (keyedOn expand In (shared (params In u))) (padded (In := In) (Gp := Padded.Group (params In u)))
variable {In u} (A : Caller' In u)
/-- It computes Ascon's permutation. -/
def Caller'.real : Foe In u := ⟨A.S, A.start, fun k => solve (both Ascon.P) (A.tree k)⟩
def Caller'.watched (pk : PK) (t : Own In) : Prog _ (Two (Inner In u) fun _ : Bool × Block => Block) (List (In × Block)) :=
  (watching (onward (front t)) (fun L => Sum.elim (guess pk L) fun _ => none)
    (fun g => left (call (R := Inner In u) (.inr (.inr g)))) (A.tree fun _ => pk) []).shadow (Unrolled.beside unflag 0 A.start)
variable [Fintype In] [Fintype (Pt (params In u))] [Fintype (St In)] (ν : ℕ)
/-- The calls in the order of the mode's games. -/
def reorder : (c : (Oracle In u ⊕ (probed In u).Ask) ⊕ Bool × Block) → Prog _ (Two (OnP (V := V (params In u)) expand In) (probedOn In u).Reply)
    (Two (Two (Oracles In u) (probed In u).Reply) (fun _ => Block) c)
  | .inl (.inl c) => left (left (call c)) | .inr a => left (right (call a))
  | .inl (.inr m) => right (call (R := (probedOn In u).Reply) m)
/-- **The predictor, with the calls of the permutation passed on.** -/
def predictorOn : (probedOn In u).Player (List (In × Block)) := fun pk => Prog.via reorder do
  let d ← left (left ((frameOf In u).read pk)); let t ← sample (unif (Own In))
  Prod.fst <$> (A.watched pk t).serve (onward (back pk ν d)) []

/-- A claim on each attacker with q calls of oracles and of the permutation in d layers, h classical ones and n requests. -/
def EachCaller (C : ∀ (In : Type) [Fintype In] (u : Setting) [Fintype (Pt (params In u))] [Fintype (St In)] (_ν : ℕ), Caller' In u →
    (_q _d _h _n : ℕ) → Prop) : Prop :=
  ∀ (In : Type) [Fintype In] (u : Setting) [Fintype (Pt (params In u))] [Fintype (St In)] (ν : ℕ) (A : Caller' In u) (q d h n : ℕ),
    u.Crate → u.Wired → 0 < ν → A.Caps (Sum.elim Sum.isLeft all) 1 q d h →
    (∀ k, Law.Calls (Sum.elim Sum.isRight fun _ => false) (A.tree k).skel n) → C In u ν A q d h n
/-- At Ascon's permutation the attacker has the counts of CrateQuantum, and the two predictors have one chance. The second has
the counts of Predicting128. -/
def CrateLands : Prop := EachCaller fun In _ u _ _ ν A q d h n =>
  let S := probedOn In u; let B := predictorOn A ν; let r := 2 ^ (ν + 1) - 2
  (A.real.Caps Sum.isLeft 1 q d h ∧ ∀ k, Law.Calls Sum.isRight (A.real.tree k).skel n) ∧
  (∀ g, (probed In u).chance (aesWorld In u) ((probed In u).predicts g) (predictor ν A.real) =
    S.chance (beside (aesWorld In u) (.fixed (both Ascon.P))) (S.predicts g) B) ∧
  ∀ pk, Counted S.mark onP r (3 * q) (3 * d) (r * (2 * h + n * (2 * nvHide (params In u)))) (B pk) ∧
    Counted S.mark onChecks 1 (3 * q) (3 * d) (2 * h + 2 * n + 3) (B pk) ∧ Law.Calls requests (B pk) n
/-- The work of the figure. It counts requests as rounds, and 2 nvHide calls for each. -/
def idealWork (In : Type) (u : Setting) (q d h n : ℕ) : ℝ :=
  work q (max d (n + 2 : ℕ)) (h + 1280 + n * (2 * nvHide (params In u)) : ℕ)
/-- **The figure,** for ν = 2 and inputs of 32 bytes. With an ideal permutation in the game, the root of CrateQuantum is
√((4 d + 1) (492 W / 2^128 + z)), where z is 2^-34 for 2^64 requests and 2^-55 for 2^32. One root stays below 1/2 up to
W = 2^117 / (4 d + 1), and two roots up to 2^115 / (4 d + 1). Key search reaches 1/2 at 2^127. So in this W, δ is
10 + log₂ (4 d + 1) bits short, and pseudorandomness 12 + log₂ (4 d + 1). CrateRange has the range in queries. -/
def CrateIdeal : Prop := EachCaller fun In _ u _ _ ν A q d h n => ν = 2 → card In ≤ 2 ^ 256 →
  let S := probedOn In u; let W := idealWork In u q d h n
  let x := S.chance (idealWorld expand In (ideal _)) (S.predicts (q + 1)) (predictorOn A ν) +
    quantumErr (params In u) ν n (work q d (h + 1280 + n * npHide (params In u) : ℕ))
  ∀ s ∈ [(64, 34), (32, 55)], n ≤ 2 ^ s.1 → W ≤ 2 ^ 122 → x ≤ 492 * W / 2 ^ 128 + 1 / 2 ^ s.2 ∧
    ((4 * d + 1) * W ≤ 2 ^ 117 → 4 * d + 1 ≤ 2 ^ (s.2 - 7) → √((4 * d + 1) * x) ≤ 1 / 2) ∧
    ((4 * d + 1) * W ≤ 2 ^ 115 → 4 * d + 1 ≤ 2 ^ (s.2 - 9) → √((4 * d + 1) * x) ≤ 1 / 4)
/-- **The range in queries.** A row (a, b, c) is for 2^a requests, the limit 2^b and depths up to 2^c. The premise on W fails from
(4 d + 1) q = 2^(b - a - 2) on, which is 2^51 and 2^49 after 2^64 requests, and 2^83 and 2^81 after 2^32. It holds at half of that. -/
def CrateRange : Prop := ∀ (In : Type) (u : Setting), u.Crate → ∀ q d h n : ℕ,
  ∀ s ∈ [(64, 117, 21), (64, 115, 19), (32, 117, 32), (32, 115, 32)],
  (2 ^ s.1 ≤ n → (4 * d + 1) * idealWork In u q d h n ≤ 2 ^ s.2.1 → (4 * d + 1) * q < 2 ^ (s.2.1 - s.1 - 2)) ∧
  (n ≤ 2 ^ s.1 → d ≤ 2 ^ s.2.2 → (4 * d + 1) * q ≤ 2 ^ (s.2.1 - s.1 - 3) → (4 * d + 1) * h ≤ 2 ^ (s.2.1 - 7) →
    (4 * d + 1) * idealWork In u q d h n ≤ 2 ^ s.2.1)
end AsconVrf
end Vrf.Symmetric
