import Vrf.Qrom.Statement.Keyed
/-! # Small games that meet the premises on keyed calls, and show which terms are needed

No small case shows that the term in batches is needed. -/
noncomputable section
namespace Vrf.Qrom.Keyed.Witness
open Classical Common Quantum

/-- The four parts of `Bad`. -/
def part {K Sec : Type} {M : K → Type} [∀ k, AddCommGroup (M k)] (ν : PMF Sec) (Q : ℕ) (ε : ℝ) (s : Sec) (l : Log M Sec) :
    Fin 4 → Prop :=
  ![Q < l.length, ∃ a, ε < loadIn ν l a, ∃ b, ε < loadOut ν l b, ¬ (l.map fun r => (⟨r.1.key, r.1.z s⟩ : Sigma M)).Nodup]
def Parts : Prop := ∀ (K Sec : Type) (M : K → Type) [∀ k, AddCommGroup (M k)] (ν : PMF Sec) Q ε s (l : Log M Sec),
  Bad ν Q ε s l ↔ ∃ i, part ν Q ε s l i
/-- Some game meets the premises of `Within`, its event has the chances `real` and `ideal`, and no part of `Bad` outside
`out` occurs in the ideal game. -/
def Case (q d h b Q : ℕ) (ε η real ideal : ℝ) (out : Set (Fin 4)) : Prop :=
  ∃ (K Sec T G α : Type) (M : K → Type) (U : T → Type) (RG : G → Type) (_ : Fintype K) (_ : ∀ k, Fintype (M k))
    (_ : ∀ k, AddCommGroup (M k)) (ν : PMF Sec) (test : Option Sec → (x : T) → U x) (E : Env G RG) (a : G → Bool)
    (A : Attacker Unit (Call M Sec T G) (Call.Reply U RG) α) (V : α × Sec × Log M Sec → Prop),
    Tabled E a ∧ 0 ≤ ε ∧ (∀ x, Core.mass ν {s | test (some s) x ≠ test none x} ≤ η) ∧
    A.Meets Call.counted (Law.Plain (Call.oracle a) · 1) q d h ∧ Law.Calls Call.batch (A.tree ()).skel b ∧
    (0 < b → ¬ Law.Calls Call.batch (A.tree ()).skel (b - 1)) ∧
    chance ν test E true (A.shadow ()) V = real ∧ chance ν test E false (A.shadow ()) V = ideal ∧
    chance ν test E false (A.shadow ()) (fun r => ∃ i ∉ out, part ν Q ε r.2.1 r.2.2 i) = 0
/-- The value of `Split`. -/
def split (q d h b Q : ℕ) (ε η : ℝ) : ℝ := 2 * √(max (2 * ε) η * q * d) + √(8 * ε * q * b) + max (2 * ε) η * h + 2 * Q * ε

/-- One classical test of a secret among eight meets the bound exactly, and one test in superposition gains 7/16 under a
bound below 1. -/
def Tests : Prop := Case 0 0 1 0 0 0 (1 / 8) (1 / 8) 0 ∅ ∧ split 0 0 1 0 0 0 (1 / 8) = 1 / 8 ∧
  Case 1 1 0 0 0 0 (1 / 8) (7 / 16) 0 ∅ ∧ split 1 1 0 0 0 0 (1 / 8) < 1
/-- One call `P(s) + s` on 1,024 blocks, and three queries of `P`, classical or in one layer. -/
def Queries : Prop := Case 0 0 3 1 1 (1 / 1024) 0 (3 / 1024) (3 / 1024 ^ 2) ∅ ∧ split 0 0 3 1 1 (1 / 1024) 0 < 1 ∧
  Case 3 1 0 1 1 (1 / 1024) 0 (3 / 1024) (3 / 1024 ^ 2) ∅ ∧ split 3 1 0 1 1 (1 / 1024) 0 < 1
/-- Two calls with distinct inputs and one mask never agree in the real game. -/
def Outputs : Prop := Case 0 0 0 1 2 (2 / 1024) 0 0 (1 / 1024) ∅
/-- The bound fails without the term in layers, without both roots' share of `ε`, without either share of the classical
term, and without `2 Q ε`. -/
def Terms : Prop :=
  (¬ Within fun q _ h b Q ε η => √(8 * ε * q * b) + max (2 * ε) η * h + 2 * Q * ε) ∧
  (¬ Within fun q d h _ Q ε η => 2 * √(η * q * d) + max (2 * ε) η * h + 2 * Q * ε) ∧
  (¬ Within fun q d h b Q ε η => 2 * √(max (2 * ε) η * q * d) + √(8 * ε * q * b) + 2 * ε * h + 2 * Q * ε) ∧
  (¬ Within fun q d h b Q ε η => 2 * √(max (2 * ε) η * q * d) + √(8 * ε * q * b) + η * h + 2 * Q * ε) ∧
  ¬ Within fun q d h b _ ε η => 2 * √(max (2 * ε) η * q * d) + √(8 * ε * q * b) + max (2 * ε) η * h
/-- Each part of `β` is needed: where only that part occurs, the gap passes the rest of the bound. The cases are two calls
at `Q = 0`, a known input, a missing mask, and one call made twice. -/
def EachPart : Prop :=
  (Case 0 0 0 1 0 (2 / 1024) 0 0 (1 / 1024) {0} ∧ split 0 0 0 1 0 (2 / 1024) 0 < 1 / 1024) ∧
  (Case 0 0 1 1 1 (1 / 1024) 0 1 (1 / 1024) {1} ∧ Case 0 0 1 1 1 (1 / 1024) 0 1 (1 / 1024) {2} ∧
    split 0 0 1 1 1 (1 / 1024) 0 < 1 - 1 / 1024) ∧
  Case 0 0 0 1 2 (2 / 1024) 0 1 (1 / 1024) {3} ∧ split 0 0 0 1 2 (2 / 1024) 0 < 1 - 1 / 1024
/-- The quantified types have members, and random oracles are a side world. -/
def Lives : Prop := ∀ (K Sec T G α : Type) (M : K → Type) (U : T → Type) (RG : G → Type) [∀ k, AddCommGroup (M k)],
  Nonempty (Log M Sec) ∧ Nonempty (Call M Sec T G) ∧ (Nonempty K → Nonempty (Req M Sec)) ∧
  (Nonempty α → ∀ a, ∃ A : Attacker Unit (Call M Sec T G) (Call.Reply U RG) α,
    A.Meets Call.counted (Law.Plain (Call.oracle a) · 1) 0 0 0 ∧ Law.Calls Call.batch (A.tree ()).skel 0) ∧
  ∀ (ω : (x : G) → PMF (RG x)) a, Tabled (Env.random ω) a
def Claim : Prop := (Split ↔ Within split) ∧ Parts ∧ Tests ∧ Queries ∧ Outputs ∧ Terms ∧ EachPart ∧ Lives
end Vrf.Qrom.Keyed.Witness
