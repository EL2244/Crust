import TowerProofs.SlotPrograms
/-! The converse validator: every row, claim and call of a program is met by the values of a run of its text. tm = when a place gets its value (advice). -/
namespace TowerProofs.SlotProgramsModel.Full
variable (τ : Tb) (tm : Nat → Nat)
def T (p : Nat) : Nat := if 52 ≤ p % 4096 then 0 else tm p
def cp (c g : Nat) : Nat := c / 2 * 4096 + 2 * g + c % 2
def new (n : Nat) (f : Fm) : Bool := f = pl ((hd f - 1) / 4096) && T tm ((hd f - 1) / 4096) = n
def old (n : Nat) (f : Fm) : Bool := f.all fun e => e.1 = 0 ∨ T tm ((e.1 - 1) / 4096) < n
def priors (n : Nat) : Ins Fm → Bool | .dot [p] [] => old tm n p.1 && old tm n p.2 | .tab _ g => g.all (·.all (old tm n)) | _ => false
def triv (ps : List (Fm × Fm)) (c : Fm) : Bool := nrm ps c = ⟨[], []⟩
def fresh (n : Nat) (e : Nat → Fm) (c : Nat) : Ins Fm → Bool
  | .inp | .div .. | .tab .. => new tm n (e 0)
  | .dot ps k => new tm n (e 0) || triv ps (e 0 ++ k)
  | .mux b .. => isBit τ.VT b && (List.range 4).all fun g => new tm (n + g) (e g)
  | .call _ _ a => (List.range 10).all fun g => T tm (cp c g) = n + g || g < 6 && triv [] (a.getD g [] ++ cw c g)
  | _ => true
def rows (e : Nat → Fm) (c : Nat) (i : Ins Fm) : List Row := match i with | .div .. => (symI τ e c i).2.1.take 1 | i => (symI τ e c i).2.1
/-- numbers of rows (3 j), claims (3 j + 1), calls (3 j + 2) -/
def marks (find : Row → Nat) (e : Nat → Fm) (c : Nat) (i : Ins Fm) (m : List Nat) : List Nat :=
  (rows τ e c i).filterMap (fun r => let r := nrm r.ps r.c; let j := find r; if τ.R[j]? = some r then some (3 * j) else none) ++ match i with | .tab .. => (3 * c + 1) :: m | .call .. => (3 * c + 2) :: m | _ => m
variable {σ : Type} (A : Adv σ)
def go : PG Fm → σ → Nat → List Nat → Option (List Fm × Nat × List Nat)
  | .ret a, _, n, m => some (a, n, m)
  | .op i k, s, n, m => let a := A.next s i; let e := (a.2.1.getD · []); let r := symI τ e a.2.2 i
      if r.2.2 && fresh τ tm n e a.2.2 i then go (k r.1) a.1 (n + 10) (marks τ A.find e a.2.2 i m) else none
/-- products and claims that the text does not read (pads, fillers) -/
def tail : List (Ins Fm × Fm × Nat) → Nat → List Nat → Option (Nat × List Nat)
  | [], n, m => some (n, m)
  | (i, f, c) :: l, n, m => if (symI τ (fun _ => f) c i).2.2 && new tm n f && priors tm n i then tail l (n + 10) (marks τ A.find (fun _ => f) c i m) else none
def nL : Nat := (τ.ct.size / 128 + 1) * 2 ^ τ.inb * 2
def set (z : Nat) (m : List Nat) : Array Bool := m.foldl (·.setIfInBounds · true) (.replicate z false)
def cover (n : Nat) (M : Array Bool) : Bool := (τ.R.all fun r => let j := A.find r; τ.R[j]? = some r ∧ M[3 * j]? = some true) && (List.range τ.C.size).all (fun j => M[3 * j + 1]? = some true) &&
  (List.range (nL τ)).all fun c => M[3 * c + 2]? = some true || (List.range 10).all fun g => decide (T tm (cp c g) < n) = decide (g < 6)
def full (s : σ) (v : PG Fm) (l : List (Ins Fm × Fm × Nat)) (sf : List Fm) : Bool := match go τ tm A v s 1 [] with
  | some (a, n, m) => a = sf && match tail τ tm A l n m with | some (n, m) => cover τ tm A n (set (3 * (τ.R.size + τ.C.size + nL τ)) m) | none => false
  | none => false
end TowerProofs.SlotProgramsModel.Full
def TowerProofs.SlotProgramsModel.ChainGlue.noPub (p : List TowerProofs.SlotProgramsModel.HI) : Bool := p.all fun | .ar (.pub _) => false | _ => true
