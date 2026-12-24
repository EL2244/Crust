import TowerProofs.SlotPrograms
/-! tagOk: keys and tags of a child's body are those of the node's layout. -/
namespace TowerProofs.SlotProgramsModel.Tag
/-- a constant and terms (coefficient, view, register) -/
abbrev Lin := Q × List (Q × Nat × Nat)
def Lin.add (a b : Lin) : Lin := (a.1 + b.1, a.2 ++ b.2)
def Lin.sc (c : Q) (a : Lin) : Lin := (c * a.1, a.2.map fun t => (c * t.1, t.2))
def reg (r : Nat) : Lin := (0, [(1, 0, r)])
def ky (a b : Nat) : Q := Q.of (a * 2 ^ 64 + b * 2 ^ 96)
variable (VT : Array (Array Q)) (fd : Lin × Lin) (ns : Nat)
def img (v i : Nat) : Q := if v = 0 then Q.of (2 ^ i) else (VT.getD v #[]).getD i 0
def col (r i : Nat) : List (Q × Nat × Nat) → Q
  | [] => 0
  | t :: l => if t.2.2 = r ∧ img VT t.2.1 i ≠ 0 then t.1 * img VT t.2.1 i + col r i l else col r i l
/-- the form is 0 for all values of the registers -/
def nul (a : Lin) : Bool := a.1 = 0 && (a.2.map (·.2.2)).eraseDups.all fun r => (List.range 128).all fun i => col VT r i a.2 = 0
def idx : Nat → List Lin → Lin
  | _, [] => (0, [])
  | i, b :: l => (b.sc (ky 0 (2 ^ i))).add (idx (i + 1) l)
/-- (k0, k1) = key(l | y << 8, j << |b| | b) -/
def isKey (l y j : Nat) (b : List Lin) (k0 k1 : Lin) : Bool := nul VT (k0.add fd.1) && nul VT (k1.add (fd.2.add (Lin.add (ky (l + 256 * y) (j * 2 ^ b.length), []) (idx 0 b)))) && l < 256 && j * 2 ^ b.length < 2 ^ 32 && b.length ≤ 32
def path (l j : Nat) : Nat → List (Lin × Lin × Lin) → Bool
  | _, [] => true
  | y, s :: p => isKey VT fd l y j (p.map (·.1)) s.2.1 s.2.2 && path l j (y + 1) p
def sqOk (rd : Nat) (k : List Q) : Bool := rd < 2 ^ 32 && k.zipIdx.all fun x => x.1 = ky rd x.2
/-- the form is 0 or 1 for all values of the registers -/
def bitL (a : Lin) : Bool := (a.1 = 0 ∨ a.1 = 1) && a.2.all fun t => (List.range 128).all fun i => let y := t.1 * img VT t.2.1 i; y = 0 ∨ y = 1
def fresh (D : Array Lin) (n : Nat) : Array Lin := D ++ (List.range' D.size n).map reg
/-- D = definitions of the registers, G = ground bits of the draws to come, C = nonzero constants to come, rd = round -/
def tagOk : List HI → Array Lin → List Nat → List Nat → Nat → Bool
  | .snd :: .ar (.form [(c, v, r)] t) :: .ar (.enf [] u) :: .coin k :: p, D, g :: G, C, rd => (r = D.size ∧ u = r + 1 ∧ 0 < g ∧ t = Q.of (rd * 2 ^ 32 + g * 2 ^ 64)) &&
      ((List.range 128).all fun i => c * img VT v i = if i < (if g ≤ 10 then 16 else if g ≤ 18 then 24 else 32) then 0 else Q.of (2 ^ i)) && sqOk rd k && tagOk p (fresh D (4 + 4 * k.length)) G C (rd + 1)
  | .cns [t] :: .coin k :: p, D, g :: G, C, rd => (g = 0 ∧ t = Q.of (rd * 2 ^ 32)) && sqOk rd k && tagOk p (fresh D (2 + 4 * k.length)) G C (rd + 1)
  | .cns [t] :: p, D, G, C, rd => if t = 0 then tagOk p D G C rd else C.head?.map Q.of = some t && tagOk p D G C.tail rd
  | .ar (.form ts c) :: p, D, G, C, rd => ts.all (·.2.2 < D.size) && tagOk p (D.push (c, ts)) G C rd
  | .ar (.enf ..) :: p, D, G, C, rd | .com :: p, D, G, C, rd => tagOk p D G C rd
  | .ar _ :: p, D, G, C, rd | .snd :: p, D, G, C, rd => tagOk p (fresh D 1) G C rd
  | .stm :: p, D, G, C, rd => tagOk p (fresh D ns) G C rd
  | .opn l nb qs tk :: p, D, G, C, rd => let h := (qs.headD ⟨0, 0, 0, 0, []⟩).st.length
      (qs.all fun q => let q := q.map (D.getD · (0, [])); isKey VT fd (l - 1) 0 q.j (q.st.map (·.1)) q.k0 q.k1 && path VT fd (l - 1) q.j 1 q.st && q.gi + q.st.length = tk.length + h && (q.gi + q.st.length ≤ 32 && q.st.all (bitL VT ·.1))) &&
      (tk.zipIdx.all fun x => x.1.zipIdx.all fun y => y.1 = ky (l - 1 + 256 * (h + 1 + x.2)) y.2) && (l ≠ 1 ∧ l ≤ 256) && tagOk p (fresh D (nb * qs.length)) G C rd
  | [.fin], _, [], [], _ => true
  | _, _, _, _, _ => false
/-- for a body that serves the digests fds: one constant, or registers 0, 1 before the class bits -/
def tagK (VT : Array (Array Q)) (fds : List (Q × Q)) (ns : Nat) (p : List HI) (G C : List Nat) : Bool := match fds with
  | [q] => tagOk VT ((q.1, []), (q.2, [])) ns p (fresh #[] 0) G C 0
  | l => tagOk VT (reg 0, reg 1) ns p (fresh #[] (2 + l.length)) G C 0
end TowerProofs.SlotProgramsModel.Tag
