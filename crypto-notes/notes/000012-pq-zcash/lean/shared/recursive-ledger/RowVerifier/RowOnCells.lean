import RowVerifier.SliceRandomFunction
import RowVerifier.RowOracleProtocol
import RowVerifier.FieldConstants
/-! Row g of the text as a Row on cells of the slice, and its line. -/
namespace CompiledCircuits.BlakeRowVerifier
open TowerField Leaf TowerProofs TowerProofs.SlotPrograms TowerProofs.SqueezeOracle Classical
def ol (y : TowerProofs.SqueezeOracle.Out) : List K := y.1.l ++ y.2.l
/-- the 32 words of a cell: digest, upper half, three squeezes -/
def cw (y : Cell) (i : ℕ) : K := (ol y.1 ++ ol y.2.1 ++ ol y.2.2.1 ++ ol y.2.2.2).getD i 0
def gr (g : ℕ) (y : Cell) : Prop := cw y 7 &&& .ofNat 64 ((2 ^ g - 1) * 2 ^ 32) = 0
variable {F : Type} [Field F] [CharP F 2] (e : Emb F) (c : Par)
def Emb.el (y : Cell) (i : ℕ) : F := e.k (cw y (2 * i), cw y (2 * i + 1))
def Emb.dK (m : List K) (i : ℕ) : F := e.k (m.getD (2 * i) 0, m.getD (2 * i + 1) 0)
def Emb.dA (g : ℕ) (m : List K) (i : ℕ) : F := let n := if m.length < 4 * c.G then 1 else 2; if i < n then e.dK m (n * g + i) else 0
def plc (y : Cell) (j : Fin c.s.t) : Fin (2 ^ c.s.d) := ⟨(cw y (8 + j.1 / 4)).toNat / 2 ^ (16 * (j.1 % 4)) % 2 ^ c.s.d, Nat.mod_lt _ (Nat.two_pow_pos _)⟩
noncomputable def Emb.row (g : ℕ) (x : List K) : Row F (Fin c.s.t → Fin (2 ^ c.s.d)) (List K) Cell (List K) where
  F := e.F3 c (x.getD · 0) e.dK (fun n y => if gr (c.s.x + n) y then some (e.el y 2) else none) fun y => if gr (c.s.x + 3) y then some fun i => e.el y (4 + if (i : ℕ) < 6 then i.1 else i.1 + 1) else none
  C := e.C3 c (x.getD · 0) e.dK (fun y i => (e.el y (4 + 2 * i.1), e.el y (4 + (2 * i.1 + 1)))) fun y => if gr c.s.gq y then some (plc c y) else none
  dA := e.dA c g
  co y := e.el y 2
  cl y := if gr (c.s.x + 2) y then some (e.el y 2, e.el y 0) else none
/-- blocks of the message that ends at call j; segments (calls, ends in a coin) from call i -/
def blOf : ℕ → List (ℕ × Bool) → ℕ → ℕ
  | _, [], _ => 0
  | i, x :: l, j => if j + 1 < i + x.1 then 0 else if j + 1 = i + x.1 then (if x.2 then x.1 else 0) else blOf (i + x.1) l j
def nb (n : ℕ) : ℕ := (n + 7) / 8
def Par.nc := (c.s.t + 1) / 2
def Par.sf := c.fr.map fun x => (nb (2 * x.1), true)
def Par.sj := c.ax.map fun x => (nb (c.G * (2 * x.1)), true)
/-- calls of the row's own steps -/
def Par.nr := 1 + c.nc + (c.sf.map (·.1)).sum
def rt (i : ℕ) : ℕ → List (ℕ × Bool) | 0 => [(tg 2 1 i, true), (tg 2 0 i, true)] | l + 1 => (tg 3 (l + 1) (i / 2 ^ (l + 1)), false) :: rt i l
def Par.ln (g : ℕ) : Ln where
  sc i := if i < c.nr % 256 then tg 1 i 0 else tg 9 (g + i - c.nr % 256) 0
  inj a b h := by dsimp only [tg] at h; split_ifs at h <;> omega
  fd := dg c.DK 0
  nc := c.nc
  bl := blOf 0 ((1, false) :: (c.nc, true) :: c.sf ++ (c.G - g, false) :: c.sj)
  top i := 1 + i / 2 ^ c.s.d / 2
  rt i := rt i c.s.d
/-- what the layout asks of the numbers -/
def Par.lay : Bool := c.nr < 256 ∧ c.G + (c.sj.map (·.1)).sum ≤ 256 ∧ 4 ≤ c.G ∧ c.s.r ≤ 5 ∧ 0 < c.s.d ∧ c.s.w ≤ 5 ∧ 1 ≤ c.s.w ∧ c.s.x ≤ 29 ∧ c.s.gq ≤ 32 ∧ c.DK.length = 4 ∧ c.JK.length = 4
end CompiledCircuits.BlakeRowVerifier
