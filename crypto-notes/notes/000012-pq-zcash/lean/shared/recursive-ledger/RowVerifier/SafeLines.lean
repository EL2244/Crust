import RowVerifier.UniformCoins
import RowVerifier.RowKnowledge
import RowVerifier.FixedProgram
/-! Each line is safe, and what it extracts opens u. -/
open Classical
namespace CompiledCircuits.BlakeRowVerifier
open TowerField Leaf TowerProofs TowerProofs.SlotPrograms TowerProofs.SqueezeOracle LedgerRules.ChainCircuits
attribute [local irreducible] TowerProofs.SqueezeOracle.fK fD instFintypeQ
set_option maxRecDepth 100000 in
theorem pin_lay : pin.lay = true ∧ pin.okV = true := by decide +kernel
/-- what the verifier of a row returns: the type (eQ.row c g x).C.O, the same for all g and x -/
abbrev Par.RowOut (c : Par) := (Fin (c.s.r + 1) → Q × Q) × Polynomial Q
/-- the words read off the table T under the cap -/
noncomputable def Par.wit (c : Par) (x : List K) (T : List (Tab (List K))) (z : c.RowOut) : ℕ → K := (eQ.row c 0 x).F.wit ((eQ.row c 0 x).C.ex T z)
/-- x = (label, u): u = H_202(al, H_201(ask)), with al, ask in the words y from n on -/
def Opens (net : UInt64) (chw : W4) (n : ℕ) (x : List K) (y : ℕ → K) : Prop := decW (dg x 4) = hashT net chw 202 [lane y 32 n, hashT net chw 201 [lane y 0 n, lane y 0 (n + 8)]]
theorem Emb.wit_row {F : Type} [Field F] (e : Emb F) (c : Par) (g x T z) : (e.row c 0 x).F.wit ((e.row c 0 x).C.ex T z) = (e.row c g x).F.wit ((e.row c g x).C.ex T z) := rfl
theorem Par.wit_row (c : Par) (g x T z) : c.wit x T z = (eQ.row c g x).F.wit ((eQ.row c g x).C.ex T z) := eQ.wit_row c g x T z
theorem row_safe {c : Par} {n net chw} (o : c.ok = true) (l : c.lay = true) (h : c.P.checkB n (tagCv net chw 201) (tagCv net chw 202) = true) (g x u) :
    IOP.Safe (1 / 2 ^ (128 + c.s.x)) (fun T z => Opens net chw n x (c.wit x T z)) (eQ.row c g x).V [u] :=
  (Row.sound (eQ.row_ok card_Q o l g x) u).mono le_rfl fun _ _ _ H => c.wit_row g .. ▸ rel (d := dg x 4) h (fun i l => by interval_cases i <;> rfl) H
#print axioms row_safe
#print axioms pin_lay
end CompiledCircuits.BlakeRowVerifier
