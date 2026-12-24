import WrittenTop.TopChainTheorems
import WrittenTop.EarlyTestDefs
/-! The block proof at a format and program, with the early prover.  DEFINITIONS ONLY. -/
open Finset Classical
namespace TowerProofs
variable {K Msg Cell S : Type} [Field K] [Fintype K] [CharP K 2] [Fintype Cell] [Nonempty Cell]
open PT AV in
/-- The front of the proof has n0 messages: every run of it that ends has that many, and some run ends. -/
def TopA.Front (a : TopA K Msg Cell S) (n0 : ℕ) : Prop :=
  (∀ md g π cc o, play (fx cc) (a.Z.front a.N a.dX a.pre a.Y a.x a.enc md g π) [] = some o → o.1.length = n0) ∧
    ∃ cc, play (fx cc) (a.Z.front a.N a.dX a.pre a.Y a.x a.enc none 0 0) [] ≠ none
/-- The early prover for the data `a`: it makes exactly the tests `Alive`, takes the least nonce below 2^(G+8) whose answer
is `good` (the call that absorbs the last four words has no test), and Sim runs on the table D0. -/
noncomputable def TopA.early (a : TopA K Msg Cell S) (U : MkG.Up a.N) (D0 : a.Z.La a.N a.Y → ℕ → K) (z1 : K) (n G : ℕ) (good : Cell → Prop)
    (y0 : {y // good y}) (pack : (Fin 33 → K) ≃+ MkG.ColA a.Fq) : TopB K Msg Cell S (Fin (2 ^ 32)) where
  toTopA := a
  U := U
  D0 := D0
  z1 := z1
  n := n
  grd i y := i + 1 ≠ U.n0 → good y
  y0 := ⟨y0, fun _ => y0.2⟩
  cap _ ν := ν.1 < 2 ^ (G + 8)
  go := a.Z.Alive a.N a.dX a.pre a.Y a.x a.enc a.Fq a.Mc a.JR a.p0 U
  pack := pack
namespace ReferenceVerifier
open PT AV WeightExact Fmt IndexMaps SlotProgramsModel
attribute [local irreducible] instFintypeQ
/-- an answer: a word of ground bits and 4096 challenge words -/
abbrev Ans := Q × (Fin 4096 → Q)
def ansCoin : Coin Ans := ⟨4096, Prod.fst, Prod.snd, fun _ => le_rfl⟩
/-- the first G ground bits vanish -/
def ground (G : ℕ) (τ : Q) : Prop := ∀ i < G, τ.bit i = false
variable {Msg : Type} (c : Coin Cell) (dK un : Msg → ℕ → Q) (enc : List Q → Msg) (f : Fmt) (P : SlotProgramsModel.Prog) (D : Pads) (lb la : ℕ) (q : Lv) (p : LvC) (p0 : ℕ)
/-- the data of `top_format`: format f, program P, pads D, list L and anchors T of the statement x -/
noncomputable def built (dX : Msg → T3 Q) (L T : Msg → ℕ → Q × Q) (x : Msg) : TopA Q Msg Cell Msg :=
  let c0 := c.rd (f.gg + lb + f.X) fun w (i : Fin 3) => w i
  ⟨_, mkS c f P D lb, c.core f.X dK (soY (shO f) ((kl f).sys P)) (f.LN + 10) (lvM c un f q p) ([] : List (LvX Q Cell Msg)), dX,
    fun x => (soS (shO f) ((kl f).slot P.z12)).msort (f.sp - 4 - lb) lb la (L x) (T x) dK (c.src f.X) c0 (fun i => brev f.sp (D.lw i)) (fun i j => brev f.sp (D.lp i j)) (ktT f lb) (fun k => kpT f (lb + 4) (k + 4)) (k1L f + k2S f lb) (fun k => ktL f lb la k + k2S f lb) (kpT f (lb + 4)),
    fun x V => (soS (shO f) ((kl f).slot P.z12)).Srt V (f.sp - 4 - lb) lb la (L x) (T x),
    (soS (shO f) ((kl f).slot P.z12)).preS (c.src f.X) (f.sp - 4 - lb) lb la (T x) c0 (ktT f lb) (fun k => kpT f (lb + 4) (k + 4)) (k1L f + k2S f lb) (fun k => ktL f lb la k + k2S f lb) (kpT f (lb + 4)),
    x, enc, fix Q 32, (· < 1024), (fun a => 256 * bmT f ≤ a ∧ a < 256 * bmT f + 192), (fun a => 256 * bmT f + 192 ≤ a ∧ a < 256 * bmT f + 256),
    Ico (128 * (256 * bmT f + 192)) (128 * (256 * bmT f + 256)), p0⟩
end ReferenceVerifier
end TowerProofs
