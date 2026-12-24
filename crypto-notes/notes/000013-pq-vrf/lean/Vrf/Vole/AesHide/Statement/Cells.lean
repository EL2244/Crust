import Vrf.Vole.Statement.CipherHide
import Vrf.Vole.Statement.Explain
/-! # The hidden entries of a simulated proof: keys, arguments and answers -/
noncomputable section
namespace Vrf.Vole.Cipher
open Classical Common Nizk Gadget Shape Fintype Finset
variable (P : Params)

abbrev Block := Σ i, Fin (blocks P i + 1)
/-- The AES-128 keys of a proof, and the blocks of its coins. -/
abbrev Slot := P.G.Inner ⊕ Block P ⊕ P.G.E × Fin 2
def addr : Slot P → ℕ
  | .inl p => nodeAt p.1 (p.2 + 1) | .inr (.inl p) => leafAt p.1 p.2 | .inr (.inr e) => labelAt (P.eno e.1) e.2
abbrev Coin := Fin P.G.τ ⊕ P.S.Mask
def caddr : Coin P → ℕ | .inl i => i | .inr m => 20 + mno P m
abbrev Plan := Equiv.Perm Blk × (Fin (2 ^ 32) → P.G.Chal)
abbrev Open := P.G.Pos → Blk
instance : Fintype (Plan P) := instFintypeProd _ _
instance : Fintype (Open P) := Pi.instFintype
instance : Fintype P.S.Draws := (fun S : Shape => (inferInstance : Fintype S.Draws)) P.S
instance : Fintype P.S.Unseen := (fun S : Shape => (inferInstance : Fintype S.Unseen)) P.S
/-- The simulator's draws. -/
abbrev Drawn := Plan P × Open P × P.S.Draws
instance : Fintype (Drawn P) := @instFintypeProd _ _ _ (instFintypeProd _ _)
/-- Blocks for the masks, the hidden leaves and the hidden labels. -/
abbrev Rest := (P.S.Mask → Blk) × (Block P → Blk) × (P.G.E × Fin 2 → Blk)
def tape (i : Fin P.G.τ) (z : Fin (blocks P i + 1) → Blk) : P.S.Tape i :=
  let bit (k : ℕ) : F2 :=
    if h : k / 128 < blocks P i then (z (Fin.succ ⟨_, h⟩) + z 0) ⟨k % 128, Nat.mod_lt _ (by omega)⟩ else 0
  (fun k => bit k, fun k => bit (P.c + k), fun m t => bit (P.c + P.tl + mno P m * (P.G.n i + 1) + t))
/-- What the prover reads from these blocks. -/
def squeeze (r : Rest P) : P.S.Unseen :=
  (fun i => tape P i fun n => r.2.1 ⟨i, n⟩, fun m x => r.1 m (P.sno x),
    fun e m => if h : mno P m < 128 then (r.2.2 (e, 0) + r.2.2 (e, 1)) ⟨_, h⟩ else 0)
/-- The values of all hashes and both ciphers. -/
abbrev Ω := ((z : Pt P) → z.Ans) × (Blk → Equiv.Perm Blk) × (Dg → Equiv.Perm Blk)
variable {P}
def tab (ω : Ω P) : (z : Z P) → V P z
  | .inl z => ω.1 z | .inr (.inl x) => Core.both (ω.2.1 x.1) x.2 | .inr (.inr x) => Core.both (ω.2.2 x.1) x.2
/-- Blocks that give X, uniform among those if r is uniform. -/
def fill (X : P.S.Unseen) (r : Rest P) : Rest P := r + Function.invFun (squeeze P) (X + squeeze P r)
abbrev say (s : P.St) : P.R.St × P.R.Say := (s, (), fun _ _ => ())
/-- A simulated proof with its request and all that the simulator drew and saw. -/
structure Made (P : Params) where
  (s : P.St) (w : Bits P.S.Wit) (σ : Dg) (i : Fin (2 ^ 32)) (c : P.G.Chal) (plan : Plan P) (o : Open P) (d : P.S.Draws)
  (v : (ops P).Seen) (note : (faker P).Note)
namespace Made
variable (m : Made P)
def δ : Blk := m.w ∘ .inl
def h : Dg := m.v.h
def π : Proof (ops P) := (ops P).shown m.d m.v () m.i m.o
def plain : (ops P).Made (faker P) := ⟨m.σ, m.π, m.note, m.v.h, m.plan⟩
def key : Slot P → Blk
  | .inl p => m.note.2.1 p.1 p.2 | .inr (.inl p) => m.note.2.2.1 p.1 p.2 | .inr (.inr e) => m.note.2.2.2 e
def seed (i : Fin P.G.τ) (k : ℕ) : Blk := m.δ + above P.G m.o i k
def arg : Slot P → Blk
  | .inl p => m.seed p.1 (p.2 + 1) + idx (P.G.path m.c p)
  | .inr (.inl p) => m.seed p.1 (P.G.n p.1 + 1) + idx (part m.c p.1)
  | .inr (.inr e) => m.v.lab e.1 + m.δ
def node (p : P.G.Inner) : Blk := (leanHidden P.G m.δ m.c m.o).2 p + orth (m.seed p.1 (p.2 + 1))
def ans (r : Rest P) : Slot P → Blk | .inl p => m.node p | .inr (.inl p) => r.2.1 p | .inr (.inr e) => r.2.2 e
def coin (r : Rest P) : Coin P → Blk | .inl i => (leanHidden P.G m.δ m.c m.o).1 i | .inr k => r.1 k
def unseen : P.S.Unseen := Ops.explain (say m.s) m.w m.c m.d (fun _ => 0) m.v
end Made
/-- The simulator after its draws. -/
def rest (s : P.St) (w : Bits P.S.Wit) (x : Drawn P) (i : Fin (2 ^ 32)) (c : P.G.Chal) :
    Prog (Z P) (V P) (Made P) := do
  let σ ← hash (.salt s)
  let seeds ← allD fun i => regrowTree (node P σ i) (P.G.n i) (part c i) fun t => x.2.1 ⟨i, t⟩
  let v ← (ops P).look (say s) σ c seeds x.2.2
  pure ⟨s, w, σ, i, c, x.1, x.2.1, x.2.2, v, ← (faker P).note σ ((ops P).shown x.2.2 v () i x.2.1)⟩
def fake (s : P.St) (w : Bits P.S.Wit) : Prog (Z P) (V P) (Option (Made P)) := do
  let x ← sample (unif (Drawn P))
  match (faker P).found x.1 with | none => pure none | some y => some <$> rest s w x y.1 y.2

end Vrf.Vole.Cipher
