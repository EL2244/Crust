import Vrf.Vole.AesHide.Statement.Cells
import Vrf.Vole.AesHide.Proof.Frame
/-! # The objects of the proof: tables, hidden cells, and the simulated world with all that it remembers -/
noncomputable section
namespace Vrf.Vole.Cipher
open Classical Common Nizk Gadget Shape Fintype Finset
open scoped ENNReal
variable (P : Params)

/-! ## Tables and cells -/
def μ [Fintype (Pt P)] : PMF (Ω P) := unif _
variable {P}
/-- A value of a hash, an entry of AES-128 or AES-256 (key, input, output), or the whole of AES-256 under one key. -/
inductive Cell (P : Params)
  | hash (z : Pt P) (v : z.Ans) | lo (k x y : Blk) | hi (k : Dg) (x y : Blk) | whole (k : Dg) (π : Equiv.Perm Blk)
def cell : (Σ z, V P z) → Cell P
  | ⟨.inl z, v⟩ => .hash z v
  | ⟨.inr (.inl (k, f, x)), y⟩ => if f then .lo k x y else .lo k y x
  | ⟨.inr (.inr (k, f, x)), y⟩ => if f then .hi k x y else .hi k y x
namespace Cell
def Holds (ω : Ω P) : Cell P → Prop
  | hash z v => ω.1 z = v | lo k x y => ω.2.1 k x = y | hi k x y => ω.2.2 k x = y | whole k π => ω.2.2 k = π
def size : Cell P → ℕ | hash z _ => Nat.card z.Ans | whole .. => Nat.card (Equiv.Perm Blk) | _ => Nat.card Blk
/-- Two cells that say nothing of each other but that a permutation takes each value once. -/
def Far : Cell P → Cell P → Prop
  | hash z _, hash z' _ => z ≠ z'
  | lo k x y, lo k' x' y' => k = k' → x ≠ x' ∧ y ≠ y'
  | hi k x y, hi k' x' y' => k = k' → x ≠ x' ∧ y ≠ y'
  | hi k .., whole k' _ => k ≠ k' | whole k _, hi k' .. => k ≠ k' | whole k _, whole k' _ => k ≠ k'
  | _, _ => True
end Cell
def Apart (D : Log (V P)) (l : List (Cell P)) : Prop := l.Pairwise Cell.Far ∧ ∀ a ∈ l, ∀ e ∈ D, a.Far (cell e)
/-- The inverse of the chance of the cells, on tables that hold them. -/
def weight (l : List (Cell P)) (ω : Ω P) : ℝ≥0∞ := ((l.map Cell.size).prod : ℕ) * ind (∀ a ∈ l, a.Holds ω)
/-- The digests that an entry names: as a key, inside a point, or as its value. -/
def names : (Σ z, V P z) → List Dg
  | ⟨.inl (.salt _), d⟩ => [d] | ⟨.inl (.first σ ..), d⟩ => [σ, d] | ⟨.inl (.second ..), d⟩ => [d]
  | ⟨.inl (.third h ..), d⟩ => [h, d] | ⟨.inl (.delta h _), _⟩ => [h] | ⟨.inr (.inr x), _⟩ => [x.1] | _ => []
def Seen (D : Log (V P)) (d : Dg) : Prop := ∃ e ∈ D, d ∈ names e
/-- The digest that a salt or a link of the chain returns. -/
def digest : (Σ z, V P z) → Option Dg
  | ⟨.inl (.salt _), d⟩ => some d | ⟨.inl (.first ..), d⟩ => some d | ⟨.inl (.second ..), d⟩ => some d
  | ⟨.inl (.third ..), d⟩ => some d | _ => none
/-- A new point returns a digest that was seen. -/
def Hit (e : Σ z, V P z) (D : Log (V P)) : Prop := (∀ e' ∈ D, e'.1 ≠ e.1) ∧ ∃ d ∈ digest e, Seen D d

/-! ## The hidden cells of one proof -/
namespace Made
variable (m : Made P)
def cells (k : Dg) (r : Rest P) : List (Cell P) := .hash (.coins m.σ m.δ) k :: .whole m.h m.plan.1 ::
  (univ.toList.map fun j => .hi k (num (caddr P j)) (m.coin r j)) ++ (univ.toList.map fun j => .lo (m.key j) (m.arg j) (m.ans r j)) ++
  univ.toList.map fun i => .hash (.delta m.h i) (m.plan.2 i)
def hidden : PMF (List (Cell P)) := (unif (Dg × Rest P)).map fun x => m.cells x.1 (fill m.unseen x.2)
/-- The chance that two blocks of the coins are equal. -/
def clash : ℝ≥0∞ := mean (unif (Rest P)) fun r => ind (¬ Function.Injective (m.coin (fill m.unseen r)))
/-- Two proofs whose hidden cells can meet only through the values that are still to be drawn. -/
def Beside (m' : Made P) : Prop := m.h ≠ m'.h ∧ m.σ ≠ m'.σ ∧ (∀ j j', m.key j = m'.key j' → m.arg j ≠ m'.arg j') ∧
  ∀ p p', m.key (.inl p) = m'.key (.inl p') → m.node p ≠ m'.node p'
end Made
def hiddenAll : List (Made P) → PMF (List (Cell P))
  | [] => .pure [] | m :: l => m.hidden.bind fun a => (hiddenAll l).map (a ++ ·)

/-! ## The two worlds as hosts on the system's oracles -/
variable {G : Type} {RG : G → Type} (E : Env G RG) (t : ℕ)
/-- What both worlds remember: the state of the other oracles, that of `wary`, and the requests that were served. -/
structure Both (P : Params) (σ : Type) where
  (e : σ) (salted proved : List P.St) (stale : Prop) (L : List (P.St × Bits P.S.Wit))
def Both.served {σ} (b : Both P σ) (s : P.St) (w : Bits P.S.Wit) (π : Option (Proof (ops P))) : Both P σ :=
  if π.isSome then { b with L := (s, w) :: b.L, proved := s :: b.proved, stale := b.stale ∨ s ∈ b.salted ∧ s ∉ b.proved }
  else { b with L := (s, w) :: b.L }
abbrev Call (P : Params) (G : Type) := Ask G (Z P) P.St (Bits P.S.Wit)
abbrev Reply (P : Params) (RG : G → Type) : Call P G → Type := Ask.Reply RG (V P) (Proof (ops P))
def realStep (g : (z : Z P) → V P z) : (c : Call P G) → Both P E.σ → PMF (Reply P RG c × Both P E.σ)
  | .other x, b => (E.answer x b.e).map fun r => (r.1, { b with e := r.2 })
  | .hash z, b => .pure (g z, { b with salted := salted z ++ b.salted })
  | .prove s w, b => .pure <| if (system P t).Admits b.L s w then
      let π := val g ((ops P).prove (say s) w); (π, b.served s w π) else (none, b)
structure State (P : Params) (σ : Type) where
  (b : Both P σ) (made : List (P.St × Option (Made P))) (asked : Log (V P))
namespace State
variable {σ : Type} (u : State P σ)
def sim : (system P t).σ := u.made.map fun y => (y.1, y.2.map Made.plain)
def ms : List (Made P) := u.made.filterMap (·.2)
def Guessed : Prop := ∃ x ∈ u.b.L, (x.1, P.S.cut x.2) ∈ u.asked.flatMap ((system P t).guess (u.sim t))
def Stuck : Prop := ∃ y ∈ u.made, y.2 = none
/-- The oracle with the plans written in. -/
def patched (z : Z P) : Prog (Z P) (V P) (V P z) := ((system P t).set (u.sim t) z).elim (call z) pure
/-- The verifier runs on the proof of s, if there is one. -/
def check (s : P.St) (w : Bits P.S.Wit) (π : Option (Proof (ops P))) : Prog (Z P) (V P) (Option (Proof (ops P)) × State P σ) :=
  match π with
  | none => pure (none, { u with b := u.b.served s w none })
  | some π => (fun r => (some π, { u with b := u.b.served s w (some π), asked := r.2 })) <$>
      (record ((ops P).verify s π) u.asked).via (u.patched t)
end State
def step : (c : Call P G) → State P E.σ → Prog (Z P) (V P) (Reply P RG c × State P E.σ)
  | .other x, u => (fun r => (r.1, { u with b := { u.b with e := r.2 } })) <$> sample (E.answer x u.b.e)
  | .hash z, u => (fun v => (v, { u with b := { u.b with salted := salted z ++ u.b.salted }, asked := ⟨z, v⟩ :: u.asked })) <$>
      u.patched t z
  | .prove s w, u => if (system P t).Admits u.b.L s w then
      match u.made.find? fun y => decide (y.1 = s) with
      | some y => u.check t s w (y.2.map Made.π)
      | none => do let m ← fake s w; ({ u with made := (s, m) :: u.made } : State P E.σ).check t s w (m.map Made.π)
    else pure (none, u)
def start {σ : Type} (e : σ) : State P σ := ⟨⟨e, [], [], False, []⟩, [], []⟩
end Vrf.Vole.Cipher
