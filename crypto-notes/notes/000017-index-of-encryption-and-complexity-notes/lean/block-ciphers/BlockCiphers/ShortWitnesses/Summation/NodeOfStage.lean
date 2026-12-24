import Mathlib
import BlockCiphers.ShortWitnesses.Summation.CiphertextsSharesAndSummation
import Foundations.Prob.Predict

/-! A node of a stage has one coordinate for a sum and one for each bit of a word; its cells, shares and sealed
entries are defined here. `Block.Lift` specifies a lock for the term of the cell selected at a hidden position,
built from locks for the labels of the shares. -/

open scoped Classical

noncomputable section

namespace Pke.Kdm

open Finset

noncomputable instance (A : Str) : Fintype (F2 × A) := Fintype.ofFinite _

namespace Deal

variable {lam s : ℕ} {δ₀ δ₁ : ℝ} {D : Type} [Fintype D] (B : Deal lam D s δ₀ δ₁)

/-- A node has one coordinate for the sum and one for each bit of the word. -/
abbrev Wd : Type := Option B.Lt
/-- A pair of a guess and a restriction; together with a position it forms a cell. -/
abbrev Cell : Type := F2 × B.Fs
/-- For each guess, the shares of all cells together with the public string. -/
abbrev Shares : Type := F2 → (B.Θ × B.Fs → B.Sh) × B.Pb
/-- The entries of the sum and of the word, sealed with the keys of the literals. -/
abbrev Sealed : Type := F2 × B.Lt × F2 → Key lam × Key lam

/-- The word contained in an assignment. -/
def word (x : B.Wd → F2) : B.Lt → F2 := fun l => x (some l)
/-- The cell that the assignment x selects at the position θ. -/
def cell (x : B.Wd → F2) (θ : B.Θ) : B.Cell := (1 + x none, B.restr (B.word x) θ)
/-- The share belonging to the cell c at the position θ. -/
def Shares.at {B : Deal lam D s δ₀ δ₁} (n : B.Shares) (θ : B.Θ) (c : B.Cell) : B.Sh := (n c.1).1 (θ, c.2)
/-- The shares dealt for the bits β. -/
def shares (β : D → F2) (ω : F2 → B.Ω) : B.Shares :=
  fun d => (fun c => B.N (ω d) d c (β (B.pt (ω d) c)), B.pub (ω d) d)
/-- The entries after sealing. -/
def sealEntries (ω : F2 → B.Ω) (Y : B.Wd → F2 → Key lam) : B.Sealed :=
  fun p => (Y none (1 + p.1), Y (some p.2.1) p.2.2) + B.V (ω p.1) p.2
/-- The entries opened by the keys belonging to the literals of the word. -/
noncomputable def unsealEntries (p : B.Sealed × (B.Wd → F2) × (B.Lt → Key lam × Key lam)) : B.Wd → Key lam :=
  let v (l : B.Lt) := p.1 (1 + p.2.1 none, l, p.2.1 (some l)) + p.2.2 l
  fun o => o.elim (v (Classical.arbitrary _)).1 fun l => (v l).2

end Deal

namespace Block

variable {lam s : ℕ} {ε δ : ℝ} {D : Type} [Fintype D] (B : Block lam D s ε)

/-- A single share. -/
abbrev Share : Type := (B.Lt × F2) × B.En → B.U → F2

/-- The shares with their inner structure forgotten, and an empty public string. -/
@[reducible] noncomputable def deal : Deal lam D s (3 * ε) ε where
  Θ := B.Θ
  Lt := B.Lt
  Ω := B.Ω
  Fs := B.Fs
  Sh := .of B.Share
  Pb := .of (Empty → F2)
  restr := B.restr
  dec p l := B.dec (l, p.1 l) fun e => ∑ θ, ∑ u, B.basic p.1 u * p.2.1 θ ((l, p.1 l), e) u
  pt := B.pt
  N := B.N
  pub _ _ := 0
  V := B.V
  restr_affine := B.restr_affine
  right β :=
    let ⟨Ξ, _, _, n, h⟩ := B.right β
    ⟨Ξ, ‹_›, ‹_›, fun ξ => (n ξ, 0), h.map_proj (f := fun p => ((p.1, (0 : Empty → F2)), p.2)) (by fun_prop)⟩
  wrong β := by
    obtain ⟨Ξ, _, _, z, n, h⟩ := B.wrong β
    refine ⟨Ξ, ‹_›, ‹_›, z, fun ξ => (n ξ, 0), ?_⟩
    have := h.map_proj (f := fun p => ((p.1, (0 : Empty → F2)), p.2)) (by fun_prop)
    rw [law_map, law_map] at this
    convert this using 4 with p
    exact funext fun ⟨l, b⟩ => ite_congr rfl (fun hb : b = z p.1 l => hb ▸ rfl) fun _ => rfl

/-- The set of coordinates of a node. -/
abbrev Wd : Type := B.deal.Wd
/-- The set of cells at a position. -/
abbrev Cell : Type := B.deal.Cell
/-- The term that a share contributes to a bit of an encoding. -/
noncomputable def term (x : B.Wd → F2) (n : B.Share) (j : B.Lt × B.En) : F2 :=
  ∑ u, B.basic (B.deal.word x) u * n ((j.1, x (some j.1)), j.2) u
/-- The entries opened by the bits of the encodings. -/
noncomputable def unsealEntries (p : B.deal.Sealed × (B.Wd → F2) × (B.Lt × B.En → F2)) : B.Wd → Key lam :=
  B.deal.unsealEntries (p.1, p.2.1, fun l => B.dec (l, p.2.1 (some l)) fun e => p.2.2 (l, e))

/-- Labels for those bits of a share that make up the part belonging to a single bit of an encoding. -/
abbrev Labels : Str := .of (F2 × B.U → F2 × Key lam)

/-- The part of a share that belongs to the entry j.2 and the two literals at j.1. -/
def part (n : B.Share) (j : B.Lt × B.En) : F2 × B.U → F2 := fun p => n ((j.1, p.1), j.2) p.2

/-- A lock for the term of the cell selected at a hidden position, built from locks for the labels of the
shares. The calls are placed at the cells shifted by perm. -/
structure Lift {Pt K : Str} (σ : LockSig lam Pt K B.Labels) (A : Str) (δ : ℝ) : Type 1 where
  (T Pd : Str) (Ω : Type)
  [finite : Finite Ω] [nonempty : Nonempty Ω]
  op : ((B.Cell → σ.Env) × (B.Wd → F2) × (B.Wd → Pd)) × T × (σ.X.X → F2) × (σ.Q.Q → K) → A × (σ.X.X → Key lam)
  perm : Ω → B.Cell → B.Cell
  lab : Ω → (F2 × B.U → F2) → B.Labels
  make : Ω → B.Lt → B.Θ → (F2 → A) → (B.Wd → F2 → Pd) → (B.Cell → σ.T) → T
  lab_shift : ∀ ω, IsShift (lab ω)
  shift : ∀ ω l θ a Tb, IsShift (make ω l θ a Tb)
  shift_pad : ∀ ω l θ a R, EntryShift fun Tb => make ω l θ a Tb R
  sim : ∀ (P : Pt → K) (env : B.Cell → σ.Env) (x : B.Wd → F2) (act : B.Wd → Pd) (I : ∀ h, σ.Ideal P (env h)),
    ∃ I' : LockSig.Ideal ⟨T, .of ((B.Cell → σ.Env) × (B.Wd → F2) × (B.Wd → Pd)), σ.X, σ.Q, op⟩ P (env, x, act),
      ∀ (j : B.Lt × B.En) θ (n : B.Cell → B.Share) a Y,
        (law fun p : Ω × (B.Wd → F2 → Pd) × ∀ h, (I h).Ω => make p.1 j.1 θ a (plant₂ act x p.2.1) fun h =>
          (I h).run (lab p.1 (B.part (n (perm p.1 h)) j)) Y (p.2.2 h)) ≈[s, δ]
        law (I'.run (a (B.term x (n (B.deal.cell x θ)) j)) Y)

attribute [instance] Lift.finite Lift.nonempty

/-- The signature of the resulting lock. -/
abbrev Lift.sig {B : Block lam D s ε} {Pt K : Str} {σ : LockSig lam Pt K B.Labels} {A : Str} (L : B.Lift σ A δ) :
    LockSig lam Pt K A := ⟨L.T, .of ((B.Cell → σ.Env) × (B.Wd → F2) × (B.Wd → L.Pd)), σ.X, σ.Q, L.op⟩

end Block

end Pke.Kdm
