import Mathlib.Data.Fintype.Card
import Mathlib.Basic.Real.Basic
import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic.Choose
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Order.Lattice.Nat
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Data.Fintype.Basic
/-! The compiler of Sections E and F: the deterministic core of local soundness, extraction and completeness.
README.md matches the names to the page. -/
set_option linter.deprecated false
section
open Classical
namespace RankedRecords.RankedCompiler

structure Ty where
  (Y W Td Sk Pos A E Cell Root Path Dg DPath Pi Ch : Type)

/-- plain cell (a; rho, pa, d') -/
structure Plain (τ : Ty) where
  a : τ.A
  rho : τ.Root × ℕ
  pa : τ.Path
  d : τ.Cell
structure Nu (τ : Ty) where
  g : τ.Pos
  e : τ.E
  pe : τ.DPath
  c : Fin 4 → τ.Cell
  pa : Fin 4 → τ.Path
structure Key (τ : Ty) where
  td : τ.Td
  S : ℕ → τ.Sk
/-- U0 = (be, y', h', dg) -/
structure Hd (τ : Ty) where
  be : Bool
  y : τ.Y
  h : ℕ → τ.Root
  dg : τ.Dg
/-- (ty, nu, w0); ty = R iff isR -/
structure Aux (τ : Ty) where
  isR : Bool
  nu : Nu τ
  w0 : τ.W

structure Sys (τ : Ty) where
  L : ℕ
  Base : τ.Y → τ.W → Prop
  Mrg : τ.Y → (τ.Ch → τ.Y) → τ.W → Prop
  Bad : τ.Td → τ.Y → Prop
  J : τ.Td → τ.Y → (τ.Ch → τ.Y) → τ.W → τ.Ch
  le : τ.Td → τ.Y → τ.Y → Prop
  P : τ.Td → τ.Y → Set ℕ
  c1 : τ.Ch
  sk0 : τ.Sk
  /-- total decryption at rank i -/
  Dec : ℕ → τ.Sk → τ.Cell → Plain τ
  /-- Enc i f c: c = Ev_i(g;rho) for some coins and a circuit g that agrees with f at the true k_i and link keys -/
  Enc : ℕ → (Key τ → Plain τ) → τ.Cell → Prop
  /-- fits r d: the zero-padded string d is zero beyond |CT_r| -/
  fits : ℕ → τ.Cell → Prop
  cut : ℕ → τ.Cell → τ.Cell
  opens : τ.Root → τ.Pos → τ.Cell → τ.Path → Prop
  opensD : τ.Dg → τ.Pos → τ.E → τ.DPath → Prop
  zc : τ.Cell
  zroot : τ.Root
  zpa : τ.Pos → τ.Path
  zero : Plain τ
  V : τ.Dg → τ.Y → (ℕ → τ.Root) → τ.Pi → Prop
  pu : τ.E → τ.Pos
  pv : τ.E → τ.Pos
  z : τ.Pos
  /-- "a_g obeys e" given (k, dg, outer y, rho_0) and the bits a_g, a_u, a_v -/
  obeys : Key τ → τ.Dg → τ.Y → τ.Root × ℕ → τ.E → τ.A → τ.A → τ.A → Prop
  Wir : τ.Pos → τ.E
  Wpa : τ.Pos → τ.DPath
  dg : τ.Dg
  U0 : List τ.Pos
  /-- U1 is the complement of U2 -/
  U2 : List τ.Pos
  hd : (τ.Pos → τ.A) → Hd τ
  pi : (τ.Pos → τ.A) → τ.Pi
  aux : (τ.Pos → τ.A) → Aux τ
  /-- wire u of ClBad on k, y, the U0 bits of a, (ty,nu,w0), rho -/
  wire2 : Key τ → τ.Y → (τ.Pos → τ.A) → Aux τ → τ.Root × ℕ → τ.Pos → τ.A
  aux0 : Aux τ

abbrev Arr (τ : Ty) := τ.Pos → Plain τ
def bits {τ : Ty} (X : Arr τ) : τ.Pos → τ.A := fun u => (X u).a

/-- inner node of N_m and the fold from a leaf through arbitrary siblings (true = sibling on the left) -/
noncomputable def node {α : Type} (Vi : α → Prop) (l r : α) : α := if Vi l then l else r
noncomputable def fold {α : Type} (Vi : α → Prop) : List (Bool × α) → α → α
  | [], x => x
  | (b, s) :: t, x => fold Vi t (if b then node Vi s x else node Vi x s)

inductive Case (τ : Ty)
  | nest (src : Arr τ)
  | record (src : Arr τ) (nu : Nu τ)
  | carry (src : Arr τ)
  | none

namespace Sys
variable {τ : Ty} (s : Sys τ)

noncomputable def rk (td : τ.Td) (y : τ.Y) : ℕ := sInf (s.P td y)
/-- k_i = (td, S_1..S_{i-1}), zero from rank i on -/
def trunc (i : ℕ) (k : Key τ) : Key τ := ⟨k.td, fun j => if j < i then k.S j else s.sk0⟩
def pp (g : τ.Pos) (e : τ.E) : Fin 4 → τ.Pos := ![g, s.pu e, s.pv e, s.z]
def G (g : τ.Pos) : List τ.Pos := g :: (s.U0 ++ s.U2)
def Q (g : τ.Pos) (e : τ.E) (u : τ.Pos) : Prop := (∃ j, u = s.pp g e j) ∨ u ∈ s.U0 ∨ u ∈ s.U2
def zrho : τ.Root × ℕ := (s.zroot, s.L + 1)

def CellOK (rho : τ.Root × ℕ) (p : τ.Pos) (x : Plain τ) : Prop :=
  x.rho = rho ∧ s.fits rho.2 x.d ∧ s.opens rho.1 p x.d x.pa
def Con (k : Key τ) (dg : τ.Dg) (y : τ.Y) (g : τ.Pos) (e : τ.E) (c : Fin 4 → Plain τ) : Prop :=
  s.obeys k dg y (c 3).rho e (c 0).a (c 1).a (c 2).a ∧ ∀ j, s.CellOK (c 3).rho (s.pp g e j) (c j)
def Viol (k : Key τ) (dg : τ.Dg) (y : τ.Y) (h : ℕ → τ.Root) (nu : Nu τ) : Prop :=
  s.opensD dg nu.g nu.e nu.pe ∧
  (∀ j, s.fits (s.rk k.td y) (nu.c j) ∧
    s.opens (h (s.rk k.td y)) (s.pp nu.g nu.e j) (nu.c j) (nu.pa j)) ∧
  ¬ s.Con (s.trunc (s.rk k.td y) k) dg y nu.g nu.e
      (fun j => s.Dec (s.rk k.td y) (k.S (s.rk k.td y)) (nu.c j))
def ClBad (k : Key τ) (y : τ.Y) (H : Hd τ) (x : Aux τ) (rho : τ.Root × ℕ) : Prop :=
  s.Bad k.td H.y ∧
  ((H.be = true ∧ s.Base H.y x.w0 ∧ s.le k.td H.y y) ∨
   (H.be = false ∧ x.isR = true ∧ s.rk k.td H.y < s.rk k.td y ∧ s.Viol k H.dg H.y H.h x.nu) ∨
   (H.be = false ∧ x.isR = false ∧ s.le k.td H.y y ∧ s.P k.td H.y ⊆ s.P k.td y \ {s.rk k.td y} ∧
      rho = (H.h (s.rk k.td H.y), s.rk k.td H.y)))
def Break (k : Key τ) (y : τ.Y) (h : ℕ → τ.Root) (pi : τ.Pi) (nu : Nu τ) : Prop :=
  s.V s.dg y h pi ∧ s.Bad k.td y ∧ s.Viol k s.dg y h nu
def Rule (k : Key τ) (y : τ.Y) (rho : τ.Root × ℕ) (a : τ.Pos → τ.A) (g : τ.Pos) : Prop :=
  s.obeys k s.dg y rho (s.Wir g) (a g) (a (s.pu (s.Wir g))) (a (s.pv (s.Wir g)))

/-- Well-formedness at the true secrets k: descent system, lengths, trees, and what the table computes. -/
structure WF (k : Key τ) : Prop where
  P_ne : ∀ y, (s.P k.td y).Nonempty
  P_rng : ∀ y, ∀ n ∈ s.P k.td y, 1 ≤ n ∧ n ≤ s.L
  le_refl : ∀ y, s.le k.td y y
  le_trans : ∀ a b c, s.le k.td a b → s.le k.td b c → s.le k.td a c
  fits_mono : ∀ r r' d, 1 ≤ r → r ≤ r' → r' ≤ s.L + 1 → s.fits r' d → s.fits r d
  cut_id : ∀ r d, s.fits r d → s.cut r d = d
  zc_fits : s.fits (s.L + 1) s.zc
  zero_d : s.zero.d = s.zc
  z_opens : ∀ u, s.opens s.zroot u s.zc (s.zpa u)
  dg_opens : ∀ g, s.opensD s.dg g (s.Wir g) (s.Wpa g)
  z_mem : s.z ∈ s.U2
  U0_U1 : ∀ u ∈ s.U0, u ∉ s.U2
  reads1 : ∀ g, g ∉ s.U2 → s.pu (s.Wir g) ∉ s.U2 ∧ s.pv (s.Wir g) ∉ s.U2
  reads2 : ∀ g ∈ s.U0 ++ s.U2, s.pu (s.Wir g) ∈ s.U0 ++ s.U2 ∧ s.pv (s.Wir g) ∈ s.U0 ++ s.U2
  /-- U1 entries are free, constant, NAND, out or dg bits: they ignore k, y, rho -/
  rule1 : ∀ g, g ∉ s.U2 → ∀ k1 k2 y1 y2 r1 r2 a, s.Rule k1 y1 r1 a g → s.Rule k2 y2 r2 a g
  sound0 : ∀ k1 y rho a, (∀ g ∈ s.U0, s.Rule k1 y rho a g) → (s.hd a).dg = s.dg
  sound1 : ∀ k1 y rho a, (∀ g, g ∉ s.U2 → s.Rule k1 y rho a g) →
    (s.hd a).be = true ∨ s.V (s.hd a).dg (s.hd a).y (s.hd a).h (s.pi a)
  sound2 : ∀ i ≤ s.L, ∀ y rho a, (∀ g ∈ s.U2, s.Rule (s.trunc i k) y rho a g) →
    s.ClBad (s.trunc i k) y (s.hd a) (s.aux a) rho
  complWire : ∀ i ≤ s.L, ∀ y rho a x b, rho.2 ≤ s.L + 1 → (∀ u ∈ s.U0, b u = a u) →
    (∀ u ∈ s.U2, b u = s.wire2 (s.trunc i k) y a x rho u) →
    s.ClBad (s.trunc i k) y (s.hd a) x rho → ∀ g ∈ s.U2, s.Rule (s.trunc i k) y rho b g

/-- DecCorrect at the true secrets: only for circuits whose value is a plain cell of rank i (d' fits CT_{i+1}) -/
def DecCorrect (k : Key τ) : Prop := ∀ i f c, 1 ≤ i → i ≤ s.L → s.Enc i f c →
  s.fits (i + 1) (f (s.trunc i k)).d → s.Dec i (k.S i) c = f (s.trunc i k)

/-- The three descent conditions for parent y and child yJ: the child is Bad and below the parent, the parent's least rank is not a child rank, and every child rank above it is a parent rank -/
def DescentConds (td : τ.Td) (y yJ : τ.Y) : Prop :=
  (s.Bad td yJ ∧ s.le td yJ y) ∧ s.rk td y ∉ s.P td yJ ∧
  ∀ n ∈ s.P td yJ, s.rk td y < n → n ∈ s.P td y

def decA (k : Key τ) (r : ℕ) (X : Arr τ) : Arr τ := fun u => s.Dec r (k.S r) (s.cut r (X u).d)
def mkNu (tb : τ.Pos → τ.E) (tp : τ.Pos → τ.DPath) (X : Arr τ) (r : ℕ) (g : τ.Pos) : Nu τ :=
  ⟨g, tb g, tp g, fun j => s.cut r (X (s.pp g (tb g) j)).d, fun j => (X (s.pp g (tb g) j)).pa⟩
/-- Con at g on the decryption of X -/
def ConAt (k : Key τ) (tb : τ.Pos → τ.E) (X : Arr τ) (y : τ.Y) (g : τ.Pos) : Prop :=
  s.Con (s.trunc (s.rk k.td y) k) s.dg y g (tb g)
    (fun j => s.decA k (s.rk k.td y) X (s.pp g (tb g) j))
noncomputable def leaf (k : Key τ) (tb : τ.Pos → τ.E) (tp : τ.Pos → τ.DPath) (g : τ.Pos)
    (X : Arr τ) (y : τ.Y) : Nu τ :=
  match (s.G g).find? (fun g' => decide (¬ s.ConAt k tb X y g')) with
  | some g' => s.mkNu tb tp X (s.rk k.td y) g'
  | none => s.aux0.nu

/-- Unrolling for slot i; N m X y h = decryption of N_m[root]; arguments: stages left, stage m, X^{m-1}, y^m, h^m -/
noncomputable def unroll (k : Key τ) (i : ℕ) (N : ℕ → Arr τ → τ.Y → (ℕ → τ.Root) → Nu τ) :
    ℕ → ℕ → Arr τ → τ.Y → (ℕ → τ.Root) → Case τ
  | 0, _, _, _, _ => .none
  | f + 1, m, X, y, h =>
    if i ≤ s.rk k.td y then .nest X
    else if s.Viol k s.dg y h (N m X y h) then .record X (N m X y h)
    else if (s.hd (bits (s.decA k (s.rk k.td y) X))).be = true ∨
        (s.aux (bits (s.decA k (s.rk k.td y) X))).isR = true then .carry (s.decA k (s.rk k.td y) X)
    else unroll k i N f (m + 1) (s.decA k (s.rk k.td y) X)
      (s.hd (bits (s.decA k (s.rk k.td y) X))).y (s.hd (bits (s.decA k (s.rk k.td y) X))).h

noncomputable def bit (k : Key τ) (y : τ.Y) (a : τ.Pos → τ.A) (x : Aux τ) (rho : τ.Root × ℕ)
    (u : τ.Pos) : τ.A := if u ∈ s.U2 then s.wire2 k y a x rho u else a u
noncomputable def flat (k : Key τ) (y : τ.Y) (a : τ.Pos → τ.A) (x : Aux τ) : Arr τ :=
  fun u => ⟨s.bit k y a x s.zrho u, s.zrho, s.zpa u, s.zc⟩
noncomputable def outOf (k : Key τ) (i : ℕ) (y : τ.Y) : Case τ → Arr τ
  | .nest X => fun u => if s.fits (i + 1) (X u).d then
      ⟨s.bit k y (bits X) ⟨false, s.aux0.nu, s.aux0.w0⟩ (X s.z).rho u, (X u).rho, (X u).pa, (X u).d⟩
      else s.zero
  | .record X nu => s.flat k y (bits X) ⟨true, nu, s.aux0.w0⟩
  | .carry X => s.flat k y (bits X) (s.aux (bits X))
  | .none => fun _ => s.zero
end Sys

/-- witness of one instance; arrays are total, values off Q(g) are junk;
sib i m = decryptions (under the link keys of ek_i) of the siblings, arbitrary -/
structure Wit (τ : Ty) where
  b : Bool
  w : τ.W
  ys : τ.Ch → τ.Y
  hs : τ.Ch → ℕ → τ.Root
  tb : τ.Pos → τ.E
  tp : τ.Pos → τ.DPath
  Wj : τ.Ch → τ.Pos → τ.A
  D : τ.Ch → ℕ → τ.Pos → τ.Cell
  Dp : τ.Ch → ℕ → τ.Pos → τ.Path
  sib : ℕ → ℕ → List (Bool × Nu τ)
  oc : ℕ → τ.Pos → τ.Cell
  op : ℕ → τ.Pos → τ.Path

namespace Sys
variable {τ : Ty} (s : Sys τ)
/-- X^{-1} -/
noncomputable def clear (td : τ.Td) (t : Wit τ) (j : τ.Ch) : Arr τ := fun u =>
  ⟨t.Wj j u, (t.hs j (s.rk td (t.ys j)), s.rk td (t.ys j)), t.Dp j (s.rk td (t.ys j)) u,
    t.D j (s.rk td (t.ys j)) u⟩
noncomputable def rootN (k : Key τ) (t : Wit τ) (g : τ.Pos) (i : ℕ) :
    ℕ → Arr τ → τ.Y → (ℕ → τ.Root) → Nu τ :=
  fun m X y h => fold (s.Viol k s.dg y h) (t.sib i m) (s.leaf k t.tb t.tp g X y)
/-- out^i as a function of the key it is evaluated on -/
noncomputable def out (y : τ.Y) (g : τ.Pos) (t : Wit τ) (i : ℕ) (k : Key τ) : Arr τ :=
  if t.b = true then s.flat k y (t.Wj s.c1) ⟨false, s.aux0.nu, t.w⟩
  else s.outOf k i y (s.unroll k i (s.rootN k t g i) i 0 (s.clear k.td t (s.J k.td y t.ys t.w))
    (t.ys (s.J k.td y t.ys t.w)) (t.hs (s.J k.td y t.ys t.w)))
/-- C[dg,y,h](g;wit) -/
structure C (y : τ.Y) (h : ℕ → τ.Root) (g : τ.Pos) (t : Wit τ) : Prop where
  base : t.b = true → s.Base y t.w ∧ t.ys s.c1 = y
  mrg : t.b = false → s.Mrg y t.ys t.w
  ent : ∀ g' ∈ s.G g, s.opensD s.dg g' (t.tb g') (t.tp g')
  cells : t.b = false → ∀ j r u, 1 ≤ r → r ≤ s.L → s.Q g (t.tb g) u →
    s.fits r (t.D j r u) ∧ s.opens (t.hs j r) u (t.D j r u) (t.Dp j r u)
  b0 : ∀ j, s.hd (t.Wj j) = ⟨t.b, t.ys j, t.hs j, s.dg⟩
  b1 : g ∉ s.U2 → ∀ j, ∃ k1 y1 r1, s.obeys k1 s.dg y1 r1 (t.tb g) (t.Wj j g)
    (t.Wj j (s.pu (t.tb g))) (t.Wj j (s.pv (t.tb g)))
  c : ∀ i j, 1 ≤ i → i ≤ s.L →
    s.opens (h i) (s.pp g (t.tb g) j) (t.oc i (s.pp g (t.tb g) j)) (t.op i (s.pp g (t.tb g) j)) ∧
    s.Enc i (fun k => s.out y g t i k (s.pp g (t.tb g) j)) (t.oc i (s.pp g (t.tb g) j))

/-- the situation of extraction: an accepted bad tau with T opened cells of slot r(y) (held in X) -/
structure Held (k : Key τ) (y : τ.Y) (h : ℕ → τ.Root) (pi : τ.Pi) (X : Arr τ) : Prop where
  acc : s.V s.dg y h pi
  bad : s.Bad k.td y
  cells : ∀ u, s.fits (s.rk k.td y) (X u).d ∧ s.opens (h (s.rk k.td y)) u (X u).d (X u).pa
end Sys
inductive Res (τ : Ty)
  | base (y : τ.Y) (w : τ.W)
  | brk (y : τ.Y) (h : ℕ → τ.Root) (pi : τ.Pi) (nu : Nu τ)
  | fail
namespace Sys
variable {τ : Ty} (s : Sys τ)
/-- the extractor; the first argument counts decryption rounds -/
noncomputable def ext (k : Key τ) : ℕ → τ.Y → (ℕ → τ.Root) → τ.Pi → Arr τ → Res τ
  | 0, _, _, _, _ => .fail
  | f + 1, y, h, pi, X =>
    if hg : ∃ g, ¬ s.ConAt k s.Wir X y g then
      .brk y h pi (s.mkNu s.Wir s.Wpa X (s.rk k.td y) hg.choose)
    else if (s.hd (bits (s.decA k (s.rk k.td y) X))).be = true then
      .base (s.hd (bits (s.decA k (s.rk k.td y) X))).y (s.aux (bits (s.decA k (s.rk k.td y) X))).w0
    else if (s.aux (bits (s.decA k (s.rk k.td y) X))).isR = true then
      .brk (s.hd (bits (s.decA k (s.rk k.td y) X))).y (s.hd (bits (s.decA k (s.rk k.td y) X))).h
        (s.pi (bits (s.decA k (s.rk k.td y) X))) (s.aux (bits (s.decA k (s.rk k.td y) X))).nu
    else ext k f (s.hd (bits (s.decA k (s.rk k.td y) X))).y (s.hd (bits (s.decA k (s.rk k.td y) X))).h
        (s.pi (bits (s.decA k (s.rk k.td y) X))) (s.decA k (s.rk k.td y) X)
def ResOK (k : Key τ) (y : τ.Y) : Res τ → Prop
  | .base y0 w0 => s.Base y0 w0 ∧ s.Bad k.td y0 ∧ s.le k.td y0 y
  | .brk y' h' pi' nu => s.Break k y' h' pi' nu
  | .fail => False
end Sys

/-! ## Proofs: the deterministic core of local soundness, and extraction -/
theorem fold_keeps {α : Type} (Vi : α → Prop) (l : List (Bool × α)) (x : α) (hx : Vi x) :
    Vi (fold Vi l x) := by
  induction l generalizing x with
  | nil => exact hx
  | cons p t ih =>
    obtain ⟨b, sb⟩ := p
    apply ih
    cases b <;> simp only [node] <;> by_cases h : Vi sb <;> simp [h, hx]

namespace Sys
variable {τ : Ty} {s : Sys τ} {k : Key τ}

@[simp] theorem trunc_td (i : ℕ) : (s.trunc i k).td = k.td := rfl
theorem trunc_S {i r : ℕ} (h : r < i) : (s.trunc i k).S r = k.S r := by simp [trunc, h]
theorem trunc_trunc {i r : ℕ} (h : r ≤ i) : s.trunc r (s.trunc i k) = s.trunc r k := by
  unfold trunc
  congr 1
  funext j
  by_cases hj : j < r
  · have : j < i := by omega
    simp [hj, this]
  · simp [hj]
/-- no key cycle: k_i, on which the circuits of slot i are evaluated, is a function of td, S_1..S_{i-1} -/
theorem trunc_congr {i : ℕ} {k' : Key τ} (h0 : k.td = k'.td) (h : ∀ r < i, k.S r = k'.S r) :
    s.trunc i k = s.trunc i k' := by
  unfold trunc
  rw [h0]
  congr 1
  funext j
  split
  · exact h j ‹_›
  · rfl
/-- Viol at y reads only keys of rank <= r(y) -/
theorem viol_trunc {i : ℕ} {dg y h nu} (hr : s.rk k.td y < i) :
    s.Viol (s.trunc i k) dg y h nu ↔ s.Viol k dg y h nu := by
  unfold Viol
  simp only [trunc_td, trunc_S hr, trunc_trunc hr.le]
theorem decA_trunc {i r : ℕ} (hr : r < i) (X : Arr τ) : s.decA (s.trunc i k) r X = s.decA k r X := by
  unfold decA; simp only [trunc_S hr]
theorem conAt_trunc {i : ℕ} {tb X y g} (hr : s.rk k.td y < i) :
    s.ConAt (s.trunc i k) tb X y g ↔ s.ConAt k tb X y g := by
  unfold ConAt
  simp only [trunc_td, decA_trunc hr, trunc_trunc hr.le]
theorem rk_mem (wf : s.WF k) (y) : s.rk k.td y ∈ s.P k.td y := Nat.sInf_mem (wf.P_ne y)
theorem rk_le {td y n} (h : n ∈ s.P td y) : s.rk td y ≤ n := Nat.sInf_le h
theorem rk_rng (wf : s.WF k) (y) : 1 ≤ s.rk k.td y ∧ s.rk k.td y ≤ s.L := wf.P_rng y _ (rk_mem wf y)
/-- type N raises the rank -/
theorem rk_lt (wf : s.WF k) {y y'} (h : s.P k.td y' ⊆ s.P k.td y \ {s.rk k.td y}) :
    s.rk k.td y < s.rk k.td y' := by
  have h1 := h (rk_mem wf y')
  have h2 : s.rk k.td y ≤ s.rk k.td y' := rk_le h1.1
  have h3 : s.rk k.td y' ≠ s.rk k.td y := fun e => h1.2 (by simp [e])
  omega

theorem con_iff {k1 : Key τ} {y g} {X : Arr τ} :
    s.Con k1 s.dg y g (s.Wir g) (fun j => X (s.pp g (s.Wir g) j)) ↔
      s.Rule k1 y (X s.z).rho (bits X) g ∧
      ∀ j, s.CellOK (X s.z).rho (s.pp g (s.Wir g) j) (X (s.pp g (s.Wir g) j)) := Iff.rfl

/-- a failing constraint on opened cells is a violation -/
theorem viol_mk (wf : s.WF k) {k1 : Key τ} {tb tp X y h g}
    (he : s.opensD s.dg g (tb g) (tp g))
    (hc : ∀ j, s.fits (s.rk k1.td y) (X (s.pp g (tb g) j)).d ∧
      s.opens (h (s.rk k1.td y)) (s.pp g (tb g) j) (X (s.pp g (tb g) j)).d (X (s.pp g (tb g) j)).pa)
    (hf : ¬ s.ConAt k1 tb X y g) : s.Viol k1 s.dg y h (s.mkNu tb tp X (s.rk k1.td y) g) := by
  refine ⟨he, fun j => ?_, hf⟩
  show s.fits _ (s.cut _ _) ∧ s.opens _ _ (s.cut _ _) _
  rw [wf.cut_id _ _ (hc j).1]
  exact hc j

/-- Claim(m) for (X^{m-1}, y^m, h^m) -/
structure Claim (s : Sys τ) (k : Key τ) (g : τ.Pos) (yJ : τ.Y) (X : Arr τ) (y : τ.Y)
    (h : ℕ → τ.Root) : Prop where
  cells : ∀ g' ∈ s.G g, ∀ j, s.CellOK (h (s.rk k.td y), s.rk k.td y) (s.pp g' (s.Wir g') j)
    (X (s.pp g' (s.Wir g') j))
  rule : g ∉ s.U2 → ∃ k1 y1 r1, s.Rule k1 y1 r1 (bits X) g
  head : s.hd (bits X) = ⟨false, y, h, s.dg⟩
  bad : s.Bad k.td y
  le : s.le k.td y yJ
  sub : s.P k.td y ⊆ s.P k.td yJ

theorem g_mem (g : τ.Pos) : g ∈ s.G g := by simp [G]
theorem U_mem {g u : τ.Pos} (h : u ∈ s.U0 ∨ u ∈ s.U2) : u ∈ s.G g := by
  simp only [G, List.mem_cons, List.mem_append]; exact Or.inr h

/-- constraints of G(g) read only Q(g) -/
theorem reads_Q (wf : s.WF k) {g g'} (hg : g' ∈ s.G g) (j) :
    s.Q g (s.Wir g) (s.pp g' (s.Wir g') j) := by
  rcases List.mem_cons.1 hg with rfl | hg
  · exact Or.inl ⟨j, rfl⟩
  · right
    have h2 := wf.reads2 g' hg
    have h3 : s.z ∈ s.U0 ++ s.U2 := List.mem_append.2 (Or.inr wf.z_mem)
    rw [← List.mem_append]
    fin_cases j
    · exact hg
    · exact h2.1
    · exact h2.2
    · exact h3

/-- Claim(0): the clear checks -/
theorem claim_zero (wf : s.WF k) {y h g t} (hC : s.C y h g t) (hb : t.b = false)
    (htb : t.tb g = s.Wir g) (j : τ.Ch) (hbad : s.Bad k.td (t.ys j)) :
    Claim s k g (t.ys j) (s.clear k.td t j) (t.ys j) (t.hs j) where
  cells := fun g' hg' j' => by
    have := hC.cells hb j (s.rk k.td (t.ys j)) _ (rk_rng wf _).1 (rk_rng wf _).2
      (htb ▸ reads_Q wf hg' j')
    exact ⟨rfl, this.1, this.2⟩
  rule := fun hg => by
    have := hC.b1 hg j
    rw [htb] at this
    exact this
  head := by have := hC.b0 j; rw [hb] at this; exact this
  bad := hbad
  le := wf.le_refl _
  sub := fun _ h => h

/-- had some g' in G(g) failed on X^m, the root is a violation, for ANY siblings -/
theorem root_viol (wf : s.WF k) {i g yJ X y h} {t : Wit τ} (m)
    (hent : ∀ g' ∈ s.G g, s.opensD s.dg g' (t.tb g') (t.tp g'))
    (htb : ∀ g' ∈ s.G g, t.tb g' = s.Wir g') (cl : Claim s k g yJ X y h)
    (hf : ∃ g' ∈ s.G g, ¬ s.ConAt (s.trunc i k) s.Wir X y g') :
    s.Viol (s.trunc i k) s.dg y h (s.rootN (s.trunc i k) t g i m X y h) := by
  apply fold_keeps
  unfold leaf
  split
  · rename_i g' hfind
    have hm := List.mem_of_find?_eq_some hfind
    have hp := List.find?_some hfind
    refine viol_mk wf (hent g' hm) (fun j => ?_) (by simpa using hp)
    rw [htb g' hm]
    exact (cl.cells g' hm j).2
  · rename_i hnone
    obtain ⟨g', hm, hg'⟩ := hf
    have := List.find?_eq_none.1 hnone g' hm
    apply absurd _ hg'
    have h2 : s.ConAt (s.trunc i k) t.tb X y g' := by simpa using this
    unfold ConAt at h2 ⊢
    rw [htb g' hm] at h2
    exact h2

/-- if all of G(g) holds on X^m, U2 is the true tableau and ClBad = 1 -/
theorem clBad_of (wf : s.WF k) {g X y} (hall : ∀ g' ∈ s.G g, s.ConAt k s.Wir X y g') :
    (s.hd (bits (s.decA k (s.rk k.td y) X))).dg = s.dg ∧
    s.ClBad (s.trunc (s.rk k.td y) k) y (s.hd (bits (s.decA k (s.rk k.td y) X)))
      (s.aux (bits (s.decA k (s.rk k.td y) X))) (s.decA k (s.rk k.td y) X s.z).rho :=
  ⟨wf.sound0 _ y _ _ (fun u hu => (con_iff.1 (hall u (U_mem (Or.inl hu)))).1),
   wf.sound2 _ (rk_rng wf y).2 y _ _ (fun u hu => (con_iff.1 (hall u (U_mem (Or.inr hu)))).1)⟩

/-- Claim(m) => Claim(m+1) in type N, and the rank rises -/
theorem claim_step (wf : s.WF k) {g yJ X y h} (cl : Claim s k g yJ X y h)
    (hall : ∀ g' ∈ s.G g, s.ConAt k s.Wir X y g')
    (hN : ¬ ((s.hd (bits (s.decA k (s.rk k.td y) X))).be = true ∨
      (s.aux (bits (s.decA k (s.rk k.td y) X))).isR = true)) :
    Claim s k g yJ (s.decA k (s.rk k.td y) X) (s.hd (bits (s.decA k (s.rk k.td y) X))).y
      (s.hd (bits (s.decA k (s.rk k.td y) X))).h ∧
    s.rk k.td y < s.rk k.td (s.hd (bits (s.decA k (s.rk k.td y) X))).y := by
  obtain ⟨hdg, hbad, hc⟩ := clBad_of wf hall
  rcases hc with hB | hR | ⟨hbe, -, hle, hsub, hrho⟩
  · exact absurd (Or.inl hB.1) hN
  · exact absurd (Or.inr hR.2.1) hN
  simp only [trunc_td] at hbad hle hsub hrho
  refine ⟨⟨fun g' hg' j => ?_, fun _ => ⟨_, _, _, (con_iff.1 (hall g (g_mem g))).1⟩, ?_, hbad,
    wf.le_trans _ _ _ hle cl.le, fun n hn => cl.sub (hsub hn).1⟩, rk_lt wf hsub⟩
  · rw [← hrho]; exact (con_iff.1 (hall g' hg')).2 j
  · rw [← hbe, ← hdg]

/-- the U1 rule equals that of src, U2 wires are true values: only ClBad = 1 is left -/
theorem rule_of (wf : s.WF k) {i g y a x rho} (hi : i ≤ s.L) (hr : rho.2 ≤ s.L + 1)
    (h1 : g ∉ s.U2 → ∃ k1 y1 r1, s.Rule k1 y1 r1 a g)
    (h2 : s.ClBad (s.trunc i k) y (s.hd a) x rho) :
    s.Rule (s.trunc i k) y rho (s.bit (s.trunc i k) y a x rho) g := by
  by_cases hg : g ∈ s.U2
  · exact wf.complWire i hi y rho a x _ hr (fun u hu => by simp [bit, wf.U0_U1 u hu])
      (fun u hu => by simp [bit, hu]) h2 g hg
  · obtain ⟨k1, y1, r1, h⟩ := h1 hg
    have h' := wf.rule1 g hg _ (s.trunc i k) _ y _ rho _ h
    unfold Rule at h' ⊢
    simpa [bit, hg, (wf.reads1 g hg).1, (wf.reads1 g hg).2] using h'

theorem con_flat (wf : s.WF k) {i g y a x} (hi : i ≤ s.L)
    (h1 : g ∉ s.U2 → ∃ k1 y1 r1, s.Rule k1 y1 r1 a g)
    (h2 : s.ClBad (s.trunc i k) y (s.hd a) x s.zrho) :
    s.Con (s.trunc i k) s.dg y g (s.Wir g)
      (fun j => s.flat (s.trunc i k) y a x (s.pp g (s.Wir g) j)) :=
  con_iff.2 ⟨rule_of wf hi (le_refl _) h1 h2, fun _ => ⟨rfl, wf.zc_fits, wf.z_opens _⟩⟩

/-- NEST (uses the rank conditions of DescentConds) -/
theorem case_nest (wf : s.WF k) {g y yJ X ym hm} (hD : s.DescentConds k.td y yJ)
    (cl : Claim s k g yJ X ym hm) (hi : s.rk k.td y ≤ s.rk k.td ym) :
    s.Con (s.trunc (s.rk k.td y) k) s.dg y g (s.Wir g)
      (fun j => s.outOf (s.trunc (s.rk k.td y) k) (s.rk k.td y) y (.nest X) (s.pp g (s.Wir g) j)) := by
  have hlt : s.rk k.td y < s.rk k.td ym := by
    have : s.rk k.td y ≠ s.rk k.td ym := fun e => hD.2.1 (e ▸ cl.sub (rk_mem wf ym))
    omega
  have hc := cl.cells g (g_mem g)
  have hL := (rk_rng wf ym).2
  have hfit : ∀ j, s.fits (s.rk k.td y + 1) (X (s.pp g (s.Wir g) j)).d := fun j =>
    wf.fits_mono _ _ _ (by omega) hlt (by omega) (hc j).2.1
  have hz : (X s.z).rho = (hm (s.rk k.td ym), s.rk k.td ym) := (hc 3).1
  have hcl : s.ClBad (s.trunc (s.rk k.td y) k) y (s.hd (bits X)) ⟨false, s.aux0.nu, s.aux0.w0⟩
      (X s.z).rho := by
    rw [cl.head]
    refine ⟨cl.bad, Or.inr (Or.inr ⟨rfl, rfl, wf.le_trans _ _ _ cl.le hD.1.2, fun n hn => ?_, hz⟩)⟩
    have hn' : s.rk k.td ym ≤ n := rk_le hn
    exact ⟨hD.2.2 n (cl.sub hn) (by omega), fun e => by
      have : n = s.rk k.td y := e
      omega⟩
  have hr := rule_of wf (rk_rng wf y).2 (by rw [hz]; show s.rk k.td ym ≤ _; omega) cl.rule hcl
  simp only [outOf, hfit, if_true]
  refine ⟨hr, fun j => ?_⟩
  show s.CellOK (X s.z).rho _ _
  rw [hz]
  exact hc j

/-- RECORD -/
theorem case_record (wf : s.WF k) {g y yJ X ym hm nu} (cl : Claim s k g yJ X ym hm)
    (hi : s.rk k.td ym < s.rk k.td y) (hv : s.Viol (s.trunc (s.rk k.td y) k) s.dg ym hm nu) :
    s.Con (s.trunc (s.rk k.td y) k) s.dg y g (s.Wir g)
      (fun j => s.outOf (s.trunc (s.rk k.td y) k) (s.rk k.td y) y (.record X nu)
        (s.pp g (s.Wir g) j)) := by
  apply con_flat wf (rk_rng wf y).2 cl.rule
  rw [cl.head]
  exact ⟨cl.bad, Or.inr (Or.inl ⟨rfl, rfl, hi, hv⟩)⟩

/-- CARRY (uses hD : s.le yJ y) -/
theorem case_carry (wf : s.WF k) {g y yJ X ym hm} (hD : s.le k.td yJ y)
    (cl : Claim s k g yJ X ym hm) (hi : s.rk k.td ym < s.rk k.td y)
    (hall : ∀ g' ∈ s.G g, s.ConAt k s.Wir X ym g')
    (hBR : (s.hd (bits (s.decA k (s.rk k.td ym) X))).be = true ∨
      (s.aux (bits (s.decA k (s.rk k.td ym) X))).isR = true) :
    s.Con (s.trunc (s.rk k.td y) k) s.dg y g (s.Wir g)
      (fun j => s.outOf (s.trunc (s.rk k.td y) k) (s.rk k.td y) y
        (.carry (s.decA k (s.rk k.td ym) X)) (s.pp g (s.Wir g) j)) := by
  apply con_flat wf (rk_rng wf y).2 (fun _ => ⟨_, _, _, (con_iff.1 (hall g (g_mem g))).1⟩)
  obtain ⟨-, hbad, hc⟩ := clBad_of wf hall
  refine ⟨hbad, ?_⟩
  rcases hc with hB | hR | hN
  · exact Or.inl ⟨hB.1, hB.2.1, wf.le_trans _ _ _ (wf.le_trans _ _ _ hB.2.2 cl.le) hD⟩
  · have hlt : s.rk k.td (s.hd (bits (s.decA k (s.rk k.td ym) X))).y < s.rk k.td ym := hR.2.2.1
    exact Or.inr (Or.inl ⟨hR.1, hR.2.1, lt_trans hlt hi,
      (viol_trunc (lt_trans hlt hi)).2 ((viol_trunc hlt).1 hR.2.2.2)⟩)
  · rcases hBR with h | h
    · rw [hN.1] at h; cases h
    · rw [hN.2.1] at h; cases h

/-- ranks rise, so a case occurs within i = r(y) stages, and Con holds on out^i -/
theorem stages (wf : s.WF k) {g y yJ} {t : Wit τ} (hD : s.DescentConds k.td y yJ)
    (hent : ∀ g' ∈ s.G g, s.opensD s.dg g' (t.tb g') (t.tp g'))
    (htb : ∀ g' ∈ s.G g, t.tb g' = s.Wir g') :
    ∀ f m X ym hm, Claim s k g yJ X ym hm → s.rk k.td y ≤ s.rk k.td ym + f →
    s.Con (s.trunc (s.rk k.td y) k) s.dg y g (s.Wir g)
      (fun j => s.outOf (s.trunc (s.rk k.td y) k) (s.rk k.td y) y
        (s.unroll (s.trunc (s.rk k.td y) k) (s.rk k.td y)
          (s.rootN (s.trunc (s.rk k.td y) k) t g (s.rk k.td y)) (f + 1) m X ym hm)
        (s.pp g (s.Wir g) j)) := by
  intro f
  induction f with
  | zero =>
    intro m X ym hm cl hf
    rw [unroll, if_pos (by simpa using hf)]
    exact case_nest wf hD cl (by simpa using hf)
  | succ f ih =>
    intro m X ym hm cl hf
    rw [unroll]
    by_cases h1 : s.rk k.td y ≤ s.rk k.td ym
    · rw [if_pos (by simpa using h1)]; exact case_nest wf hD cl h1
    rw [if_neg (by simpa using h1)]
    have hlt : s.rk k.td ym < s.rk k.td y := by omega
    by_cases h2 : s.Viol (s.trunc (s.rk k.td y) k) s.dg ym hm
        (s.rootN (s.trunc (s.rk k.td y) k) t g (s.rk k.td y) m X ym hm)
    · rw [if_pos h2]; exact case_record wf cl hlt h2
    rw [if_neg h2]
    have hall : ∀ g' ∈ s.G g, s.ConAt k s.Wir X ym g' := fun g' hg' => by
      by_contra hn
      exact h2 (root_viol wf m hent htb cl ⟨g', hg', fun hc => hn ((conAt_trunc hlt).1 hc)⟩)
    simp only [trunc_td, decA_trunc hlt]
    by_cases h3 : (s.hd (bits (s.decA k (s.rk k.td ym) X))).be = true ∨
        (s.aux (bits (s.decA k (s.rk k.td ym) X))).isR = true
    · rw [if_pos h3]; exact case_carry wf hD.1.2 cl hlt hall h3
    rw [if_neg h3]
    obtain ⟨cl', hr⟩ := claim_step wf cl hall h3
    exact ih _ _ _ _ cl' (by omega)

theorem out_fits (wf : s.WF k) {y g t i k1 u} (hi : i ≤ s.L) :
    s.fits (i + 1) (s.out y g t i k1 u).d := by
  have hz : s.fits (i + 1) s.zc := wf.fits_mono _ _ _ (by omega) (by omega) (le_refl _) wf.zc_fits
  unfold out
  split
  · exact hz
  · generalize s.unroll _ _ _ _ _ _ _ _ = c
    cases c with
    | nest X =>
      simp only [outOf]
      split
      · assumption
      · rw [wf.zero_d]; exact hz
    | record X nu => exact hz
    | carry X => exact hz
    | none => simp only [outOf]; rw [wf.zero_d]; exact hz

theorem con_out (wf : s.WF k) {y h g t} (hC : s.C y h g t)
    (htb : ∀ g' ∈ s.G g, t.tb g' = s.Wir g') (hbad : s.Bad k.td y)
    (hD : t.b = false → s.DescentConds k.td y (t.ys (s.J k.td y t.ys t.w))) :
    s.Con (s.trunc (s.rk k.td y) k) s.dg y g (s.Wir g)
      (fun j => s.out y g t (s.rk k.td y) (s.trunc (s.rk k.td y) k) (s.pp g (s.Wir g) j)) := by
  unfold out
  cases hb : t.b with
  | true =>
    simp only [if_true]
    apply con_flat wf (rk_rng wf y).2
    · intro hg
      have := hC.b1 hg s.c1
      rw [htb g (g_mem g)] at this
      exact this
    · rw [hC.b0, hb, (hC.base hb).2]
      exact ⟨hbad, Or.inl ⟨rfl, (hC.base hb).1, wf.le_refl _⟩⟩
  | false =>
    simp only [Bool.false_eq_true, if_false, trunc_td]
    have h1 := (rk_rng wf y).1
    have h2 := (rk_rng wf (t.ys (s.J k.td y t.ys t.w))).1
    have := stages wf (hD hb) hC.ent htb (s.rk k.td y - 1) 0 _ _ _
      (claim_zero wf hC hb (htb g (g_mem g)) _ (hD hb).1.1) (by omega)
    rw [Nat.sub_add_cancel h1] at this
    exact this

/-- local soundness, deterministic core: Con holds on the decryptions of the opened cells -/
theorem c_core (wf : s.WF k) (e1 : s.DecCorrect k) {y h g t} (hC : s.C y h g t)
    (htb : ∀ g' ∈ s.G g, t.tb g' = s.Wir g') (hbad : s.Bad k.td y)
    (hD : t.b = false → s.DescentConds k.td y (t.ys (s.J k.td y t.ys t.w))) :
    s.Con (s.trunc (s.rk k.td y) k) s.dg y g (s.Wir g)
      (fun j => s.Dec (s.rk k.td y) (k.S (s.rk k.td y))
        (t.oc (s.rk k.td y) (s.pp g (s.Wir g) j))) := by
  have h := con_out wf hC htb hbad hD
  have hr := rk_rng wf y
  have : (fun j => s.Dec (s.rk k.td y) (k.S (s.rk k.td y)) (t.oc (s.rk k.td y) (s.pp g (s.Wir g) j)))
      = fun j => s.out y g t (s.rk k.td y) (s.trunc (s.rk k.td y) k) (s.pp g (s.Wir g) j) := by
    funext j
    have hc := (hC.c _ j hr.1 hr.2).2
    rw [htb g (g_mem g)] at hc
    exact e1 _ _ _ hr.1 hr.2 hc (out_fits wf hr.2)
  rw [this]; exact h

/-- explicit collisions, computed from (wit, nu) and the true table -/
def CollD (s : Sys τ) (t : Wit τ) (nu : Nu τ) : Prop :=
  (∃ g' ∈ s.G nu.g, s.opensD s.dg g' (t.tb g') (t.tp g') ∧ s.opensD s.dg g' (s.Wir g') (s.Wpa g') ∧
    t.tb g' ≠ s.Wir g') ∨
  (s.opensD s.dg nu.g nu.e nu.pe ∧ s.opensD s.dg nu.g (s.Wir nu.g) (s.Wpa nu.g) ∧ nu.e ≠ s.Wir nu.g)
def CollH (s : Sys τ) (rt : τ.Root) (i : ℕ) (t : Wit τ) (nu : Nu τ) : Prop :=
  ∃ j, s.opens rt (s.pp nu.g nu.e j) (nu.c j) (nu.pa j) ∧
    s.opens rt (s.pp nu.g nu.e j) (t.oc i (s.pp nu.g nu.e j)) (t.op i (s.pp nu.g nu.e j)) ∧
    nu.c j ≠ t.oc i (s.pp nu.g nu.e j)
def ClosErr (s : Sys τ) (td : τ.Td) (y : τ.Y) (t : Wit τ) : Prop :=
  s.Mrg y t.ys t.w ∧ s.Bad td y ∧ ¬ s.DescentConds td y (t.ys (s.J td y t.ys t.w))

/-- a violation at g together with a witness of instance g is a collision or a closure error -/
theorem c_break (wf : s.WF k) (e1 : s.DecCorrect k) {y h t} {nu : Nu τ} (hC : s.C y h nu.g t)
    (hbad : s.Bad k.td y) (hv : s.Viol k s.dg y h nu) :
    s.CollD t nu ∨ s.CollH (h (s.rk k.td y)) (s.rk k.td y) t nu ∨ s.ClosErr k.td y t := by
  by_contra hn
  simp only [not_or] at hn
  obtain ⟨n1, n2, n3⟩ := hn
  have htb : ∀ g' ∈ s.G nu.g, t.tb g' = s.Wir g' := fun g' hg' => by
    by_contra hne
    exact n1 (Or.inl ⟨g', hg', hC.ent g' hg', wf.dg_opens g', hne⟩)
  have he : nu.e = s.Wir nu.g := by
    by_contra hne
    exact n1 (Or.inr ⟨hv.1, wf.dg_opens _, hne⟩)
  have hr := rk_rng wf y
  have hc : ∀ j, nu.c j = t.oc (s.rk k.td y) (s.pp nu.g nu.e j) := fun j => by
    by_contra hne
    have := (hC.c _ j hr.1 hr.2).1
    rw [htb _ (g_mem _), ← he] at this
    exact n2 ⟨j, (hv.2.1 j).2, this, hne⟩
  apply hv.2.2
  have := c_core wf e1 hC htb hbad (fun hb => by
    by_contra hD
    exact n3 ⟨hC.mrg hb, hbad, hD⟩)
  simp only [hc]
  rw [he]
  exact this

/-- extraction: Ext ends within L+1-r(y) rounds with a base witness or a break -/
theorem ext_rounds (wf : s.WF k) : ∀ f y h pi X, s.Held k y h pi X → s.L < s.rk k.td y + f →
    s.ResOK k y (s.ext k f y h pi X) := by
  intro f
  induction f with
  | zero => intro y h pi X _ hf; have := (rk_rng wf y).2; omega
  | succ f ih =>
    intro y h pi X hH hf
    rw [ext]
    by_cases hg : ∃ g, ¬ s.ConAt k s.Wir X y g
    · rw [dif_pos hg]
      exact ⟨hH.acc, hH.bad, viol_mk wf (wf.dg_opens _) (fun j => hH.cells _) hg.choose_spec⟩
    rw [dif_neg hg]
    have hall : ∀ g, s.ConAt k s.Wir X y g := fun g => by
      by_contra hn; exact hg ⟨g, hn⟩
    obtain ⟨hdg, hbad, hc⟩ := clBad_of wf (g := s.z) (fun g' _ => hall g')
    have hV := wf.sound1 _ y _ _ (fun g _ => (con_iff.1 (hall g)).1)
    rw [hdg] at hV
    rcases hc with hB | hR | hN
    · rw [if_pos hB.1]; exact ⟨hB.2.1, hbad, hB.2.2⟩
    · rw [if_neg (by simp [hR.1]), if_pos hR.2.1]
      refine ⟨hV.resolve_left (by simp [hR.1]), hbad, ?_⟩
      have := (viol_trunc (k := k) hR.2.2.1).1 hR.2.2.2
      rw [hdg] at this
      exact this
    · rw [if_neg (by simp [hN.1]), if_neg (by simp [hN.2.1])]
      obtain ⟨hbe, -, hle, hsub, hrho⟩ := hN
      simp only [trunc_td] at hbad hle hsub hrho
      have hlt := rk_lt wf hsub
      have := ih _ _ (s.pi (bits (s.decA k (s.rk k.td y) X))) (s.decA k (s.rk k.td y) X)
        ⟨hV.resolve_left (by simp [hbe]), hbad, fun u => by
          have h0 := (con_iff.1 (hall u)).2 0
          rw [hrho] at h0
          exact h0.2⟩ (by omega)
      revert this
      generalize s.ext k f _ _ _ _ = r
      cases r with
      | base y0 w0 => exact fun h => ⟨h.1, h.2.1, wf.le_trans _ _ _ h.2.2 hle⟩
      | brk => exact id
      | fail => exact id

theorem ext_ok (wf : s.WF k) {y h pi X} (hH : s.Held k y h pi X) :
    s.ResOK k y (s.ext k s.L y h pi X) :=
  ext_rounds wf _ _ _ _ _ hH (by have := (rk_rng wf y).1; omega)
end Sys

/-! ## Check gives the start of extraction; lengths; the table hypotheses from a NAND tableau -/
namespace Sys
variable {τ : Ty} {s : Sys τ} {k : Key τ}
/-- Check(o): h^i = HT(D^i), D^i in CT_i^T, V(dg*,tau) -/
def Check (s : Sys τ) (HT : (τ.Pos → τ.Cell) → τ.Root) (y : τ.Y) (h : ℕ → τ.Root) (pi : τ.Pi)
    (D : ℕ → τ.Pos → τ.Cell) : Prop :=
  (∀ i, 1 ≤ i → i ≤ s.L → h i = HT (D i) ∧ ∀ u, s.fits i (D i u)) ∧ s.V s.dg y h pi
/-- Ext on an object: only slot r(y) is read -/
noncomputable def Ext (s : Sys τ) (k : Key τ) (path : (τ.Pos → τ.Cell) → τ.Pos → τ.Path) (y : τ.Y)
    (h : ℕ → τ.Root) (pi : τ.Pi) (D : ℕ → τ.Pos → τ.Cell) : Res τ :=
  s.ext k s.L y h pi (fun u => ⟨s.zero.a, s.zrho, path (D (s.rk k.td y)) u, D (s.rk k.td y) u⟩)
theorem extract_or_break (wf : s.WF k) {HT path} (hT : ∀ D u, s.opens (HT D) u (D u) (path D u))
    {y h pi D} (hc : s.Check HT y h pi D) (hb : s.Bad k.td y) :
    (∃ y0 w0, s.Ext k path y h pi D = .base y0 w0 ∧ s.Base y0 w0 ∧ s.Bad k.td y0 ∧ s.le k.td y0 y) ∨
    (∃ y' h' pi' nu, s.Ext k path y h pi D = .brk y' h' pi' nu ∧ s.Break k y' h' pi' nu) := by
  have hr := rk_rng wf y
  have : s.ResOK k y (s.Ext k path y h pi D) := ext_ok wf ⟨hc.2, hb, fun u => by
    refine ⟨(hc.1 _ hr.1 hr.2).2 u, ?_⟩
    rw [(hc.1 _ hr.1 hr.2).1]
    exact hT _ u⟩
  revert this
  generalize s.Ext k path y h pi D = r
  cases r with
  | base y0 w0 => exact fun h => Or.inl ⟨y0, w0, rfl, h⟩
  | brk y' h' pi' nu => exact fun h => Or.inr ⟨y', h', pi', nu, rfl, h⟩
  | fail => exact False.elim
end Sys

/-- |CT_i| = l_i + c with l_i = l_{i+1}+c+|rho|+|pa|+1, |CT_{L+1}| = 0; o = c+|rho|+|pa|+1 -/
def ctLen (L o i : ℕ) : ℕ := (L + 1 - i) * o
theorem ctLen_rec (L o i : ℕ) (hi : i ≤ L) : ctLen L o i = ctLen L o (i + 1) + o ∧ ctLen L o (L + 1) = 0 := by
  unfold ctLen
  have : L + 1 - i = (L + 1 - (i + 1)) + 1 := by omega
  rw [this, Nat.add_mul]; simp
/-- zero-padded strings satisfy the length fields of WF -/
theorem strings_ok (L o : ℕ) :
    let fits : ℕ → (ℕ → Bool) → Prop := fun r d => ∀ n, ctLen L o r ≤ n → d n = false
    let cut : ℕ → (ℕ → Bool) → ℕ → Bool := fun r d n => if n < ctLen L o r then d n else false
    (∀ r r' d, r ≤ r' → fits r' d → fits r d) ∧ (∀ r d, fits r d → cut r d = d) ∧
    (∀ r d, fits r (cut r d)) ∧ fits (L + 1) (fun _ => false) := by
  refine ⟨fun r r' d hr h n hn => h n (le_trans (Nat.mul_le_mul_right _ (by omega)) hn),
    fun r d h => ?_, fun r d n hn => by simp [Nat.not_lt.2 hn], fun _ _ => rfl⟩
  funext n
  by_cases hn : n < ctLen L o r
  · simp [hn]
  · simp [hn, h n (Nat.not_lt.1 hn)]
/-- if a root is as long as the cell it binds, |CT_1| >= 2^L - 1 (j = L-1) -/
theorem binding_root_blowup (L : ℕ) (ct root : ℕ → ℕ) (h1 : ∀ i, ct i ≤ root i)
    (h2 : ∀ i, i ≤ L → root (i + 1) + ct (i + 1) + 1 ≤ ct i) :
    ∀ j ≤ L, 2 ^ (j + 1) ≤ ct (L - j) + 1 := by
  intro j
  induction j with
  | zero => intro _; have := h2 L le_rfl; simp; omega
  | succ j ih =>
    intro hj
    have a := ih (by omega)
    have b := h2 (L - (j + 1)) (by omega)
    have e : L - (j + 1) + 1 = L - j := by omega
    rw [e] at b
    have c := h1 (L - j)
    rw [pow_succ]; omega

inductive Kind | free | const (b : Bool) | nand | out | dg (n : ℕ) | key (n : ℕ) | yb (n : ℕ) | rho (n : ℕ)
  deriving DecidableEq
abbrev BTy (τ : Ty) : Ty := { τ with A := Bool }
def Kind.gate : Kind → Bool | .nand => true | .out => true | _ => false
def Kind.pub : Kind → Bool | .key _ => false | .yb _ => false | .rho _ => false | _ => true

structure Nand {τ : Ty} (s : Sys (BTy τ)) where
  kind : τ.E → Kind
  eD : τ.Dg → ℕ → Bool
  eK : Key (BTy τ) → ℕ → Bool
  eY : τ.Y → ℕ → Bool
  eR : τ.Root × ℕ → ℕ → Bool
  ord : τ.Pos → ℕ
  o1 : τ.Pos
  o2 : τ.Pos
  /-- input wires of ClBad for (k, y, U0 of a, (ty,nu,w0), rho) -/
  inp : Key (BTy τ) → τ.Y → (τ.Pos → Bool) → Aux (BTy τ) → τ.Root × ℕ → τ.Pos → Bool

namespace Nand
variable {τ : Ty} {s : Sys (BTy τ)} (n : Nand s)
def ob (k : Key (BTy τ)) (dg : τ.Dg) (y : τ.Y) (rho : τ.Root × ℕ) (a b c : Bool) : Kind → Prop
  | .free => True
  | .const v => a = v
  | .nand => a = !(b && c)
  | .out => a = (!(b && c)) ∧ a = true
  | .dg j => a = n.eD dg j
  | .key j => a = n.eK k j
  | .yb j => a = n.eY y j
  | .rho j => a = n.eR rho j
/-- value of wire g when the non-gate wires carry a -/
def eval (a : τ.Pos → Bool) (g : τ.Pos) : Bool :=
  if _h : (n.kind (s.Wir g)).gate = true ∧ n.ord (s.pu (s.Wir g)) < n.ord g ∧ n.ord (s.pv (s.Wir g)) < n.ord g
  then !(eval a (s.pu (s.Wir g)) && eval a (s.pv (s.Wir g))) else a g
termination_by n.ord g
decreasing_by exacts [_h.2.1, _h.2.2]
/-- the non-gate wires of S carry the constants and the bits of dg, k, y, rho -/
def Inputs (k : Key (BTy τ)) (y : τ.Y) (rho : τ.Root × ℕ) (a : τ.Pos → Bool) (S : τ.Pos → Prop) : Prop :=
  ∀ g, S g → (n.kind (s.Wir g)).gate = false → n.ob k s.dg y rho (a g) false false (n.kind (s.Wir g))
structure OK (k : Key (BTy τ)) : Prop where
  /-- only the table's entries have a kind; the entry of a complaint is arbitrary -/
  obeys_iff : ∀ k1 dg y rho g a b c, s.obeys k1 dg y rho (s.Wir g) a b c ↔ n.ob k1 dg y rho a b c (n.kind (s.Wir g))
  topo : ∀ g, (n.kind (s.Wir g)).gate = true →
    n.ord (s.pu (s.Wir g)) < n.ord g ∧ n.ord (s.pv (s.Wir g)) < n.ord g
  reads1 : ∀ g, g ∉ s.U2 → s.pu (s.Wir g) ∉ s.U2 ∧ s.pv (s.Wir g) ∉ s.U2
  reads2 : ∀ g ∈ s.U0 ++ s.U2, s.pu (s.Wir g) ∈ s.U0 ++ s.U2 ∧ s.pv (s.Wir g) ∈ s.U0 ++ s.U2
  pub1 : ∀ g, g ∉ s.U2 → (n.kind (s.Wir g)).pub = true
  in0 : ∀ g ∈ s.U0, (n.kind (s.Wir g)).gate = false
  o1 : n.o1 ∉ s.U2 ∧ n.kind (s.Wir n.o1) = .out
  o2 : n.o2 ∈ s.U2 ∧ n.kind (s.Wir n.o2) = .out
  o2_only : ∀ g ∈ s.U2, n.kind (s.Wir g) = .out → g = n.o2
  dg_read : ∀ a, (∀ g ∈ s.U0, ∀ j, n.kind (s.Wir g) = .dg j → a g = n.eD s.dg j) → (s.hd a).dg = s.dg
  /-- the circuit on U1 accepts only if be or V -/
  comp1 : ∀ k1 y rho a, n.Inputs k1 y rho a (· ∉ s.U2) → n.eval a n.o1 = true →
    (s.hd a).be = true ∨ s.V (s.hd a).dg (s.hd a).y (s.hd a).h (s.pi a)
  /-- the circuit on U2 computes ClBad -/
  comp2 : ∀ i ≤ s.L, ∀ y rho a, n.Inputs (s.trunc i k) y rho a (· ∈ s.U2) → n.eval a n.o2 = true →
    s.ClBad (s.trunc i k) y (s.hd a) (s.aux a) rho
  comp2' : ∀ i ≤ s.L, ∀ y rho a x, rho.2 ≤ s.L + 1 → s.ClBad (s.trunc i k) y (s.hd a) x rho →
    n.eval (n.inp (s.trunc i k) y a x rho) n.o2 = true
  wire2 : ∀ k1 y a x rho u, s.wire2 k1 y a x rho u = n.eval (n.inp k1 y a x rho) u
  inp0 : ∀ k1 y a x rho, ∀ u ∈ s.U0, n.inp k1 y a x rho u = a u
  inp2 : ∀ k1 y a x rho, n.Inputs k1 y rho (n.inp k1 y a x rho) (· ∈ s.U2)
variable {n} {k : Key (BTy τ)}
theorem eval_gate (ok : n.OK k) {a g} (h : (n.kind (s.Wir g)).gate = true) :
    n.eval a g = !(n.eval a (s.pu (s.Wir g)) && n.eval a (s.pv (s.Wir g))) := by
  rw [eval, dif_pos ⟨h, ok.topo g h⟩]
theorem eval_in {a g} (h : (n.kind (s.Wir g)).gate = false) : n.eval a g = a g := by
  rw [eval, dif_neg (by simp [h])]
theorem ob_gate {k1 dg y rho a b c kd} (h : n.ob k1 dg y rho a b c kd) (hg : kd.gate = true) :
    a = !(b && c) := by
  cases kd <;> simp_all [ob, Kind.gate]
theorem ob_in {k1 dg y rho a b c b' c' kd} (h : n.ob k1 dg y rho a b c kd) (hg : kd.gate = false) :
    n.ob k1 dg y rho a b' c' kd := by
  cases kd <;> simp_all [ob, Kind.gate]
/-- an array obeying the gates of a read-closed set is the true tableau there -/
theorem tableau (ok : n.OK k) {k1 y rho a} (S : τ.Pos → Prop)
    (cl : ∀ g, S g → S (s.pu (s.Wir g)) ∧ S (s.pv (s.Wir g)))
    (hr : ∀ g, S g → (n.kind (s.Wir g)).gate = true → s.Rule k1 y rho a g) :
    ∀ g, S g → n.eval a g = a g := by
  intro g
  induction hn : n.ord g using Nat.strong_induction_on generalizing g with
  | _ m ih =>
    intro hS
    cases hg : (n.kind (s.Wir g)).gate with
    | false => exact eval_in hg
    | true =>
      rw [eval_gate ok hg, ih _ (hn ▸ (ok.topo g hg).1) _ rfl (cl g hS).1,
        ih _ (hn ▸ (ok.topo g hg).2) _ rfl (cl g hS).2]
      exact (ob_gate ((ok.obeys_iff ..).1 (hr g hS hg)) hg).symm
theorem rule1 (ok : n.OK k) : ∀ g, g ∉ s.U2 → ∀ k1 k2 y1 y2 r1 r2 a,
    s.Rule k1 y1 r1 a g → s.Rule k2 y2 r2 a g := by
  intro g hg k1 k2 y1 y2 r1 r2 a h
  have hp := ok.pub1 g hg
  unfold Sys.Rule at h ⊢
  rw [ok.obeys_iff] at h ⊢
  revert hp h
  cases n.kind (s.Wir g) <;> simp [ob, Kind.pub]
theorem sound0 (ok : n.OK k) : ∀ k1 y rho a, (∀ g ∈ s.U0, s.Rule k1 y rho a g) → (s.hd a).dg = s.dg := by
  intro k1 y rho a h
  refine ok.dg_read a (fun g hg j hj => ?_)
  have := (ok.obeys_iff ..).1 (h g hg)
  rw [hj] at this
  exact this
theorem sound1 (ok : n.OK k) : ∀ k1 y rho a, (∀ g, g ∉ s.U2 → s.Rule k1 y rho a g) →
    (s.hd a).be = true ∨ s.V (s.hd a).dg (s.hd a).y (s.hd a).h (s.pi a) := by
  intro k1 y rho a h
  refine ok.comp1 k1 y rho a (fun g hg hk => ob_in ((ok.obeys_iff ..).1 (h g hg)) hk) ?_
  rw [tableau ok (· ∉ s.U2) ok.reads1 (fun g hg _ => h g hg) _ ok.o1.1]
  have := (ok.obeys_iff ..).1 (h _ ok.o1.1)
  rw [ok.o1.2] at this
  exact this.2
theorem sound2 (ok : n.OK k) : ∀ i ≤ s.L, ∀ y rho a, (∀ g ∈ s.U2, s.Rule (s.trunc i k) y rho a g) →
    s.ClBad (s.trunc i k) y (s.hd a) (s.aux a) rho := by
  intro i hi y rho a h
  refine ok.comp2 i hi y rho a (fun g hg hk => ob_in ((ok.obeys_iff ..).1 (h g hg)) hk) ?_
  rw [tableau ok (· ∈ s.U0 ++ s.U2) ok.reads2 (k1 := s.trunc i k) (y := y) (rho := rho)
    (fun g hg hk => by
      rcases List.mem_append.1 hg with h0 | h2
      · rw [ok.in0 g h0] at hk; cases hk
      · exact h g h2) _ (List.mem_append.2 (Or.inr ok.o2.1))]
  have := (ok.obeys_iff ..).1 (h _ ok.o2.1)
  rw [ok.o2.2] at this
  exact this.2
theorem complWire (ok : n.OK k) : ∀ i ≤ s.L, ∀ y rho a x b, rho.2 ≤ s.L + 1 → (∀ u ∈ s.U0, b u = a u) →
    (∀ u ∈ s.U2, b u = s.wire2 (s.trunc i k) y a x rho u) →
    s.ClBad (s.trunc i k) y (s.hd a) x rho → ∀ g ∈ s.U2, s.Rule (s.trunc i k) y rho b g := by
  intro i hi y rho a x b hr h0 h2 hc g hg
  have hb : ∀ u ∈ s.U0 ++ s.U2, b u = n.eval (n.inp (s.trunc i k) y a x rho) u := fun u hu => by
    rcases List.mem_append.1 hu with hu | hu
    · rw [h0 u hu, eval_in (ok.in0 u hu), ok.inp0 _ _ _ _ _ u hu]
    · rw [h2 u hu, ok.wire2]
  have hg' : g ∈ s.U0 ++ s.U2 := List.mem_append.2 (Or.inr hg)
  unfold Sys.Rule
  rw [ok.obeys_iff, hb g hg', hb _ (ok.reads2 g hg').1, hb _ (ok.reads2 g hg').2]
  cases hk : (n.kind (s.Wir g)).gate with
  | false => rw [eval_in hk]; exact ob_in (ok.inp2 _ _ _ _ _ g hg hk) hk
  | true =>
    have he := eval_gate ok (a := n.inp (s.trunc i k) y a x rho) hk
    by_cases ho : n.kind (s.Wir g) = .out
    · rw [ho]
      refine ⟨he, ?_⟩
      rw [ok.o2_only g hg ho]
      exact ok.comp2' i hi y rho a x hr hc
    · revert hk ho
      cases n.kind (s.Wir g) <;> simp [ob, Kind.gate]
      simpa using he
/-- the converse of sound1: a run of the circuit on U1 that outputs 1 obeys all rules of U1 -/
theorem run1 (ok : n.OK k) (only : ∀ g, g ∉ s.U2 → n.kind (s.Wir g) = .out → g = n.o1) {k1 y rho a}
    (hi : n.Inputs k1 y rho a (· ∉ s.U2)) (h : n.eval a n.o1 = true) :
    ∀ g, g ∉ s.U2 → s.Rule k1 y rho (n.eval a) g := by
  intro g hg
  unfold Sys.Rule
  rw [ok.obeys_iff]
  cases hk : (n.kind (s.Wir g)).gate with
  | false => rw [eval_in hk]; exact ob_in (hi g hg hk) hk
  | true =>
    have he := eval_gate ok (a := a) hk
    by_cases ho : n.kind (s.Wir g) = .out
    · rw [ho]
      exact ⟨he, by rw [only g hg ho]; exact h⟩
    · revert hk ho
      cases n.kind (s.Wir g) <;> simp [ob, Kind.gate]
      simpa using he
end Nand

namespace Sys
variable {τ : Ty} {s : Sys τ} {k : Key τ}
/-- ranks rise, so a case occurs (for every slot i; needs Claim, hence Bad(y_J), but not the rank conditions of DescentConds) -/
theorem unroll_ne_none (wf : s.WF k) {g yJ i} {t : Wit τ}
    (hent : ∀ g' ∈ s.G g, s.opensD s.dg g' (t.tb g') (t.tp g'))
    (htb : ∀ g' ∈ s.G g, t.tb g' = s.Wir g') :
    ∀ f m X ym hm, Claim s k g yJ X ym hm → i ≤ s.rk k.td ym + f →
    s.unroll (s.trunc i k) i (s.rootN (s.trunc i k) t g i) (f + 1) m X ym hm ≠ .none := by
  intro f
  induction f with
  | zero =>
    intro m X ym hm cl hf
    rw [unroll, if_pos (by simpa using hf)]
    exact fun h => by cases h
  | succ f ih =>
    intro m X ym hm cl hf
    rw [unroll]
    by_cases h1 : i ≤ s.rk k.td ym
    · rw [if_pos (by simpa using h1)]; exact fun h => by cases h
    rw [if_neg (by simpa using h1)]
    have hlt : s.rk k.td ym < i := by omega
    by_cases h2 : s.Viol (s.trunc i k) s.dg ym hm (s.rootN (s.trunc i k) t g i m X ym hm)
    · rw [if_pos h2]; exact fun h => by cases h
    rw [if_neg h2]
    have hall : ∀ g' ∈ s.G g, s.ConAt k s.Wir X ym g' := fun g' hg' => by
      by_contra hn
      exact h2 (root_viol wf m hent htb cl ⟨g', hg', fun hc => hn ((conAt_trunc hlt).1 hc)⟩)
    simp only [trunc_td, decA_trunc hlt]
    by_cases h3 : (s.hd (bits (s.decA k (s.rk k.td ym) X))).be = true ∨
        (s.aux (bits (s.decA k (s.rk k.td ym) X))).isR = true
    · rw [if_pos h3]; exact fun h => by cases h
    rw [if_neg h3]
    obtain ⟨cl', hr⟩ := claim_step wf cl hall h3
    exact ih _ _ _ _ cl' (by omega)
/-- the i stages that out gives slot i suffice: a case occurs whenever the blamed input is Bad -/
theorem out_stops (wf : s.WF k) {y h g t i} (hC : s.C y h g t) (hb : t.b = false)
    (htb : ∀ g' ∈ s.G g, t.tb g' = s.Wir g') (hJ : s.Bad k.td (t.ys (s.J k.td y t.ys t.w))) (hi : 1 ≤ i) :
    s.unroll (s.trunc i k) i (s.rootN (s.trunc i k) t g i) i 0 (s.clear k.td t (s.J k.td y t.ys t.w))
      (t.ys (s.J k.td y t.ys t.w)) (t.hs (s.J k.td y t.ys t.w)) ≠ .none := by
  have h2 := (rk_rng wf (t.ys (s.J k.td y t.ys t.w))).1
  have := unroll_ne_none (i := i) wf hC.ent htb (i - 1) 0 _ _ _
    (claim_zero wf hC hb (htb g (g_mem g)) _ hJ) (by omega)
  rwa [Nat.sub_add_cancel hi] at this
/-- once a case occurs, further stages do not change it -/
theorem unroll_more {i N} (d : ℕ) : ∀ f m X y h, s.unroll k i N f m X y h ≠ .none →
    s.unroll k i N (f + d) m X y h = s.unroll k i N f m X y h := by
  intro f
  induction f with
  | zero => intro m X y h hn; exact absurd rfl hn
  | succ f ih =>
    intro m X y h hn
    rw [Nat.add_right_comm]
    simp only [unroll] at hn ⊢
    split_ifs at hn ⊢ <;> first | rfl | exact ih _ _ _ _ hn
/-- once the extractor returns, further rounds do not change its result -/
theorem ext_more (d : ℕ) : ∀ f y h pi X, s.ext k f y h pi X ≠ .fail →
    s.ext k (f + d) y h pi X = s.ext k f y h pi X := by
  intro f
  induction f with
  | zero => intro y h pi X hn; exact absurd rfl hn
  | succ f ih =>
    intro y h pi X hn
    rw [Nat.add_right_comm]
    simp only [ext] at hn ⊢
    split_ifs at hn ⊢ <;> first | rfl | exact ih _ _ _ _ hn
/-- the fields of WF that do not speak of the table's gates -/
structure WF0 (s : Sys τ) (k : Key τ) : Prop where
  P_ne : ∀ y, (s.P k.td y).Nonempty
  P_rng : ∀ y, ∀ n ∈ s.P k.td y, 1 ≤ n ∧ n ≤ s.L
  le_refl : ∀ y, s.le k.td y y
  le_trans : ∀ a b c, s.le k.td a b → s.le k.td b c → s.le k.td a c
  fits_mono : ∀ r r' d, 1 ≤ r → r ≤ r' → r' ≤ s.L + 1 → s.fits r' d → s.fits r d
  cut_id : ∀ r d, s.fits r d → s.cut r d = d
  zc_fits : s.fits (s.L + 1) s.zc
  zero_d : s.zero.d = s.zc
  z_opens : ∀ u, s.opens s.zroot u s.zc (s.zpa u)
  dg_opens : ∀ g, s.opensD s.dg g (s.Wir g) (s.Wpa g)
  z_mem : s.z ∈ s.U2
  U0_U1 : ∀ u ∈ s.U0, u ∉ s.U2
end Sys
theorem Nand.wf {τ : Ty} {s : Sys (BTy τ)} {n : Nand s} {k : Key (BTy τ)} (h : s.WF0 k) (ok : n.OK k) :
    s.WF k :=
  ⟨h.P_ne, h.P_rng, h.le_refl, h.le_trans, h.fits_mono, h.cut_id, h.zc_fits, h.zero_d, h.z_opens,
    h.dg_opens, h.z_mem, h.U0_U1, ok.reads1, ok.reads2, Nand.rule1 ok, Nand.sound0 ok, Nand.sound1 ok,
    Nand.sound2 ok, Nand.complWire ok⟩

/-! A bit-level instance: L = 2, T = 30, real NAND circuits for both brackets, all three types occur;
the cell hash is trivial (so one fixed nu is always a violation), V is unsound. -/
namespace NegativeCases
abbrev P30 := Fin 30
abbrev τ0 : Ty := ⟨Bool, Bool, Bool, Unit, P30, Bool, Kind × P30 × P30, List (Bool × ℕ), Unit, Unit, Bool,
  Unit, Bool, Unit⟩
def tb (g : P30) : Kind × P30 × P30 := match g.val with
  | 2 => (.dg 0, g, g) | 4 => (.nand, 0, 0) | 5 => (.nand, 3, 3) | 6 => (.out, 4, 5)
  | 7 => (.rho 0, g, g) | 8 => (.key 0, g, g) | 9 => (.yb 0, g, g)
  | 12 => (.nand, 0, 0) | 13 => (.nand, 1, 1) | 14 => (.nand, 9, 9) | 15 => (.nand, 10, 10)
  | 16 => (.nand, 0, 11) | 17 => (.nand, 10, 13) | 18 => (.nand, 17, 17) | 19 => (.nand, 18, 9)
  | 20 => (.nand, 15, 1) | 21 => (.nand, 20, 20) | 22 => (.nand, 14, 7) | 23 => (.nand, 22, 22)
  | 24 => (.nand, 21, 23) | 25 => (.nand, 19, 24) | 26 => (.nand, 12, 25) | 27 => (.nand, 16, 26)
  | 28 => (.nand, 8, 27) | 29 => (.out, 28, 28) | _ => (.free, g, g)
def evF (a : P30 → Bool) : ℕ → P30 → Bool
  | 0, g => a g
  | f + 1, g => if (tb g).1.gate then !(evF a f (tb g).2.1 && evF a f (tb g).2.2) else a g
/-- the rules; constants, which the table does not use, are read with the flag out set -/
def ob0 (td dg y r a b c : Bool) : Kind → Prop
  | .free => True | .const v => a = v ∧ a = true | .nand => a = !(b && c) | .out => a = (!(b && c)) ∧ a = true
  | .dg _ => a = dg | .key _ => a = td | .yb _ => a = y | .rho _ => a = r
def nu0 : Nu (BTy τ0) := ⟨(29 : P30), tb 29, (), fun _ => [], fun _ => ()⟩
def inp (td y : Bool) (a : P30 → Bool) (x w r : Bool) (g : P30) : Bool := match g.val with
  | 7 => r | 8 => td | 9 => y | 10 => x | 11 => w | 0 => a 0 | 1 => a 1 | 2 => a 2 | _ => false
def dec : List (Bool × ℕ) → Plain (BTy τ0)
  | [] => ⟨false, ((), 0), (), []⟩
  | (a, r) :: d => ⟨a, ((), r), (), d⟩
def U2 : List P30 := (List.finRange 30).drop 7
def s : Sys (BTy τ0) where
  L := 2
  Base := fun _ w => w = true
  Mrg := fun _ _ _ => True
  Bad := fun td _ => td = true
  J := fun _ _ _ _ => ()
  le := fun _ _ _ => True
  P := fun _ y => {n | n = 2 ∨ (n = 1 ∧ y = false)}
  c1 := ()
  sk0 := ()
  Dec := fun _ _ c => dec c
  Enc := fun _ f c => c = ((f ⟨true, fun _ => ()⟩).a, (f ⟨true, fun _ => ()⟩).rho.2) :: (f ⟨true, fun _ => ()⟩).d
  fits := fun r d => 1 ≤ r ∧ List.length d + r ≤ 3
  cut := fun r d => List.take (3 - r) d
  opens := fun _ _ _ _ => True
  opensD := fun _ g e _ => e = tb g
  zc := []
  zroot := ()
  zpa := fun _ => ()
  zero := dec []
  V := fun _ _ _ pi => pi = true
  pu := fun e => e.2.1
  pv := fun e => e.2.2
  z := (7 : P30)
  obeys := fun k dg y rho e a b c => ob0 k.td dg y (rho.2 == 2) a b c e.1
  Wir := tb
  Wpa := fun _ => ()
  dg := true
  U0 := ([0, 1, 2] : List P30)
  U2 := U2
  hd := fun a => ⟨a (0 : P30), a (1 : P30), fun _ => (), a (2 : P30)⟩
  pi := fun a => a (3 : P30)
  aux := fun a => ⟨a (10 : P30), nu0, a (11 : P30)⟩
  wire2 := fun k y a x rho => evF (inp k.td y a x.isR x.w0 (rho.2 == 2)) 30
  aux0 := ⟨false, nu0, false⟩
def n : Nand s where
  kind := fun e => e.1
  eD := fun d _ => d
  eK := fun k _ => k.td
  eY := fun y _ => y
  eR := fun r _ => r.2 == 2
  ord := fun g => Fin.val g
  o1 := (6 : P30)
  o2 := (29 : P30)
  inp := fun k y a x rho => inp k.td y a x.isR x.w0 (rho.2 == 2)
def k0 : Key (BTy τ0) := ⟨true, fun _ => ()⟩
theorem topo : ∀ g : P30, (tb g).1.gate = true → (tb g).2.1.val < g.val ∧ (tb g).2.2.val < g.val := by decide
theorem evg (a : P30 → Bool) (g : P30) (hg : (tb g).1.gate = true) :
    n.eval a g = !(n.eval a (tb g).2.1 && n.eval a (tb g).2.2) :=
  (Nand.eval.eq_1 n a g).trans (dif_pos ⟨hg, topo g hg⟩)
theorem evF_eq (a : P30 → Bool) : ∀ f (g : P30), g.val < f → evF a f g = n.eval a g := by
  intro f
  induction f with
  | zero => intro g h; omega
  | succ f ih =>
    intro g h
    rw [evF]
    by_cases hg : (tb g).1.gate = true
    · have := topo g hg
      rw [if_pos hg, evg a g hg, ih _ (by omega), ih _ (by omega)]
    · rw [if_neg hg]
      exact (Nand.eval_in (n := n) (g := g) (Bool.eq_false_iff.2 hg)).symm
def clBadBits (be y' r td y x w : Bool) : Bool :=
  td && ((be && w) || (!be && ((x && !y' && y) || (!x && y' && !y && r))))
theorem ev29 (a : P30 → Bool) : n.eval a (29 : P30) = clBadBits (a 0) (a 1) (a 7) (a 8) (a 9) (a 10) (a 11) := by
  have e12 : n.eval a (12 : P30) = !(n.eval a (0 : P30) && n.eval a (0 : P30)) := evg a 12 rfl
  have e13 : n.eval a (13 : P30) = !(n.eval a (1 : P30) && n.eval a (1 : P30)) := evg a 13 rfl
  have e14 : n.eval a (14 : P30) = !(n.eval a (9 : P30) && n.eval a (9 : P30)) := evg a 14 rfl
  have e15 : n.eval a (15 : P30) = !(n.eval a (10 : P30) && n.eval a (10 : P30)) := evg a 15 rfl
  have e16 : n.eval a (16 : P30) = !(n.eval a (0 : P30) && n.eval a (11 : P30)) := evg a 16 rfl
  have e17 : n.eval a (17 : P30) = !(n.eval a (10 : P30) && n.eval a (13 : P30)) := evg a 17 rfl
  have e18 : n.eval a (18 : P30) = !(n.eval a (17 : P30) && n.eval a (17 : P30)) := evg a 18 rfl
  have e19 : n.eval a (19 : P30) = !(n.eval a (18 : P30) && n.eval a (9 : P30)) := evg a 19 rfl
  have e20 : n.eval a (20 : P30) = !(n.eval a (15 : P30) && n.eval a (1 : P30)) := evg a 20 rfl
  have e21 : n.eval a (21 : P30) = !(n.eval a (20 : P30) && n.eval a (20 : P30)) := evg a 21 rfl
  have e22 : n.eval a (22 : P30) = !(n.eval a (14 : P30) && n.eval a (7 : P30)) := evg a 22 rfl
  have e23 : n.eval a (23 : P30) = !(n.eval a (22 : P30) && n.eval a (22 : P30)) := evg a 23 rfl
  have e24 : n.eval a (24 : P30) = !(n.eval a (21 : P30) && n.eval a (23 : P30)) := evg a 24 rfl
  have e25 : n.eval a (25 : P30) = !(n.eval a (19 : P30) && n.eval a (24 : P30)) := evg a 25 rfl
  have e26 : n.eval a (26 : P30) = !(n.eval a (12 : P30) && n.eval a (25 : P30)) := evg a 26 rfl
  have e27 : n.eval a (27 : P30) = !(n.eval a (16 : P30) && n.eval a (26 : P30)) := evg a 27 rfl
  have e28 : n.eval a (28 : P30) = !(n.eval a (8 : P30) && n.eval a (27 : P30)) := evg a 28 rfl
  have e29 : n.eval a (29 : P30) = !(n.eval a (28 : P30) && n.eval a (28 : P30)) := evg a 29 rfl
  have e0 : n.eval a (0 : P30) = a 0 := Nand.eval_in rfl
  have e1 : n.eval a (1 : P30) = a 1 := Nand.eval_in rfl
  have e7 : n.eval a (7 : P30) = a 7 := Nand.eval_in rfl
  have e8 : n.eval a (8 : P30) = a 8 := Nand.eval_in rfl
  have e9 : n.eval a (9 : P30) = a 9 := Nand.eval_in rfl
  have e10 : n.eval a (10 : P30) = a 10 := Nand.eval_in rfl
  have e11 : n.eval a (11 : P30) = a 11 := Nand.eval_in rfl
  rw [e29, e28, e27, e26, e25, e24, e23, e22, e21, e20, e19, e18, e17, e16, e15, e14, e13, e12, e0, e1, e7, e8, e9, e10, e11]
  generalize a 0 = x0, a 1 = x1, a 7 = x7, a 8 = x8, a 9 = x9, a 10 = x10, a 11 = x11
  revert x0 x1 x7 x8 x9 x10 x11
  decide
theorem ev6 (a : P30 → Bool) : n.eval a (6 : P30) = (a 0 || a 3) := by
  rw [← evF_eq a 7 6 (by decide)]
  show (!((!(a 0 && a 0)) && (!(a 3 && a 3)))) = _
  cases a 0 <;> cases a 3 <;> rfl
theorem rk_eq (td y : Bool) : s.rk td y = if y = true then 2 else 1 := by
  apply le_antisymm
  · cases y
    · exact Nat.sInf_le (Or.inr ⟨rfl, rfl⟩)
    · exact Nat.sInf_le (Or.inl rfl)
  · have : s.rk td y ∈ s.P td y := Nat.sInf_mem ⟨2, Or.inl rfl⟩
    rcases this with h | ⟨h, hy⟩
    · rw [h]; split <;> omega
    · rw [h, show y = false from hy]; simp
theorem viol0 (k : Key (BTy τ0)) (dg y : Bool) (h) : s.Viol k dg y h nu0 := by
  refine ⟨rfl, fun j => ⟨?_, trivial⟩, fun hc => ?_⟩
  · show 1 ≤ s.rk k.td y ∧ 0 + s.rk k.td y ≤ 3
    rw [rk_eq]; split <;> omega
  · have : (false : Bool) = true := hc.1.2
    cases this
theorem sub_iff (td y' y : Bool) : s.P td y' ⊆ s.P td y \ {s.rk td y} ↔ y' = true ∧ y = false := by
  rw [rk_eq]
  constructor
  · intro h
    have h2 := (h (show 2 ∈ s.P td y' from Or.inl rfl)).2
    have hy : y = false := by cases y <;> simp_all
    subst hy
    cases y'
    · exact absurd (h (show 1 ∈ s.P td false from Or.inr ⟨rfl, rfl⟩)).2 (by simp)
    · exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩ m (h | ⟨_, h⟩)
    · exact ⟨Or.inl h, by simp [h]⟩
    · cases h
theorem clBad_F (k : Key (BTy τ0)) (y be y' dg x w : Bool) (nu) (r : ℕ) :
    (s.ClBad k y ⟨be, y', fun _ => (), dg⟩ ⟨x, nu, w⟩ ((), r) → clBadBits be y' (r == 2) k.td y x w = true) ∧
    (clBadBits be y' (r == 2) k.td y x w = true → s.ClBad k y ⟨be, y', fun _ => (), dg⟩ ⟨x, nu0, w⟩ ((), r)) := by
  obtain ⟨td, S⟩ := k
  constructor
  · rintro ⟨hb, ⟨h1, h2, -⟩ | ⟨h1, h2, h3, -⟩ | ⟨h1, h2, -, h4, h5⟩⟩
    · obtain rfl : td = true := hb
      obtain rfl : be = true := h1
      obtain rfl : w = true := h2
      simp [clBadBits]
    · obtain rfl : td = true := hb
      obtain rfl : be = false := h1
      obtain rfl : x = true := h2
      have h3' : s.rk true y' < s.rk true y := h3
      rw [rk_eq, rk_eq] at h3'
      cases y <;> cases y' <;> simp_all [clBadBits]
    · obtain rfl : td = true := hb
      obtain rfl : be = false := h1
      obtain rfl : x = false := h2
      obtain ⟨rfl, rfl⟩ := (sub_iff true y' y).1 h4
      have h6 : r = s.rk true true := congrArg Prod.snd h5
      rw [rk_eq] at h6
      simp [clBadBits, h6]
  · intro h
    have h' : clBadBits be y' (r == 2) td y x w = true := h
    simp only [clBadBits, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq] at h'
    obtain ⟨ht, ⟨h1, h2⟩ | ⟨h1, ⟨⟨h2, h3⟩, h4⟩ | ⟨⟨⟨h2, h3⟩, h4⟩, h5⟩⟩⟩ := h'
    · exact ⟨ht, Or.inl ⟨h1, h2, trivial⟩⟩
    · refine ⟨ht, Or.inr (Or.inl ⟨h1, h2, ?_, viol0 _ _ _ _⟩)⟩
      show s.rk td y' < s.rk td y
      rw [rk_eq, rk_eq, h3, h4]; simp
    · refine ⟨ht, Or.inr (Or.inr ⟨h1, h2, trivial, (sub_iff td y' y).2 ⟨h3, h4⟩, ?_⟩)⟩
      show ((), r) = ((), s.rk td y')
      rw [rk_eq, h3, h5]; simp
theorem ok : n.OK k0 where
  obeys_iff := fun k1 dg y rho g a b c => by
    have : ∀ (g : P30) v, (tb g).1 ≠ .const v := by decide
    have := this g
    show ob0 _ _ _ _ _ _ _ (tb g).1 ↔ n.ob _ _ _ _ _ _ _ (tb g).1
    revert this
    cases (tb g).1 <;> intro h <;> first | exact Iff.rfl | exact absurd rfl (h _)
  topo := topo
  reads1 := by show ∀ g : P30, g ∉ U2 → (tb g).2.1 ∉ U2 ∧ (tb g).2.2 ∉ U2; decide
  reads2 := by
    show ∀ g ∈ ([0, 1, 2] : List P30) ++ U2, (tb g).2.1 ∈ ([0, 1, 2] : List P30) ++ U2 ∧
      (tb g).2.2 ∈ ([0, 1, 2] : List P30) ++ U2
    decide
  pub1 := by show ∀ g : P30, g ∉ U2 → (tb g).1.pub = true; decide
  in0 := by show ∀ g ∈ ([0, 1, 2] : List P30), (tb g).1.gate = false; decide
  o1 := by show (6 : P30) ∉ U2 ∧ (tb 6).1 = .out; decide
  o2 := by show (29 : P30) ∈ U2 ∧ (tb 29).1 = .out; decide
  o2_only := by show ∀ g ∈ U2, (tb g).1 = .out → g = (29 : P30); decide
  dg_read := fun a h => h (2 : P30) (by show (2 : P30) ∈ ([0, 1, 2] : List P30); decide) 0 rfl
  comp1 := fun _ _ _ a _ h => by
    have h' := (ev6 a).symm.trans h
    exact Bool.or_eq_true_iff.1 h'
  comp2 := fun i _ y rho a hi h => by
    have h7 : a (7 : P30) = (rho.2 == 2) := hi (7 : P30) (by show (7 : P30) ∈ U2; decide) rfl
    have h8 : a (8 : P30) = true := hi (8 : P30) (by show (8 : P30) ∈ U2; decide) rfl
    have h9 : a (9 : P30) = y := hi (9 : P30) (by show (9 : P30) ∈ U2; decide) rfl
    have h' := (ev29 a).symm.trans h
    rw [h7, h8, h9] at h'
    exact (clBad_F (s.trunc i k0) y _ _ _ _ _ nu0 rho.2).2 h'
  comp2' := fun i _ y rho a x _ h =>
    (ev29 _).trans ((clBad_F (s.trunc i k0) y _ _ _ x.isR x.w0 x.nu rho.2).1 h)
  wire2 := fun _ _ _ _ _ u => evF_eq _ 30 u (Fin.is_lt u)
  inp0 := fun _ _ a _ _ u hu => by
    have hu' : u ∈ ([0, 1, 2] : List P30) := hu
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu'
    rcases hu' with rfl | rfl | rfl <;> rfl
  inp2 := fun k1 y a x rho g hg hk => by
    have : ∀ g ∈ U2, (tb g).1.gate = false → g = 7 ∨ g = 8 ∨ g = 9 ∨ g = 10 ∨ g = (11 : P30) := by decide
    rcases this g hg hk with rfl | rfl | rfl | rfl | rfl <;> first | rfl | trivial
theorem wf : s.WF k0 := Nand.wf
  ⟨fun _ => ⟨2, Or.inl rfl⟩, fun _ m h => by
      show 1 ≤ m ∧ m ≤ 2
      rcases h with h | ⟨h, _⟩ <;> omega,
    fun _ => trivial, fun _ _ _ _ _ => trivial,
    fun r r' d h0 h _ (h2 : 1 ≤ r' ∧ List.length d + r' ≤ 3) => by show 1 ≤ r ∧ List.length d + r ≤ 3; omega,
    fun r d (h : 1 ≤ r ∧ List.length d + r ≤ 3) => List.take_of_length_le (by omega),
    ⟨by decide, le_refl 3⟩, rfl, fun _ => trivial, fun _ => rfl, by show (7 : P30) ∈ U2; decide,
    by show ∀ u ∈ ([0, 1, 2] : List P30), u ∉ U2; decide⟩ ok
/-- as on the page, no cell fits rank 0 -/
theorem rank_zero (d) : ¬ s.fits 0 d := fun h => absurd h.1 (by decide)
theorem e1 : s.DecCorrect k0 := fun i f c _ _ h _ => by
  have h' : c = ((f k0).a, (f k0).rho.2) :: (f k0).d := h
  rw [h']
  rfl
/-- the table does not refuse everything: the run on a base, or on an accepted proof, obeys the rules of U1 -/
theorem accepts (a : P30 → Bool) (h2 : a 2 = true) (h : a 0 = true ∨ a 3 = true) (y rho) :
    ∀ g, g ∉ s.U2 → s.Rule k0 y rho (n.eval a) g :=
  Nand.run1 ok (by show ∀ g : P30, g ∉ U2 → (tb g).1 = .out → g = 6; decide)
    (fun g hg hk => by
      have : ∀ g : P30, g ∉ U2 → (tb g).1.gate = false → g = 0 ∨ g = 1 ∨ g = 2 ∨ g = 3 := by decide
      rcases this g hg hk with rfl | rfl | rfl | rfl <;> first | exact h2 | trivial)
    ((ev6 a).trans (Bool.or_eq_true_iff.2 h))
/-- an entry outside the table, the constant 0 with the flag out set, is obeyed by no bits, while every kind is obeyed
by some: Nand.OK asks nothing of such entries -/
theorem off_table (k dg y rho) : (∀ a b c, ¬ s.obeys k dg y rho (.const false, (0 : P30), (0 : P30)) a b c) ∧
    ∀ kd, ∃ a b c, n.ob k dg y rho a b c kd :=
  ⟨fun _ _ _ h => Bool.false_ne_true (h.1.symm.trans h.2), fun kd => by
    cases kd
    exacts [⟨true, true, true, trivial⟩, ⟨_, true, true, rfl⟩, ⟨true, false, false, rfl⟩,
      ⟨true, false, false, rfl, rfl⟩, ⟨_, true, true, rfl⟩, ⟨_, true, true, rfl⟩, ⟨_, true, true, rfl⟩,
      ⟨_, true, true, rfl⟩]⟩
/-- types B, R and N each make ClBad true -/
theorem types : s.ClBad k0 false ⟨true, false, fun _ => (), true⟩ ⟨false, nu0, true⟩ ((), 3) ∧
    s.ClBad k0 true ⟨false, false, fun _ => (), true⟩ ⟨true, nu0, false⟩ ((), 3) ∧
    s.ClBad k0 false ⟨false, true, fun _ => (), true⟩ ⟨false, nu0, false⟩ ((), 2) :=
  ⟨(clBad_F k0 _ _ _ _ _ _ nu0 3).2 rfl, (clBad_F k0 _ _ _ _ _ _ nu0 3).2 rfl, (clBad_F k0 _ _ _ _ _ _ nu0 2).2 rfl⟩
end NegativeCases

namespace DeterministicCore
variable {τ : Ty}
/-! ### probability wrapper -/
structure SubP (Ω : Type) where
  m : Set Ω → ℝ
  mono : ∀ {A B}, A ⊆ B → m A ≤ m B
  union : ∀ A B, m (A ∪ B) ≤ m A + m B
  empty : m ∅ = 0

noncomputable def SubP.ofMeasure {Ω : Type} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    [MeasureTheory.IsFiniteMeasure μ] : SubP Ω :=
  { m := μ.real
    mono := fun h => MeasureTheory.measureReal_mono h
    union := fun A B => MeasureTheory.measureReal_union_le A B
    empty := MeasureTheory.measureReal_empty }

theorem SubP.list_le {Ω ι : Type} (μ : SubP Ω) (A : ι → Set Ω) (e : ℝ) (l : List ι)
    (h : ∀ g, μ.m (A g) ≤ e) : μ.m {ω | ∃ g ∈ l, ω ∈ A g} ≤ l.length * e := by
  induction l with
  | nil => simp [μ.empty]
  | cons a t ih =>
    have h1 : {ω | ∃ g ∈ a :: t, ω ∈ A g} ⊆ A a ∪ {ω | ∃ g ∈ t, ω ∈ A g} := by
      rintro ω ⟨g, hg, hω⟩
      rcases List.mem_cons.1 hg with rfl | hg
      · exact Or.inl hω
      · exact Or.inr ⟨g, hg, hω⟩
    have h2 := μ.mono h1
    have h3 := μ.union (A a) {ω | ∃ g ∈ t, ω ∈ A g}
    have h4 := h a
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
    linarith

/-- a run: crs (hence V, dg*), secrets, B's output (tau,nu), "an accepted pi_B is produced", and the
witness extracted by the BARG trapdoor bound at g -/
structure Game (τ : Ty) (Ω : Type) where
  s : Ω → Sys τ
  k : Ω → Key τ
  y : Ω → τ.Y
  h : Ω → ℕ → τ.Root
  pi : Ω → τ.Pi
  nu : Ω → Nu τ
  zok : Ω → Prop
  wit : τ.Pos → Ω → Wit τ
  /-- the extracted witness satisfies instance g (C or CC below) -/
  sat : τ.Pos → Ω → Prop
  μ0 : SubP Ω
  μ : τ.Pos → SubP Ω
def Game.Brk {Ω : Type} (Γ : Game τ Ω) : Set Ω :=
  {ω | (Γ.s ω).Break (Γ.k ω) (Γ.y ω) (Γ.h ω) (Γ.pi ω) (Γ.nu ω)}
/-- Win_g does not read the BARG trapdoor (no wit) -/
def Game.Win {Ω : Type} (Γ : Game τ Ω) (g : τ.Pos) : Set Ω :=
  {ω | ω ∈ Γ.Brk ∧ (Γ.nu ω).g = g ∧ Γ.zok ω}
abbrev CollT (τ : Ty) := Sys τ → Key τ → τ.Y → (ℕ → τ.Root) → τ.Pos → Wit τ → Nu τ → Prop
abbrev ClosT (τ : Ty) := Sys τ → Key τ → τ.Y → Wit τ → Prop
structure Game.Crypto {Ω : Type} (Γ : Game τ Ω) (Coll : CollT τ) (Clos : ClosT τ)
    (eZ eI eE eH eC : ℝ) : Prop where
  hZ : Γ.μ0.m {ω | (Γ.s ω).V (Γ.s ω).dg (Γ.y ω) (Γ.h ω) (Γ.pi ω) ∧ ¬ Γ.zok ω} ≤ eZ
  hI : ∀ g, Γ.μ0.m (Γ.Win g) ≤ (Γ.μ g).m (Γ.Win g) + eI
  hE : ∀ g, (Γ.μ g).m {ω | Γ.zok ω ∧ ¬ Γ.sat g ω} ≤ eE
  hH : ∀ g, (Γ.μ g).m {ω | Coll (Γ.s ω) (Γ.k ω) (Γ.y ω) (Γ.h ω) g (Γ.wit g ω) (Γ.nu ω)} ≤ eH
  hC : ∀ g, (Γ.μ g).m {ω | Clos (Γ.s ω) (Γ.k ω) (Γ.y ω) (Γ.wit g ω)} ≤ eC
def Game.Local {Ω : Type} (Γ : Game τ Ω) (Coll : CollT τ) (Clos : ClosT τ) : Prop :=
  ∀ ω g, Γ.sat g ω → ω ∈ Γ.Brk → (Γ.nu ω).g = g →
    Coll (Γ.s ω) (Γ.k ω) (Γ.y ω) (Γ.h ω) g (Γ.wit g ω) (Γ.nu ω) ∨ Clos (Γ.s ω) (Γ.k ω) (Γ.y ω) (Γ.wit g ω)

theorem break_bound_prob {Ω : Type} [Fintype τ.Pos] (Γ : Game τ Ω) {Coll : CollT τ} {Clos : ClosT τ}
    {eZ eI eE eH eC : ℝ} (hl : Γ.Local Coll Clos)
    (hc : Γ.Crypto Coll Clos eZ eI eE eH eC) :
    Γ.μ0.m Γ.Brk ≤ eZ + Fintype.card τ.Pos * (eI + eE + eH + eC) := by
  have hw : ∀ g, Γ.μ0.m (Γ.Win g) ≤ eI + eE + eH + eC := by
    intro g
    have h1 : Γ.Win g ⊆ {ω | Γ.zok ω ∧ ¬ Γ.sat g ω} ∪
        ({ω | Coll (Γ.s ω) (Γ.k ω) (Γ.y ω) (Γ.h ω) g (Γ.wit g ω) (Γ.nu ω)} ∪
         {ω | Clos (Γ.s ω) (Γ.k ω) (Γ.y ω) (Γ.wit g ω)}) := by
      rintro ω ⟨hb, hg, hz⟩
      by_cases hC : Γ.sat g ω
      · exact Or.inr (hl ω g hC hb hg)
      · exact Or.inl ⟨hz, hC⟩
    have h2 := le_trans ((Γ.μ g).mono h1) ((Γ.μ g).union _ _)
    have h3 := (Γ.μ g).union
      {ω | Coll (Γ.s ω) (Γ.k ω) (Γ.y ω) (Γ.h ω) g (Γ.wit g ω) (Γ.nu ω)}
      {ω | Clos (Γ.s ω) (Γ.k ω) (Γ.y ω) (Γ.wit g ω)}
    have := hc.hI g; have := hc.hE g; have := hc.hH g; have := hc.hC g
    linarith
  have h1 : Γ.Brk ⊆ {ω | (Γ.s ω).V (Γ.s ω).dg (Γ.y ω) (Γ.h ω) (Γ.pi ω) ∧ ¬ Γ.zok ω} ∪
      {ω | ∃ g ∈ (Finset.univ : Finset τ.Pos).toList, ω ∈ Γ.Win g} := by
    intro ω hb
    by_cases hz : Γ.zok ω
    · exact Or.inr ⟨_, by simp, hb, rfl, hz⟩
    · exact Or.inl ⟨hb.1, hz⟩
  have h2 := le_trans (Γ.μ0.mono h1) (Γ.μ0.union _ _)
  have h3 := Γ.μ0.list_le Γ.Win _ (Finset.univ : Finset τ.Pos).toList hw
  have h4 := hc.hZ
  simp only [Finset.length_toList, Finset.card_univ] at h3
  linarith

/-- extraction: A outputs (yA,hA,piA) with opened cells XA; B (the player of Γ) runs Ext and outputs its break -/
theorem extraction_bound_prob {Ω : Type} [Fintype τ.Pos] (Γ : Game τ Ω) {Coll : CollT τ} {Clos : ClosT τ}
    {eZ eI eE eH eC : ℝ} (hl : Γ.Local Coll Clos)
    (hc : Γ.Crypto Coll Clos eZ eI eE eH eC)
    (yA : Ω → τ.Y) (hA : Ω → ℕ → τ.Root) (piA : Ω → τ.Pi) (XA : Ω → Arr τ)
    (hext : ∀ ω, (Γ.s ω).Held (Γ.k ω) (yA ω) (hA ω) (piA ω) (XA ω) →
      (Γ.s ω).ResOK (Γ.k ω) (yA ω) ((Γ.s ω).ext (Γ.k ω) (Γ.s ω).L (yA ω) (hA ω) (piA ω) (XA ω)))
    (hB : ∀ ω y h pi nu, (Γ.s ω).ext (Γ.k ω) (Γ.s ω).L (yA ω) (hA ω) (piA ω) (XA ω) = .brk y h pi nu →
      Γ.y ω = y ∧ Γ.h ω = h ∧ Γ.pi ω = pi ∧ Γ.nu ω = nu) :
    Γ.μ0.m {ω | (Γ.s ω).Held (Γ.k ω) (yA ω) (hA ω) (piA ω) (XA ω) ∧ ¬ ∃ y0 w0,
      (Γ.s ω).ext (Γ.k ω) (Γ.s ω).L (yA ω) (hA ω) (piA ω) (XA ω) = .base y0 w0 ∧
      (Γ.s ω).Base y0 w0 ∧ (Γ.s ω).Bad (Γ.k ω).td y0 ∧ (Γ.s ω).le (Γ.k ω).td y0 (yA ω)}
      ≤ eZ + Fintype.card τ.Pos * (eI + eE + eH + eC) := by
  refine le_trans (Γ.μ0.mono ?_) (break_bound_prob Γ hl hc)
  rintro ω ⟨hH, hn⟩
  have h1 := hext ω hH
  cases he : (Γ.s ω).ext (Γ.k ω) (Γ.s ω).L (yA ω) (hA ω) (piA ω) (XA ω) with
  | base y0 w0 => rw [he] at h1; exact absurd ⟨y0, w0, he, h1⟩ hn
  | brk y h pi nu =>
    rw [he] at h1
    obtain ⟨a, b, c, d⟩ := hB ω y h pi nu he
    show (Γ.s ω).Break (Γ.k ω) (Γ.y ω) (Γ.h ω) (Γ.pi ω) (Γ.nu ω)
    rw [a, b, c, d]; exact h1
  | fail => rw [he] at h1; exact h1.elim

/-! ### the tree N_m (ev a = inner node of height a+1; addresses are bit lists, lowest bit first) -/
def foldC {α : Type} (ev : ℕ → α → α → α) : ℕ → List (Bool × α) → α → α
  | _, [], x => x
  | a, (b, c) :: t, x => foldC ev (a + 1) t (if b then ev a c x else ev a x c)
def tree {α : Type} (ev : ℕ → α → α → α) : ℕ → ℕ → (List Bool → α) → α
  | 0, _, lf => lf []
  | d + 1, a, lf => tree ev d (a + 1) (fun p => ev a (lf (false :: p)) (lf (true :: p)))
def sibs {α : Type} (ev : ℕ → α → α → α) : List Bool → ℕ → (List Bool → α) → List (Bool × α)
  | [], _, _ => []
  | b :: p, a, lf => (b, lf ((!b) :: p)) ::
      sibs ev p (a + 1) (fun q => ev a (lf (false :: q)) (lf (true :: q)))
theorem fold_sibs {α : Type} (ev : ℕ → α → α → α) (p : List Bool) : ∀ a lf,
    foldC ev a (sibs ev p a lf) (lf p) = tree ev p.length a lf := by
  induction p with
  | nil => intro a lf; rfl
  | cons b p ih =>
    intro a lf
    have := ih (a + 1) (fun q => ev a (lf (false :: q)) (lf (true :: q)))
    cases b <;> exact this
theorem sibs_addr {α : Type} (ev : ℕ → α → α → α) (p : List Bool) : ∀ a lf,
    (sibs ev p a lf).map Prod.fst = p := by
  induction p with
  | nil => intro a lf; rfl
  | cons b p ih => intro a lf; simp [sibs, ih]
def decL {α β : Type} (dec : ℕ → α → β) : ℕ → List (Bool × α) → List (Bool × β)
  | _, [] => []
  | a, (b, c) :: t => (b, dec a c) :: decL dec (a + 1) t
theorem dec_foldC {α β : Type} (ev : ℕ → α → α → α) (dec : ℕ → α → β) (Vi : β → Prop) (n : ℕ)
    (h : ∀ a l r, a < n → dec (a + 1) (ev a l r) = node Vi (dec a l) (dec a r))
    (l : List (Bool × α)) : ∀ a x, a + l.length = n →
    dec n (foldC ev a l x) = fold Vi (decL dec a l) (dec a x) := by
  induction l with
  | nil => intro a x ha; simp at ha; subst ha; rfl
  | cons c t ih =>
    intro a x ha
    obtain ⟨b, c⟩ := c
    simp only [List.length_cons] at ha
    simp only [foldC, decL, fold]
    rw [ih (a + 1) _ (by omega)]
    cases b <;> simp [h a _ _ (by omega)]

/-! ### locality -/
structure Loc (s : Sys τ) : Prop where
  hd : ∀ a b, (∀ u ∈ s.U0, a u = b u) → s.hd a = s.hd b
  aux : ∀ a b, (∀ u ∈ s.U2, a u = b u) → s.aux a = s.aux b
  wire2 : ∀ k y a b x rho, (∀ u ∈ s.U0, a u = b u) → s.wire2 k y a x rho = s.wire2 k y b x rho
  z_mem : s.z ∈ s.U2
  U0_U1 : ∀ u ∈ s.U0, u ∉ s.U2
abbrev St (τ : Ty) := Arr τ × τ.Y × (ℕ → τ.Root)
noncomputable def step (s : Sys τ) (k : Key τ) (σ : St τ) : St τ :=
  (s.decA k (s.rk k.td σ.2.1) σ.1, (s.hd (bits (s.decA k (s.rk k.td σ.2.1) σ.1))).y,
    (s.hd (bits (s.decA k (s.rk k.td σ.2.1) σ.1))).h)
def Ag (S : τ.Pos → Prop) (X X' : Arr τ) : Prop := ∀ u, S u → X u = X' u
/-- agreement on S, wire bits on U2 excepted (W_j is unused on U2) -/
def Agw (s : Sys τ) (S : τ.Pos → Prop) (X X' : Arr τ) : Prop := ∀ u, S u →
  (u ∉ s.U2 → (X u).a = (X' u).a) ∧ (X u).rho = (X' u).rho ∧ (X u).pa = (X' u).pa ∧ (X u).d = (X' u).d
theorem Ag.w {S : τ.Pos → Prop} {X X' : Arr τ} (h : Ag S X X') (s : Sys τ) : Agw s S X X' :=
  fun u hu => by rw [h u hu]; exact ⟨fun _ => rfl, rfl, rfl, rfl⟩
theorem Agw.dec {s : Sys τ} {S : τ.Pos → Prop} {X X' : Arr τ} (h : Agw s S X X') (k : Key τ) (r : ℕ) :
    Ag S (s.decA k r X) (s.decA k r X') := fun u hu => by simp only [Sys.decA, (h u hu).2.2.2]
theorem Ag.bits {S : τ.Pos → Prop} {X X' : Arr τ} (h : Ag S X X') {l : List τ.Pos}
    (hl : ∀ u ∈ l, S u) : ∀ u ∈ l, bits X u = bits X' u := fun u hu => by
  simp only [RankedRecords.RankedCompiler.bits, h u (hl u hu)]
theorem stage_local {s : Sys τ} (hL : Loc s) (k : Key τ) {S : τ.Pos → Prop} (h0 : ∀ u ∈ s.U0, S u)
    (n : ℕ) : ∀ σ σ' : St τ, Agw s S σ.1 σ'.1 → σ.2 = σ'.2 →
    Agw s S ((step s k)^[n] σ).1 ((step s k)^[n] σ').1 ∧ ((step s k)^[n] σ).2 = ((step s k)^[n] σ').2 := by
  induction n with
  | zero => intro σ σ' a b; exact ⟨a, b⟩
  | succ n ih =>
    intro σ σ' a b
    simp only [Function.iterate_succ_apply]
    apply ih
    · simp only [step, b]; exact (a.dec k _).w s
    · simp only [step, b, hL.hd _ _ ((a.dec k _).bits h0)]
theorem bit_local {s : Sys τ} (hL : Loc s) (k : Key τ) (y : τ.Y) {a b : τ.Pos → τ.A} (x : Aux τ)
    (rho : τ.Root × ℕ) {u : τ.Pos} (h0 : ∀ v ∈ s.U0, a v = b v) (hu : u ∉ s.U2 → a u = b u) :
    s.bit k y a x rho u = s.bit k y b x rho u := by
  unfold Sys.bit
  by_cases h : u ∈ s.U2
  · simp only [h, ite_true, hL.wire2 k y a b x rho h0]
  · simp only [h, ite_false, hu h]
/-- out^i_u depends only on the array on {u} u U0 u U2 and on the values nu_m -/
theorem out_local {s : Sys τ} (hL : Loc s) (k : Key τ) (i : ℕ) (y0 : τ.Y) {S : τ.Pos → Prop}
    (h0 : ∀ u ∈ s.U0, S u) (h2 : ∀ u ∈ s.U2, S u) {u : τ.Pos} (hu : S u)
    (N N' : ℕ → Arr τ → τ.Y → (ℕ → τ.Root) → Nu τ) (f : ℕ) : ∀ m X X' y h, Agw s S X X' →
    (∀ n, n < f → N (m + n) ((step s k)^[n] (X, y, h)).1 ((step s k)^[n] (X, y, h)).2.1
        ((step s k)^[n] (X, y, h)).2.2 = N' (m + n) ((step s k)^[n] (X', y, h)).1
        ((step s k)^[n] (X', y, h)).2.1 ((step s k)^[n] (X', y, h)).2.2) →
    s.outOf k i y0 (s.unroll k i N f m X y h) u = s.outOf k i y0 (s.unroll k i N' f m X' y h) u := by
  induction f with
  | zero => intro m X X' y h _ _; rfl
  | succ f ih =>
    intro m X X' y h a hN
    have e0 : N m X y h = N' m X' y h := hN 0 (by omega)
    have ad := a.dec k (s.rk k.td y)
    have e1 := hL.hd _ _ (ad.bits h0)
    have e2 := hL.aux _ _ (ad.bits h2)
    have eb : ∀ {Z Z' : Arr τ}, Agw s S Z Z' → ∀ x rho,
        s.bit k y0 (bits Z) x rho u = s.bit k y0 (bits Z') x rho u := fun hz x rho =>
      bit_local hL k y0 x rho (fun v hv => (hz v (h0 v hv)).1 (hL.U0_U1 v hv)) (hz u hu).1
    simp only [Sys.unroll, ← e0, ← e1, ← e2]
    split_ifs
    · simp only [Sys.outOf, (a u hu).2.1, (a u hu).2.2.1, (a u hu).2.2.2,
        (a _ (h2 _ hL.z_mem)).2.1, eb a]
    · simp only [Sys.outOf, Sys.flat, eb a]
    · simp only [Sys.outOf, Sys.flat, eb (ad.w s), e2]
    · apply ih _ _ _ _ _ (ad.w s)
      intro n hn
      have := hN (n + 1) (by omega)
      simp only [Function.iterate_succ_apply, step, ← e1] at this
      rw [show m + 1 + n = m + (n + 1) by omega]
      exact this
/-- the leaf N_m[g] depends only on the entries on G(g) and the cells they read -/
theorem leaf_local (s : Sys τ) (k : Key τ) {tb tb' : τ.Pos → τ.E} {tp tp' : τ.Pos → τ.DPath}
    (g : τ.Pos) {X X' : Arr τ} (y : τ.Y) {S : τ.Pos → Prop} (a : Agw s S X X')
    (he : ∀ g' ∈ s.G g, tb g' = tb' g' ∧ tp g' = tp' g' ∧ ∀ j, S (s.pp g' (tb' g') j)) :
    s.leaf k tb tp g X y = s.leaf k tb' tp' g X' y := by
  have hc : ∀ g' ∈ s.G g, decide (¬ s.ConAt k tb X y g') = decide (¬ s.ConAt k tb' X' y g') := by
    intro g' hg
    obtain ⟨e1, _, e3⟩ := he g' hg
    have : s.ConAt k tb X y g' = s.ConAt k tb' X' y g' := by
      simp only [Sys.ConAt, e1, fun j => a.dec k (s.rk k.td y) _ (e3 j)]
    simp only [this]
  have hf : ∀ (l : List τ.Pos) (p q : τ.Pos → Bool), (∀ x ∈ l, p x = q x) → l.find? p = l.find? q := by
    intro l p q h
    induction l with
    | nil => rfl
    | cons x t ih =>
      simp only [List.find?, h x (by simp), ih (fun z hz => h z (by simp [hz]))]
  unfold Sys.leaf
  rw [hf _ _ _ hc]
  cases hfind : (s.G g).find? (fun g' => decide (¬ s.ConAt k tb' X' y g')) with
  | none => rfl
  | some g' =>
    obtain ⟨e1, e2, e3⟩ := he g' (List.mem_of_find?_eq_some hfind)
    simp only [Sys.mkNu, e1, e2, fun j => (a _ (e3 j)).2.2.1, fun j => (a _ (e3 j)).2.2.2]

/-! ### C with ciphertext siblings: Ev is an arbitrary function of the circuit's constants -/
/-- the constants a circuit holds: arrays on S, table entries on SE; W_j is dropped on U2 -/
noncomputable def res (s : Sys τ) (S SE : τ.Pos → Prop) (t : Wit τ) : Wit τ :=
  { b := t.b, w := t.w, ys := t.ys, hs := t.hs
    tb := fun u => if SE u then t.tb u else s.aux0.nu.e
    tp := fun u => if SE u then t.tp u else s.aux0.nu.pe
    Wj := fun j u => if S u ∧ u ∉ s.U2 then t.Wj j u else s.zero.a
    D := fun j r u => if S u then t.D j r u else s.zc
    Dp := fun j r u => if S u then t.Dp j r u else s.zpa u
    sib := fun _ _ => [], oc := fun _ _ => s.zc, op := fun _ u => s.zpa u }
def outSupport (s : Sys τ) (p u : τ.Pos) : Prop := u = p ∨ u ∈ s.U0 ∨ u ∈ s.U2
structure Ev (τ : Ty) where
  NC : Type
  Lk : Type
  Coin : Type
  del : ℕ
  addr : τ.Pos → List Bool
  pos : List Bool → τ.Pos
  /-- slot i, stage m, leaf g, outer y, constants -/
  leaf : ℕ → ℕ → τ.Pos → τ.Y → Wit τ → NC
  /-- slot i, stage m, outer y, constants, height, children -/
  node : ℕ → ℕ → τ.Y → Wit τ → ℕ → NC → NC → NC
  /-- slot i, position p, outer y, constants, roots N_m, coins -/
  out : ℕ → τ.Pos → τ.Y → Wit τ → (ℕ → NC) → Coin → τ.Cell
  /-- total decryption of an intermediate cell of slot i, stage m, height a -/
  dec : Lk → ℕ → ℕ → ℕ → NC → Nu τ
noncomputable def Ev.lf (ε : Ev τ) (s : Sys τ) (y : τ.Y) (t : Wit τ) (i m : ℕ) (g : τ.Pos) : ε.NC :=
  ε.leaf i m g y (res s (s.Q g (t.tb g)) (· ∈ s.G g) t)
noncomputable def Ev.nd (ε : Ev τ) (s : Sys τ) (y : τ.Y) (t : Wit τ) (i m : ℕ) :=
  ε.node i m y (res s (· ∈ s.U0) (fun _ => False) t)
/-- C[dg,y,h](g;wit) in ciphertext form: no key occurs -/
structure CC (s : Sys τ) (ε : Ev τ) (y : τ.Y) (h : ℕ → τ.Root) (g : τ.Pos) (t : Wit τ)
    (sc : ℕ → ℕ → List (Bool × ε.NC)) (co : ℕ → τ.Pos → ε.Coin) : Prop where
  base : t.b = true → s.Base y t.w ∧ t.ys s.c1 = y
  mrg : t.b = false → s.Mrg y t.ys t.w
  ent : ∀ g' ∈ s.G g, s.opensD s.dg g' (t.tb g') (t.tp g')
  cells : t.b = false → ∀ j r u, 1 ≤ r → r ≤ s.L → s.Q g (t.tb g) u →
    s.fits r (t.D j r u) ∧ s.opens (t.hs j r) u (t.D j r u) (t.Dp j r u)
  b0 : ∀ j, s.hd (t.Wj j) = ⟨t.b, t.ys j, t.hs j, s.dg⟩
  b1 : g ∉ s.U2 → ∀ j, ∃ k1 y1 r1, s.obeys k1 s.dg y1 r1 (t.tb g) (t.Wj j g)
    (t.Wj j (s.pu (t.tb g))) (t.Wj j (s.pv (t.tb g)))
  addr : ∀ i m, 1 ≤ i → i ≤ s.L → m < i → (sc i m).map Prod.fst = ε.addr g
  c : ∀ i j, 1 ≤ i → i ≤ s.L →
    s.opens (h i) (s.pp g (t.tb g) j) (t.oc i (s.pp g (t.tb g) j)) (t.op i (s.pp g (t.tb g) j)) ∧
    t.oc i (s.pp g (t.tb g) j) = ε.out i (s.pp g (t.tb g) j) y
      (res s (outSupport s (s.pp g (t.tb g) j)) (fun _ => False) t)
      (fun m => foldC (ε.nd s y t i m) 0 (sc i m) (ε.lf s y t i m g)) (co i (s.pp g (t.tb g) j))
/-- global inputs of Prove / Maul: Check-valid children with their tableaux, or a base witness -/
structure Inputs (s : Sys τ) (y : τ.Y) (t : Wit τ) : Prop where
  base : t.b = true → s.Base y t.w ∧ t.ys s.c1 = y
  mrg : t.b = false → s.Mrg y t.ys t.w
  ent : ∀ g, s.opensD s.dg g (t.tb g) (t.tp g)
  cells : t.b = false → ∀ j r u, 1 ≤ r → r ≤ s.L →
    s.fits r (t.D j r u) ∧ s.opens (t.hs j r) u (t.D j r u) (t.Dp j r u)
  b0 : ∀ j, s.hd (t.Wj j) = ⟨t.b, t.ys j, t.hs j, s.dg⟩
  b1 : ∀ g, g ∉ s.U2 → ∀ j, ∃ k1 y1 r1, s.obeys k1 s.dg y1 r1 (t.tb g) (t.Wj j g)
    (t.Wj j (s.pu (t.tb g))) (t.Wj j (s.pv (t.tb g)))
/-- the honest D^i -/
noncomputable def honD (s : Sys τ) (ε : Ev τ) (y : τ.Y) (t : Wit τ) (co : ℕ → τ.Pos → ε.Coin)
    (i : ℕ) (p : τ.Pos) : τ.Cell :=
  ε.out i p y (res s (outSupport s p) (fun _ => False) t)
    (fun m => tree (ε.nd s y t i m) ε.del 0 (fun q => ε.lf s y t i m (ε.pos q))) (co i p)
/-- completeness: for EVERY Ev (no DecCorrect, no key), all T instances hold for h^i = HT(D^i) -/
theorem completeness_all (s : Sys τ) (ε : Ev τ) (HT : (τ.Pos → τ.Cell) → τ.Root)
    (pth : (τ.Pos → τ.Cell) → τ.Pos → τ.Path) (hHT : ∀ D u, s.opens (HT D) u (D u) (pth D u))
    (ha : ∀ g, ε.pos (ε.addr g) = g ∧ (ε.addr g).length = ε.del)
    (y : τ.Y) (t : Wit τ) (hI : Inputs s y t) (co : ℕ → τ.Pos → ε.Coin) (g : τ.Pos) :
    CC s ε y (fun i => HT (honD s ε y t co i)) g
      { t with oc := honD s ε y t co, op := fun i => pth (honD s ε y t co i) }
      (fun i m => sibs (ε.nd s y t i m) (ε.addr g) 0 (fun q => ε.lf s y t i m (ε.pos q))) co := by
  refine ⟨hI.base, hI.mrg, fun g' _ => hI.ent g', fun hb j r u a b _ => hI.cells hb j r u a b,
    hI.b0, hI.b1 g, fun i m _ _ _ => sibs_addr _ _ _ _, fun i j _ _ => ⟨hHT _ _, ?_⟩⟩
  have : ∀ m, tree (ε.nd s y t i m) ε.del 0 (fun q => ε.lf s y t i m (ε.pos q)) =
      foldC (ε.nd s y t i m) 0 (sibs (ε.nd s y t i m) (ε.addr g) 0
        (fun q => ε.lf s y t i m (ε.pos q))) (ε.lf s y t i m g) := by
    intro m
    have := fold_sibs (ε.nd s y t i m) (ε.addr g) 0 (fun q => ε.lf s y t i m (ε.pos q))
    simp only [(ha g).1, (ha g).2] at this
    exact this.symm
  show honD s ε y t co i _ = _
  unfold honD
  simp only [this]
  rfl

/-- start state and the state (X^{m-1}, y^m, h^m) of stage m -/
noncomputable def st0 (s : Sys τ) (k : Key τ) (y : τ.Y) (t : Wit τ) : St τ :=
  (s.clear k.td t (s.J k.td y t.ys t.w), t.ys (s.J k.td y t.ys t.w), t.hs (s.J k.td y t.ys t.w))
noncomputable def stg (s : Sys τ) (k : Key τ) (y : τ.Y) (t : Wit τ) (m : ℕ) : St τ :=
  (step s k)^[m] (st0 s k y t)
noncomputable def outV (s : Sys τ) (k : Key τ) (i : ℕ) (y : τ.Y) (t : Wit τ) (nu : ℕ → Nu τ) : Arr τ :=
  if t.b = true then s.flat k y (t.Wj s.c1) ⟨false, s.aux0.nu, t.w⟩
  else s.outOf k i y (s.unroll k i (fun m _ _ _ => nu m) i 0 (st0 s k y t).1 (st0 s k y t).2.1
    (st0 s k y t).2.2)
/-- DecCorrect for the three kinds of circuits, at secrets k and link keys lk -/
structure DecCorrectEv (s : Sys τ) (ε : Ev τ) (k : Key τ) (lk : ε.Lk) : Prop where
  leaf : ∀ i m g y t, 1 ≤ i → i ≤ s.L → m < i → ε.dec lk i m 0 (ε.leaf i m g y t) =
    s.leaf (s.trunc i k) t.tb t.tp g (stg s (s.trunc i k) y t m).1 (stg s (s.trunc i k) y t m).2.1
  node : ∀ i m y t a l r, 1 ≤ i → i ≤ s.L → m < i → a < ε.del →
    ε.dec lk i m (a + 1) (ε.node i m y t a l r) =
    node (s.Viol (s.trunc i k) s.dg (stg s (s.trunc i k) y t m).2.1 (stg s (s.trunc i k) y t m).2.2)
      (ε.dec lk i m a l) (ε.dec lk i m a r)
  out : ∀ i p y t R c, 1 ≤ i → i ≤ s.L →
    s.fits (i + 1) (outV s (s.trunc i k) i y t (fun m => ε.dec lk i m ε.del (R m)) p).d →
    s.Dec i (k.S i) (ε.out i p y t R c) =
      outV s (s.trunc i k) i y t (fun m => ε.dec lk i m ε.del (R m)) p
theorem st0_res (s : Sys τ) (k : Key τ) (y : τ.Y) (t : Wit τ) (S SE : τ.Pos → Prop) :
    Agw s S (st0 s k y (res s S SE t)).1 (st0 s k y t).1 ∧ (st0 s k y (res s S SE t)).2 = (st0 s k y t).2 :=
  ⟨fun u hu => ⟨fun h2 => by simp [st0, Sys.clear, res, hu, h2], rfl,
    by simp [st0, Sys.clear, res, hu], by simp [st0, Sys.clear, res, hu]⟩, rfl⟩
/-- the ciphertext form implies the form used by c_core (Enc read semantically at k) -/
theorem C_of_CC {s : Sys τ} (hL : Loc s) {ε : Ev τ} {k : Key τ} {lk : ε.Lk} (hE : DecCorrectEv s ε k lk)
    (hEnc : ∀ i f c, (s.fits (i + 1) (f (s.trunc i k)).d → s.Dec i (k.S i) c = f (s.trunc i k)) →
      s.Enc i f c) {y h g t sc co} (hlen : (ε.addr g).length = ε.del)
    (hQ : ∀ g' ∈ s.G g, ∀ j, s.Q g (t.tb g) (s.pp g' (t.tb g') j))
    (hC : CC s ε y h g t sc co) :
    s.C y h g { t with sib := fun i m => decL (ε.dec lk i m) 0 (sc i m) } := by
  refine ⟨hC.base, hC.mrg, hC.ent, hC.cells, hC.b0, hC.b1, fun i j a b => ⟨(hC.c i j a b).1, ?_⟩⟩
  apply hEnc
  have key : outV s (s.trunc i k) i y (res s (outSupport s (s.pp g (t.tb g) j)) (fun _ => False) t)
      (fun m => ε.dec lk i m ε.del (foldC (ε.nd s y t i m) 0 (sc i m) (ε.lf s y t i m g)))
      (s.pp g (t.tb g) j) =
      s.out y g { t with sib := fun i m => decL (ε.dec lk i m) 0 (sc i m) } i (s.trunc i k)
        (s.pp g (t.tb g) j) := by
    have h0 : ∀ u ∈ s.U0, outSupport s (s.pp g (t.tb g) j) u := fun u hu => Or.inr (Or.inl hu)
    have h2 : ∀ u ∈ s.U2, outSupport s (s.pp g (t.tb g) j) u := fun u hu => Or.inr (Or.inr hu)
    have hp : outSupport s (s.pp g (t.tb g) j) (s.pp g (t.tb g) j) := Or.inl rfl
    unfold outV Sys.out
    by_cases hb : t.b = true
    · rw [ite_eq_left (by exact hb), ite_eq_left (by exact hb)]
      simp only [Sys.flat]
      rw [bit_local hL _ y (b := t.Wj s.c1) _ _ (fun v hv => by simp [res, h0 v hv, hL.U0_U1 v hv])
        (fun h => by simp [res, hp, h])]
      rfl
    · rw [ite_eq_right (by exact hb), ite_eq_right (by exact hb)]
      refine out_local hL _ i y h0 h2 hp _ _ i 0 _ _ _ _ (st0_res s _ y t _ _).1 ?_
      intro n hn
      simp only [Nat.zero_add]
      have l1 : 0 + (sc i n).length = ε.del := by
        rw [← hlen, ← hC.addr i n a b hn]; simp
      have a0 := stage_local hL (s.trunc i k) (S := (· ∈ s.U0)) (fun _ hu => hu) n _ _
        (st0_res s (s.trunc i k) y t _ (fun _ => False)).1 (st0_res s _ y t _ _).2
      have aQ := stage_local hL (s.trunc i k) (S := s.Q g (t.tb g)) (fun _ hu => Or.inr (Or.inl hu)) n _ _
        (st0_res s (s.trunc i k) y t _ (· ∈ s.G g)).1 (st0_res s _ y t _ _).2
      rw [dec_foldC (ε.nd s y t i n) (ε.dec lk i n) _ _ (fun a' l r ha => hE.node i n y _ a' l r a b hn ha) _ _ _ l1]
      unfold Ev.lf
      rw [hE.leaf i n g y _ a b hn]
      unfold stg
      rw [a0.2, aQ.2, leaf_local s _ (tb' := t.tb) (tp' := t.tp) g _ aQ.1
        (fun g' hg => ⟨by simp only [res, hg, ite_true], by simp only [res, hg, ite_true], hQ g' hg⟩)]
      rfl
  intro hf
  show s.Dec i (k.S i) (t.oc i (s.pp g (t.tb g) j)) = _
  rw [(hC.c i j a b).2, hE.out _ _ _ _ _ _ a b (by rw [key]; exact hf), key]
/-- hQ of C_of_CC holds when the opened entries on G(g) are the true ones -/
theorem reads_Q {s : Sys τ} {k : Key τ} (hW : s.WF k) {g : τ.Pos} {tb : τ.Pos → τ.E}
    (ht : ∀ g' ∈ s.G g, tb g' = s.Wir g') : ∀ g' ∈ s.G g, ∀ j, s.Q g (tb g) (s.pp g' (tb g') j) := by
  intro g' hg j
  rcases List.mem_cons.1 hg with rfl | hm
  · exact Or.inl ⟨j, rfl⟩
  · rw [ht g' hg]
    have := hW.reads2 g' hm
    refine Or.inr (List.mem_append.1 ?_)
    fin_cases j
    · exact hm
    · exact this.1
    · exact this.2
    · exact List.mem_append.2 (Or.inr hW.z_mem)

theorem res_res (s : Sys τ) {S SE S' SE' : τ.Pos → Prop} (t : Wit τ) (oc : ℕ → τ.Pos → τ.Cell)
    (op : ℕ → τ.Pos → τ.Path) (h : ∀ u, S u → S' u) (hE : ∀ u, SE u → SE' u) :
    res s S SE { res s S' SE' t with oc := oc, op := op } = res s S SE t := by
  simp only [res, Wit.mk.injEq, true_and, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · funext u; by_cases a : SE u <;> simp [a, hE u]
  · funext u; by_cases a : SE u <;> simp [a, hE u]
  · funext j u; by_cases a : S u <;> by_cases b : u ∈ s.U2 <;> simp [a, b, h u]
  · funext j r u; by_cases a : S u <;> simp [a, h u]
  · funext j r u; by_cases a : S u <;> simp [a, h u]
/-- instance g needs only the entries on G(g), the cells on Q(g) and W_j on Q(g) minus U2 -/
theorem CC_local {s : Sys τ} (hL : Loc s) {ε : Ev τ} {y h g t sc co}
    (h1 : g ∉ s.U2 → s.pu (t.tb g) ∉ s.U2 ∧ s.pv (t.tb g) ∉ s.U2) (hC : CC s ε y h g t sc co) :
    CC s ε y h g { res s (s.Q g (t.tb g)) (· ∈ s.G g) t with oc := t.oc, op := t.op } sc co := by
  have hg : g ∈ s.G g := by simp [Sys.G]
  have e : ({ res s (s.Q g (t.tb g)) (· ∈ s.G g) t with oc := t.oc, op := t.op } : Wit τ).tb g
      = t.tb g := by simp [res, hg]
  have q0 : ∀ u ∈ s.U0, s.Q g (t.tb g) u := fun u hu => Or.inr (Or.inl hu)
  refine ⟨hC.base, hC.mrg, fun g' hg' => ?_, fun hb j r u a b hq => ?_, fun j => ?_, fun h2 j => ?_,
    hC.addr, fun i j a b => ?_⟩
  · simpa [res, hg'] using hC.ent g' hg'
  · rw [e] at hq; simpa [res, hq] using hC.cells hb j r u a b hq
  · rw [hL.hd _ (t.Wj j) (fun u hu => by simp [res, q0 u hu, hL.U0_U1 u hu])]; exact hC.b0 j
  · rw [e]
    have q1 : s.Q g (t.tb g) g := Or.inl ⟨0, rfl⟩
    have q2 : s.Q g (t.tb g) (s.pu (t.tb g)) := Or.inl ⟨1, rfl⟩
    have q3 : s.Q g (t.tb g) (s.pv (t.tb g)) := Or.inl ⟨2, rfl⟩
    simpa [res, q1, q2, q3, h2, (h1 h2).1, (h1 h2).2] using hC.b1 h2 j
  · unfold Ev.nd Ev.lf
    rw [e, res_res s t _ _ (fun u hu => hu.elim (fun e => Or.inl ⟨j, e⟩) Or.inr) (fun _ => False.elim),
      res_res s t _ _ q0 (fun _ => False.elim), res_res s t _ _ (fun _ hu => hu) (fun _ hu => hu)]
    exact hC.c i j a b

/-- Check(o): V accepts, h^i = HT(D^i), D^i in CT_i^T -/
def Check (s : Sys τ) (HT : (τ.Pos → τ.Cell) → τ.Root) (y : τ.Y) (h : ℕ → τ.Root) (pi : τ.Pi)
    (D : ℕ → τ.Pos → τ.Cell) : Prop :=
  s.V s.dg y h pi ∧ ∀ i, 1 ≤ i → i ≤ s.L → h i = HT (D i) ∧ ∀ u, s.fits i (D i u)
/-- the witness has the true entries, and its cells open their roots, for a base too -/
def Opened (s : Sys τ) (t : Wit τ) : Prop :=
  t.tb = s.Wir ∧ t.tp = s.Wpa ∧ ∀ j r u, 1 ≤ r → r ≤ s.L →
    s.fits r (t.D j r u) ∧ s.opens (t.hs j r) u (t.D j r u) (t.Dp j r u)
/-- completeness of the tools; nothing here mentions a secret -/
structure Tools (s : Sys τ) (ε : Ev τ) (HT : (τ.Pos → τ.Cell) → τ.Root)
    (pth : (τ.Pos → τ.Cell) → τ.Pos → τ.Path) : Prop where
  tree : ∀ D u, s.opens (HT D) u (D u) (pth D u)
  addr : ∀ g, ε.pos (ε.addr g) = g ∧ (ε.addr g).length = ε.del
  dg : ∀ g, s.opensD s.dg g (s.Wir g) (s.Wpa g)
  len : ∀ i p y t R c, 1 ≤ i → i ≤ s.L → s.fits i (ε.out i p y t R c)
  tab : ∀ y h pi, s.V s.dg y h pi → ∃ a, s.hd a = ⟨false, y, h, s.dg⟩ ∧
    ∀ g, g ∉ s.U2 → ∃ k1 y1 r1, s.Rule k1 y1 r1 a g
  zfit : ∀ i, 1 ≤ i → i ≤ s.L → s.fits i s.zc
  tabB : ∀ y, ∃ a, s.hd a = ⟨true, y, fun _ => HT fun _ => s.zc, s.dg⟩ ∧
    ∀ g, g ∉ s.U2 → ∃ k1 y1 r1, s.Rule k1 y1 r1 a g
  /-- the arguments are complete; h' is h with the unused slots (0 and above L) normalised -/
  arg : ∀ y h, (∀ g, ∃ t sc co, CC s ε y h g t sc co ∧ Opened s t) →
    ∃ h' pi, (∀ i, 1 ≤ i → i ≤ s.L → h' i = h i) ∧ s.V s.dg y h' pi
theorem check_of_inputs {s : Sys τ} {ε : Ev τ} {HT pth} (T : Tools s ε HT pth) {y t}
    (hI : Inputs s y t) (hO : Opened s t) (co : ℕ → τ.Pos → ε.Coin) :
    ∃ h pi, Check s HT y h pi (honD s ε y t co) := by
  obtain ⟨h, pi, a, b⟩ := T.arg y _ (fun g => ⟨_, _, _, completeness_all s ε HT pth T.tree T.addr y t hI co g, hO⟩)
  exact ⟨h, pi, b, fun i c d => ⟨a i c d, fun u => T.len _ _ _ _ _ _ c d⟩⟩
theorem completeness_maul {s : Sys τ} {ε : Ev τ} {HT pth} (T : Tools s ε HT pth) {y w ys}
    {hs : τ.Ch → ℕ → τ.Root} {pis : τ.Ch → τ.Pi} {Ds : τ.Ch → ℕ → τ.Pos → τ.Cell}
    (hm : s.Mrg y ys w) (hc : ∀ j, Check s HT (ys j) (hs j) (pis j) (Ds j))
    (co : ℕ → τ.Pos → ε.Coin) : ∃ t, Inputs s y t ∧ t.b = false ∧ t.w = w ∧ t.ys = ys ∧ t.hs = hs ∧
      t.D = Ds ∧ t.tb = s.Wir ∧ ∃ h pi, Check s HT y h pi (honD s ε y t co) := by
  choose a ha using fun j => T.tab _ _ _ (hc j).1
  have hI : Inputs s y ⟨false, w, ys, hs, s.Wir, s.Wpa, a, Ds, fun j r => pth (Ds j r), fun _ _ => [],
      fun _ _ => s.zc, fun _ => s.zpa⟩ :=
    ⟨fun h => by simp at h, fun _ => hm, T.dg, fun _ j r u c d => ⟨((hc j).2 r c d).2 u, by
      show s.opens (hs j r) u (Ds j r u) (pth (Ds j r) u)
      rw [((hc j).2 r c d).1]; exact T.tree _ _⟩, fun j => (ha j).1, fun g hg j => (ha j).2 g hg⟩
  exact ⟨_, hI, rfl, rfl, rfl, rfl, rfl, rfl, check_of_inputs T hI ⟨rfl, rfl, hI.cells rfl⟩ co⟩
theorem completeness_prove {s : Sys τ} {ε : Ev τ} {HT pth} (T : Tools s ε HT pth) {y w}
    (hb : s.Base y w) (co : ℕ → τ.Pos → ε.Coin) : ∃ t, Inputs s y t ∧ t.b = true ∧ t.w = w ∧
      t.tb = s.Wir ∧ ∃ h pi, Check s HT y h pi (honD s ε y t co) := by
  obtain ⟨a, ha, hr⟩ := T.tabB y
  have hI : Inputs s y ⟨true, w, fun _ => y, fun _ _ => HT fun _ => s.zc, s.Wir, s.Wpa, fun _ => a, fun _ _ _ => s.zc,
      fun _ _ => pth fun _ => s.zc, fun _ _ => [], fun _ _ => s.zc, fun _ => s.zpa⟩ :=
    ⟨fun _ => ⟨hb, rfl⟩, fun h => by simp at h, T.dg, fun h => by simp at h, fun _ => ha,
      fun g hg _ => hr g hg⟩
  exact ⟨_, hI, rfl, rfl, rfl, check_of_inputs T hI ⟨rfl, rfl, fun _ r _ c d => ⟨T.zfit r c d, T.tree _ _⟩⟩ co⟩
/-- Check(o) and Bad(y) give the start of extraction -/
theorem held_of_check {s : Sys τ} {k : Key τ} (hW : s.WF k) {HT : (τ.Pos → τ.Cell) → τ.Root}
    {pth : (τ.Pos → τ.Cell) → τ.Pos → τ.Path}
    (hT : ∀ D u, s.opens (HT D) u (D u) (pth D u)) {y h pi D} (hc : Check s HT y h pi D)
    (hb : s.Bad k.td y) : s.Held k y h pi
      (fun u => ⟨s.zero.a, s.zrho, pth (D (s.rk k.td y)) u, D (s.rk k.td y) u⟩) := by
  have r := hW.P_rng y _ (Nat.sInf_mem (hW.P_ne y))
  have c := hc.2 (s.rk k.td y) r.1 r.2
  exact ⟨hc.1, hb, fun u => ⟨c.2 u, by rw [c.1]; exact hT _ _⟩⟩

/-! ### satisfiability of the hypotheses -/
/-- ideal Ev: DecCorrectEv holds as soon as every plain cell of rank i has a ciphertext -/
noncomputable def idealEv (s : Sys τ) (k : Key τ) (enc : ℕ → Plain τ → τ.Cell) (del : ℕ)
    (addr : τ.Pos → List Bool) (pos : List Bool → τ.Pos) : Ev τ :=
  { NC := Nu τ, Lk := Unit, Coin := Unit, del := del, addr := addr, pos := pos
    leaf := fun i m g y t => s.leaf (s.trunc i k) t.tb t.tp g (stg s (s.trunc i k) y t m).1
      (stg s (s.trunc i k) y t m).2.1
    node := fun i m y t _ l r => node (s.Viol (s.trunc i k) s.dg (stg s (s.trunc i k) y t m).2.1
      (stg s (s.trunc i k) y t m).2.2) l r
    out := fun i p y t R _ => enc i (outV s (s.trunc i k) i y t R p)
    dec := fun _ _ _ _ x => x }
theorem idealEv_decCorrect (s : Sys τ) (k : Key τ) (enc : ℕ → Plain τ → τ.Cell) (del addr pos)
    (h : ∀ i x, 1 ≤ i → i ≤ s.L → s.fits (i + 1) x.d → s.Dec i (k.S i) (enc i x) = x) :
    DecCorrectEv s (idealEv s k enc del addr pos) k () :=
  ⟨fun _ _ _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ _ _ _ _ _ => rfl, fun i _ _ _ _ _ a b f => h i _ a b f⟩
noncomputable def SubP.point {Ω : Type} (ω : Ω) (p : ℝ) (hp : 0 ≤ p) : SubP Ω :=
  { m := fun A => if ω ∈ A then p else 0
    mono := fun {A B} h => by
      by_cases a : ω ∈ A
      · simp [a, h a]
      · by_cases b : ω ∈ B <;> simp [a, b, hp]
    union := fun A B => by by_cases a : ω ∈ A <;> by_cases b : ω ∈ B <;> simp [a, b, hp]
    empty := by simp }
/-- Crypto does not assume breaks away: given a break, the one-point game that outputs it with probability p
meets Crypto with eZ = eI = 0 and eE = eH = eC = p -/
theorem crypto_sat (s : Sys τ) (k : Key τ) {y h pi nu} (hb : s.Break k y h pi nu) (t : Wit τ) (sat : τ.Pos → Prop)
    (Coll : CollT τ) (Clos : ClosT τ) (p : ℝ) (hp : 0 ≤ p) :
    ∃ Γ : Game τ Unit, Γ.s () = s ∧ Γ.k () = k ∧ (∀ g, Γ.sat g () = sat g) ∧
      Γ.Crypto Coll Clos 0 0 p p p ∧ Γ.μ0.m Γ.Brk = p := by
  have le : ∀ A : Set Unit, (SubP.point () p hp).m A ≤ p := fun A => by
    by_cases a : () ∈ A <;> simp [SubP.point, a, hp]
  refine ⟨⟨fun _ => s, fun _ => k, fun _ => y, fun _ => h, fun _ => pi, fun _ => nu, fun _ => True,
    fun _ _ => t, fun g _ => sat g, SubP.point () p hp, fun _ => SubP.point () p hp⟩, rfl, rfl,
    fun _ => rfl,
    ⟨by simp [SubP.point], fun g => by simp, fun g => le _, fun g => le _, fun g => le _⟩, ?_⟩
  simp [SubP.point, Game.Brk, hb]

/-- an adversary whose proofs are rejected is charged nothing for the outer proof, the switch or extraction -/
theorem crypto_rejected {Ω : Type} (Γ : Game τ Ω) (hV : ∀ ω, ¬ (Γ.s ω).V (Γ.s ω).dg (Γ.y ω) (Γ.h ω) (Γ.pi ω))
    (hz : ∀ ω, ¬ Γ.zok ω) : Γ.Crypto (fun _ _ _ _ _ _ _ => False) (fun _ _ _ _ => False) 0 0 0 0 0 := by
  have e : ∀ (μ : SubP Ω) (A : Set Ω), (∀ ω, ω ∉ A) → μ.m A = 0 := fun μ A a => by
    rw [Set.eq_empty_of_forall_notMem a, μ.empty]
  exact ⟨(e _ _ fun ω a => hV ω a.1).le,
    fun g => by rw [e _ _ fun ω a => hz ω a.2.2, e _ _ fun ω a => hz ω a.2.2, add_zero],
    fun g => (e _ _ fun ω a => hz ω a.1).le, fun g => (e _ _ fun _ a => a).le, fun g => (e _ _ fun _ a => a).le⟩
/-! ### assembly with c_break and ext_ok -/
def sem (s : Sys τ) (k : Key τ) : Sys τ :=
  { s with Enc := fun i f c => s.fits (i + 1) (f (s.trunc i k)).d → s.Dec i (k.S i) c = f (s.trunc i k) }
theorem unroll_sem (s : Sys τ) (k0 k : Key τ) (i : ℕ) (N : ℕ → Arr τ → τ.Y → (ℕ → τ.Root) → Nu τ)
    (f : ℕ) : ∀ m X y h, (sem s k0).unroll k i N f m X y h = s.unroll k i N f m X y h := by
  induction f with
  | zero => intro m X y h; rfl
  | succ f ih => intro m X y h; simp only [Sys.unroll, ih]; rfl
theorem outOf_sem (s : Sys τ) (k0 k : Key τ) (i : ℕ) (y : τ.Y) (c : Case τ) :
    (sem s k0).outOf k i y c = s.outOf k i y c := by cases c <;> rfl
theorem outV_sem (s : Sys τ) (k0 k : Key τ) (i : ℕ) (y : τ.Y) (t : Wit τ) (nu : ℕ → Nu τ) :
    outV (sem s k0) k i y t nu = outV s k i y t nu := by
  unfold outV; rw [unroll_sem, outOf_sem]; rfl
/-- local soundness for the key-free circuit CC: a witness at nu's index plus a violation gives an
explicit collision or a closure error, for ANY sibling ciphertexts and coins -/
theorem cc_break {s : Sys τ} {k : Key τ} (wf : s.WF k) (hL : Loc s) {ε : Ev τ} {lk : ε.Lk}
    (hE : DecCorrectEv s ε k lk) {y h t sc co} {nu : Nu τ} (hlen : (ε.addr nu.g).length = ε.del)
    (hC : CC s ε y h nu.g t sc co) (hbad : s.Bad k.td y) (hv : s.Viol k s.dg y h nu) :
    s.CollD t nu ∨ s.CollH (h (s.rk k.td y)) (s.rk k.td y) t nu ∨ s.ClosErr k.td y t := by
  by_cases ht : ∀ g' ∈ s.G nu.g, t.tb g' = s.Wir g'
  · have wf' : (sem s k).WF k := ⟨wf.1, wf.2, wf.3, wf.4, wf.5, wf.6, wf.7, wf.8, wf.9, wf.10, wf.11,
      wf.12, wf.13, wf.14, wf.15, wf.16, wf.17, wf.18, wf.19⟩
    have hL' : Loc (sem s k) := ⟨hL.1, hL.2, hL.3, hL.4, hL.5⟩
    have hE' : DecCorrectEv (sem s k) ε k lk := ⟨hE.1, hE.2, fun i p y t R c a b => by
      rw [outV_sem]; exact hE.3 i p y t R c a b⟩
    have hC' : CC (sem s k) ε y h nu.g t sc co := ⟨hC.1, hC.2, hC.3, hC.4, hC.5, hC.6, hC.7, hC.8⟩
    have := Sys.c_break wf' (fun _ _ _ _ _ x => x)
      (C_of_CC hL' hE' (fun _ _ _ x => x) hlen (reads_Q wf' ht) hC') hbad hv
    exact this
  · simp only [not_forall] at ht
    obtain ⟨g', hg, hne⟩ := ht
    exact Or.inl (Or.inl ⟨g', hg, hC.ent g' hg, wf.dg_opens g', hne⟩)
def coll : CollT τ := fun s k y h _ t nu => s.CollD t nu ∨ s.CollH (h (s.rk k.td y)) (s.rk k.td y) t nu
def clos : ClosT τ := fun s k y t => s.ClosErr k.td y t
/-- binding world: every run has a well-formed table and correct Ev; sat = the real circuit CC -/
structure World {Ω : Type} (Γ : Game τ Ω) where
  ε : Ω → Ev τ
  lk : ∀ ω, (ε ω).Lk
  sc : τ.Pos → ∀ ω, ℕ → ℕ → List (Bool × (ε ω).NC)
  co : τ.Pos → ∀ ω, ℕ → τ.Pos → (ε ω).Coin
  wf : ∀ ω, (Γ.s ω).WF (Γ.k ω)
  loc : ∀ ω, Loc (Γ.s ω)
  e1 : ∀ ω, DecCorrectEv (Γ.s ω) (ε ω) (Γ.k ω) (lk ω)
  len : ∀ ω g, ((ε ω).addr g).length = (ε ω).del
  sat : ∀ g ω, Γ.sat g ω ↔ CC (Γ.s ω) (ε ω) (Γ.y ω) (Γ.h ω) g (Γ.wit g ω) (sc g ω) (co g ω)
theorem World.local {Ω : Type} {Γ : Game τ Ω} (w : World Γ) : Γ.Local coll clos := by
  rintro ω g hs hb rfl
  exact or_assoc.2 (cc_break (w.wf ω) (w.loc ω) (w.e1 ω) (w.len ω _) ((w.sat _ ω).1 hs) hb.2.1 hb.2.2)
theorem break_bound {Ω : Type} [Fintype τ.Pos] (Γ : Game τ Ω) (w : World Γ) {eZ eI eE eH eC : ℝ}
    (hc : Γ.Crypto coll clos eZ eI eE eH eC) :
    Γ.μ0.m Γ.Brk ≤ eZ + Fintype.card τ.Pos * (eI + eE + eH + eC) := break_bound_prob Γ w.local hc
/-- the array Ext starts from -/
noncomputable def top (s : Sys τ) (k : Key τ) (pth : (τ.Pos → τ.Cell) → τ.Pos → τ.Path) (y : τ.Y)
    (D : ℕ → τ.Pos → τ.Cell) : Arr τ :=
  fun u => ⟨s.zero.a, s.zrho, pth (D (s.rk k.td y)) u, D (s.rk k.td y) u⟩
/-- extraction: Pr[Check(o), Bad(y), Ext does not return (y0,w0) with Base, Bad, y0 <= y] <= e_S -/
theorem extraction_bound {Ω : Type} [Fintype τ.Pos] (Γ : Game τ Ω) (w : World Γ) {eZ eI eE eH eC : ℝ}
    (hc : Γ.Crypto coll clos eZ eI eE eH eC)
    (HT : Ω → (τ.Pos → τ.Cell) → τ.Root) (pth : Ω → (τ.Pos → τ.Cell) → τ.Pos → τ.Path)
    (hT : ∀ ω D u, (Γ.s ω).opens (HT ω D) u (D u) (pth ω D u))
    (yA : Ω → τ.Y) (hA : Ω → ℕ → τ.Root) (piA : Ω → τ.Pi) (DA : Ω → ℕ → τ.Pos → τ.Cell)
    (hB : ∀ ω y h pi nu, (Γ.s ω).ext (Γ.k ω) (Γ.s ω).L (yA ω) (hA ω) (piA ω)
      (top (Γ.s ω) (Γ.k ω) (pth ω) (yA ω) (DA ω)) = .brk y h pi nu →
      Γ.y ω = y ∧ Γ.h ω = h ∧ Γ.pi ω = pi ∧ Γ.nu ω = nu) :
    Γ.μ0.m {ω | Check (Γ.s ω) (HT ω) (yA ω) (hA ω) (piA ω) (DA ω) ∧ (Γ.s ω).Bad (Γ.k ω).td (yA ω) ∧
      ¬ ∃ y0 w0, (Γ.s ω).ext (Γ.k ω) (Γ.s ω).L (yA ω) (hA ω) (piA ω)
        (top (Γ.s ω) (Γ.k ω) (pth ω) (yA ω) (DA ω)) = .base y0 w0 ∧
      (Γ.s ω).Base y0 w0 ∧ (Γ.s ω).Bad (Γ.k ω).td y0 ∧ (Γ.s ω).le (Γ.k ω).td y0 (yA ω)}
      ≤ eZ + Fintype.card τ.Pos * (eI + eE + eH + eC) := by
  refine le_trans (Γ.μ0.mono ?_)
    (extraction_bound_prob Γ w.local hc yA hA piA (fun ω => top (Γ.s ω) (Γ.k ω) (pth ω) (yA ω) (DA ω))
      (fun ω hH => Sys.ext_ok (w.wf ω) hH) hB)
  rintro ω ⟨a, b, c⟩
  exact ⟨held_of_check (w.wf ω) (hT ω) a b, c⟩
/-- completeness and local soundness without cryptographic error: on honest inputs with true entries and DescentConds, the honest
slot r(y) has no failing constraint (the claim is true after every valid child) -/
theorem honest_true {s : Sys τ} {k : Key τ} (wf : s.WF k) (hL : Loc s) {ε : Ev τ} {lk : ε.Lk}
    (hE : DecCorrectEv s ε k lk) {HT pth} (T : Tools s ε HT pth) {y t} (hI : Inputs s y t) (ht : t.tb = s.Wir)
    (co : ℕ → τ.Pos → ε.Coin) (hbad : s.Bad k.td y) (hD : ¬ s.ClosErr k.td y t) (g : τ.Pos) :
    s.ConAt k s.Wir (top s k pth y (honD s ε y t co)) y g := by
  by_contra hn
  have r := wf.P_rng y _ (Nat.sInf_mem (wf.P_ne y))
  have f : ∀ u, s.cut (s.rk k.td y) (honD s ε y t co (s.rk k.td y) u) = honD s ε y t co (s.rk k.td y) u :=
    fun u => wf.cut_id _ _ (T.len _ _ _ _ _ _ r.1 r.2)
  have hv : s.Viol k s.dg y (fun i => HT (honD s ε y t co i))
      (s.mkNu s.Wir s.Wpa (top s k pth y (honD s ε y t co)) (s.rk k.td y) g) :=
    ⟨wf.dg_opens g, fun j => by
      simp only [Sys.mkNu, top, f]
      exact ⟨T.len _ _ _ _ _ _ r.1 r.2, T.tree _ _⟩, hn⟩
  rcases cc_break wf hL hE (nu := s.mkNu s.Wir s.Wpa (top s k pth y (honD s ε y t co)) (s.rk k.td y) g)
    (T.addr g).2 (completeness_all s ε HT pth T.tree T.addr y t hI co g) hbad hv with h | h | h
  · rcases h with ⟨g', _, _, _, h⟩ | ⟨_, _, h⟩
    · exact h (congrFun ht g')
    · exact h rfl
  · obtain ⟨j, _, _, h⟩ := h
    exact h (f _)
  · exact hD h

end DeterministicCore

namespace NonvacuityRuns
set_option linter.deprecated false
/-! Word-level instance, L = 3, T = 3, public levels t<8, binding roots (root = the array), ideal Ev, V accepts any tagged tau. -/
abbrev Yy := Bool × Fin 8
inductive Cell
  | zero
  | enc (key be : Bool) (y : Yy) (h : ℕ → Fin 3 → Cell) (dg isR : Bool) (g e : Fin 3)
      (c : Fin 4 → Cell) (w0 pi : Bool) (root : Fin 3 → Cell) (rr : ℕ) (d : Cell)
structure Wd where
  be : Bool
  y : Yy
  h : ℕ → Fin 3 → Cell
  dg : Bool
  isR : Bool
  g : Fin 3
  e : Fin 3
  c : Fin 4 → Cell
  w0 : Bool
  pi : Bool
@[reducible] def τ : Ty :=
  { Y := Yy, W := Bool, Td := Bool, Sk := Bool, Pos := Fin 3, A := Wd, E := Fin 3, Cell := Cell,
    Root := Fin 3 → Cell, Path := Unit, Dg := Bool, DPath := Unit, Pi := Bool, Ch := Unit }
def depth : Cell → ℕ
  | .zero => 0
  | .enc _ _ _ _ _ _ _ _ _ _ _ _ _ d => depth d + 1
def cutc (r : ℕ) (d : Cell) : Cell := if depth d + r ≤ 4 then d else .zero
def wz : Wd := ⟨false, (false, 0), fun _ _ => .zero, false, false, 0, 0, fun _ => .zero, false, false⟩
def gp : Plain τ := ⟨wz, (fun _ => Cell.zero, 5), (), Cell.zero⟩
def encP (i : ℕ) (x : Plain τ) : Cell :=
  .enc true x.a.be x.a.y x.a.h x.a.dg x.a.isR x.a.g x.a.e x.a.c x.a.w0 x.a.pi x.rho.1 x.rho.2
    (cutc (i + 1) x.d)
/-- a wrong key (in particular the zero key of a truncated k_i) decrypts to garbage -/
def dec (sk : Bool) : Cell → Plain τ
  | .zero => gp
  | .enc key be y h dg isR g e c w pi root rr d =>
    if key = sk then ⟨⟨be, y, h, dg, isR, g, e, c, w, pi⟩, (root, rr), (), d⟩ else gp
def hdOf (a : Wd) : Hd τ := ⟨a.be, a.y, a.h, a.dg⟩
def auxOf (a : Wd) : Aux τ := ⟨a.isR, ⟨a.g, a.e, (), a.c, fun _ => ()⟩, a.w0⟩
def encAux (x : Aux τ) : Wd :=
  ⟨false, (false, 0), fun _ _ => .zero, false, x.isR, x.nu.g, x.nu.e, x.nu.c, x.w0, false⟩
theorem aux_enc (x : Aux τ) : auxOf (encAux x) = x := rfl
/-- public level t: P = set bits, P(0) = [L] -/
def PL (t : Fin 8) : List ℕ :=
  [1, 2, 3].filter fun n => t.val == 0 || t.val.testBit (n - 1)
def Pl (t : Fin 8) : Set ℕ := {n | n ∈ PL t}
def rkf (t : Fin 8) : ℕ := (PL t).headD 0
theorem PL_fact : ∀ t : Fin 8, rkf t ∈ PL t ∧ ∀ n ∈ PL t, rkf t ≤ n ∧ 1 ≤ n ∧ n ≤ 3 := by decide
theorem rk_mem (t : Fin 8) : rkf t ∈ Pl t := (PL_fact t).1
theorem sInf_Pl (t : Fin 8) : sInf (Pl t) = rkf t :=
  IsLeast.csInf_eq ⟨rk_mem t, fun n hn => ((PL_fact t).2 n hn).1⟩
def k0 : Key τ := ⟨true, fun _ => true⟩
abbrev CT := Key τ → Yy → Hd τ → Aux τ → (Fin 3 → Cell) × ℕ → Prop
def mk (c : CT) : Sys τ where
  L := 3
  Base y w := w = true ∧ y.2 = 1
  Mrg y ys _ := (ys ()).1 = y.1
  Bad td y := y.1 = td
  J _ _ _ _ := ()
  le _ a b := a.1 = b.1
  P _ y := Pl y.2
  c1 := ()
  sk0 := false
  Dec _ sk d := dec sk d
  Enc i f d := d = encP i (f ⟨true, fun j => if j < i then true else false⟩)
  fits r d := depth d + r ≤ 4
  cut := cutc
  opens rt p d _ := rt p = d
  opensD dg g e _ := dg = true ∧ e = g
  zc := Cell.zero
  zroot := fun _ => Cell.zero
  zpa := fun _ => ()
  zero := gp
  V dg _ _ pi := dg = true ∧ pi = true
  pu _ := (1 : Fin 3)
  pv _ := (1 : Fin 3)
  z := (0 : Fin 3)
  obeys k dg y rho e a u _ := (e = (0 : Fin 3) → c k y (hdOf u) (auxOf a) rho) ∧
    (e = (1 : Fin 3) → a.dg = dg) ∧ (e = (2 : Fin 3) → u.be = true ∨ (u.dg = true ∧ a.pi = true))
  Wir g := g
  Wpa _ := ()
  dg := true
  U0 := [(1 : Fin 3)]
  U2 := [(0 : Fin 3)]
  hd a := hdOf (a (1 : Fin 3))
  pi a := (a (2 : Fin 3)).pi
  aux a := auxOf (a (0 : Fin 3))
  wire2 _ _ _ x _ _ := encAux x
  aux0 := auxOf wz
theorem rk_eq (c : CT) (td : Bool) (y : Yy) : (mk c).rk td y = rkf y.2 := sInf_Pl y.2
theorem rkf_rng (t : Fin 8) : 1 ≤ rkf t ∧ rkf t ≤ 3 := ((PL_fact t).2 _ (PL_fact t).1).2
theorem viol_congr (c c' : CT) (y : Yy) (hc : ∀ k, c k y = c' k y) (k : Key τ) (dg : Bool)
    (h : ℕ → Fin 3 → Cell) (nu : Nu τ) : (mk c).Viol k dg y h nu ↔ (mk c').Viol k dg y h nu := by
  have e : ∀ k dg, (mk c).obeys k dg y = (mk c').obeys k dg y := by
    intro k dg; funext rho e a u v
    show ((_ → c k y _ _ _) ∧ _) = ((_ → c' k y _ _ _) ∧ _)
    rw [hc k]
  unfold Sys.Viol Sys.Con
  rw [e]
  exact Iff.rfl
theorem clBad_congr (c c' : CT) (y : Yy) (hc : ∀ y', rkf y'.2 < rkf y.2 → ∀ k, c k y' = c' k y')
    (k : Key τ) : (mk c).ClBad k y = (mk c').ClBad k y := by
  funext H x rho
  apply propext
  unfold Sys.ClBad
  refine and_congr Iff.rfl (or_congr Iff.rfl (or_congr ?_ Iff.rfl))
  refine and_congr Iff.rfl (and_congr Iff.rfl ?_)
  rw [rk_eq, rk_eq, rk_eq, rk_eq]
  exact and_congr_right fun hlt => viol_congr c c' H.y (hc _ hlt) k H.dg H.h x.nu
def cA : CT := (mk fun _ _ _ _ _ => False).ClBad
def cB : CT := (mk cA).ClBad
def cC : CT := (mk cB).ClBad
/-- the instance: its ClBad wire computes its own ClBad (L rounds of the rank recursion) -/
def s : Sys τ := mk cC
theorem clBad_fixpoint (k : Key τ) (y : Yy) : s.ClBad k y = cC k y := by
  refine clBad_congr cC cB y (fun y1 h1 k1 => ?_) k
  refine clBad_congr cB cA y1 (fun y2 h2 k2 => ?_) k1
  refine clBad_congr cA _ y2 (fun y3 h3 => ?_) k2
  have := rkf_rng y.2; have := rkf_rng y3.2; omega
theorem wf : s.WF k0 where
  P_ne y := ⟨_, rk_mem y.2⟩
  P_rng y n hn := ((PL_fact y.2).2 n hn).2
  le_refl _ := rfl
  le_trans _ _ _ h1 h2 := Eq.trans h1 h2
  fits_mono r r' d _ h1 _ h3 := by
    have h4 : depth d + r' ≤ 4 := h3
    show depth d + r ≤ 4
    omega
  cut_id r d h := if_pos h
  zc_fits := Nat.le_refl 4
  zero_d := rfl
  z_opens _ := rfl
  dg_opens _ := ⟨rfl, rfl⟩
  z_mem := List.mem_singleton.2 rfl
  U0_U1 u hu h2 := by
    have a := List.mem_singleton.1 hu; have b := List.mem_singleton.1 h2
    exact absurd (a.symm.trans b) (by decide : ¬ (1 : Fin 3) = 0)
  reads1 _ _ := ⟨fun h => absurd (List.mem_singleton.1 h) (by decide : ¬ (1 : Fin 3) = 0),
    fun h => absurd (List.mem_singleton.1 h) (by decide : ¬ (1 : Fin 3) = 0)⟩
  reads2 _ _ := ⟨List.mem_cons_self, List.mem_cons_self⟩
  rule1 g hg _ _ _ _ _ _ _ h := ⟨fun h0 => absurd (List.mem_singleton.2 h0) hg, h.2.1, h.2.2⟩
  sound0 _ _ _ _ H := (H (1 : Fin 3) (List.mem_singleton.2 rfl)).2.1 rfl
  sound1 _ _ _ _ H := (H (2 : Fin 3)
    (fun h => absurd (List.mem_singleton.1 h) (by decide : ¬ (2 : Fin 3) = 0))).2.2 rfl
  sound2 i _ y rho a H := by
    rw [clBad_fixpoint]; exact (H (0 : Fin 3) (List.mem_singleton.2 rfl)).1 rfl
  complWire i _ y rho a x b _ h0 h2 hc g hg := by
    have hg0 : g = (0 : Fin 3) := List.mem_singleton.1 hg
    subst hg0
    refine ⟨fun _ => ?_, fun h => absurd h (by decide : ¬ (0 : Fin 3) = 1),
      fun h => absurd h (by decide : ¬ (0 : Fin 3) = 2)⟩
    show cC _ y (hdOf (b (1 : Fin 3))) (auxOf (b (0 : Fin 3))) rho
    rw [h0 (1 : Fin 3) (List.mem_singleton.2 rfl), h2 (0 : Fin 3) (List.mem_singleton.2 rfl), ← clBad_fixpoint]
    exact hc
theorem dec_enc (i : ℕ) (x : Plain τ) (h : depth x.d + (i + 1) ≤ 4) : dec true (encP i x) = x := by
  have e : cutc (i + 1) x.d = x.d := if_pos h
  unfold encP
  rw [e]
  rfl
theorem e1 : s.DecCorrect k0 := by
  intro i f c _ _ hc hf
  have hc' : c = encP i (f (s.trunc i k0)) := hc
  rw [hc']
  exact dec_enc i _ hf
/-- witness for one child (yc, Dc) with the tableau of an accepted tau, no siblings -/
def wit0 (b : Bool) (yc : Yy) (Dc : ℕ → Fin 3 → Cell) : Wit τ :=
  ⟨b, true, fun _ => yc, fun _ => Dc, fun g => g, fun _ => (),
   fun _ _ => ⟨b, yc, Dc, true, false, 0, 0, fun _ => .zero, false, true⟩,
   fun _ => Dc, fun _ _ _ => (), fun _ _ => [], fun _ _ => Cell.zero, fun _ _ => ()⟩
noncomputable def hOf (y : Yy) (g : Fin 3) (b : Bool) (yc : Yy) (Dc : ℕ → Fin 3 → Cell) :
    ℕ → Fin 3 → Cell := fun i p => encP i (s.out y g (wit0 b yc Dc) i (s.trunc i k0) p)
noncomputable def wit (y : Yy) (g : Fin 3) (b : Bool) (yc : Yy) (Dc : ℕ → Fin 3 → Cell) : Wit τ :=
  { wit0 b yc Dc with oc := hOf y g b yc Dc }
theorem C_mk (y : Yy) (g : Fin 3) (b : Bool) (yc : Yy) (Dc : ℕ → Fin 3 → Cell)
    (hb : b = true → y.2 = 1 ∧ yc = y) (hm : yc.1 = y.1)
    (hD : ∀ r u, r ≤ 3 → depth (Dc r u) + r ≤ 4) : s.C y (hOf y g b yc Dc) g (wit y g b yc Dc) where
  base h := ⟨⟨rfl, (hb h).1⟩, (hb h).2⟩
  mrg _ := hm
  ent _ _ := ⟨rfl, rfl⟩
  cells _ _ r u _ h2 _ := ⟨hD r u h2, rfl⟩
  b0 _ := rfl
  b1 hg _ := ⟨k0, y, s.zrho, fun h0 => absurd (List.mem_singleton.2 h0) hg, fun _ => rfl,
    fun _ => Or.inr ⟨rfl, rfl⟩⟩
  c _ _ _ _ := ⟨rfl, rfl⟩

/-- the case reached in slot r(y) -/
noncomputable def caseOf (y : Yy) (g : Fin 3) (t : Wit τ) : Case τ :=
  s.unroll (s.trunc (s.rk true y) k0) (s.rk true y)
    (s.rootN (s.trunc (s.rk true y) k0) t g (s.rk true y)) (s.rk true y) 0 (s.clear true t ())
    (t.ys ()) (t.hs ())
/-- the hypotheses of c_core on y, h, g and t at a merge step, except DescentConds -/
def Hyp (y : Yy) (h : ℕ → Fin 3 → Cell) (g : Fin 3) (t : Wit τ) : Prop :=
  s.C y h g t ∧ (∀ g' ∈ s.G g, t.tb g' = s.Wir g') ∧ s.Bad k0.td y ∧ t.b = false
/-- the conclusion of c_core -/
def Concl (y : Yy) (g : Fin 3) (t : Wit τ) : Prop :=
  s.Con (s.trunc (s.rk k0.td y) k0) s.dg y g (s.Wir g) fun j =>
    s.Dec (s.rk k0.td y) (k0.S (s.rk k0.td y)) (t.oc (s.rk k0.td y) (s.pp g (s.Wir g) j))
theorem rks (td : Bool) (y : Yy) : s.rk td y = rkf y.2 := rk_eq _ _ _
def Dz : ℕ → Fin 3 → Cell := fun _ _ => .zero
theorem Dz_fit (r : ℕ) (u : Fin 3) (h : r ≤ 3) : depth (Dz r u) + r ≤ 4 := by
  show 0 + r ≤ 4
  omega
theorem cut_zero (r : ℕ) : cutc r Cell.zero = Cell.zero := by unfold cutc; split <;> rfl
/-- an object whose slot i encrypts X -/
def Dof (i : ℕ) (X : Arr τ) : ℕ → Fin 3 → Cell := fun r u => if r = i then encP i (X u) else .zero
theorem Dof_fit (i : ℕ) (X : Arr τ) (r : ℕ) (u : Fin 3) (h : r ≤ 3) : depth (Dof i X r u) + r ≤ 4 := by
  unfold Dof
  split
  · next e =>
    subst e
    show depth (cutc (r + 1) (X u).d) + 1 + r ≤ 4
    unfold cutc
    split
    · omega
    · show 0 + 1 + r ≤ 4
      omega
  · show 0 + r ≤ 4
    omega
def cst (a : Wd) (rho : (Fin 3 → Cell) × ℕ) : Arr τ := fun u => ⟨a, rho, (), rho.1 u⟩
theorem con_cst (k : Key τ) (y : Yy) (a : Wd) (rho : (Fin 3 → Cell) × ℕ)
    (h1 : s.ClBad k y (hdOf a) (auxOf a) rho) (h2 : a.dg = true) (h3 : a.pi = true)
    (h4 : ∀ u, depth (rho.1 u) + rho.2 ≤ 4) (g : Fin 3) :
    s.Con k s.dg y g g fun j => cst a rho (s.pp g g j) :=
  ⟨⟨fun _ => by rw [clBad_fixpoint] at h1; exact h1, fun _ => h2, fun _ => Or.inr ⟨h2, h3⟩⟩,
    fun _ => ⟨rfl, h4 _, rfl⟩⟩
theorem noViol (y : Yy) (X : Arr τ) (hr : rkf y.2 = 1) (hX : ∀ u, depth (X u).d + 2 ≤ 4)
    (hc : ∀ k g, k.td = true → s.Con k s.dg y g g fun j => X (s.pp g g j)) (nu : Nu τ) :
    ¬ s.Viol (s.trunc 2 k0) s.dg y (Dof 1 X) nu := by
  obtain ⟨g, e, pe, c, pa⟩ := nu
  unfold Sys.Viol
  rw [rks, hr]
  rintro ⟨⟨_, he⟩, ho, hn⟩
  have he' : e = g := he
  subst he'
  apply hn
  have : (fun j => s.Dec 1 ((s.trunc 2 k0).S 1) (c j)) = fun j => X (s.pp e e j) := by
    funext j
    have h1 : encP 1 (X (s.pp e e j)) = c j := (ho j).2
    rw [← h1]
    exact dec_enc 1 _ (hX _)
  show s.Con _ _ _ e e (fun j => s.Dec 1 ((s.trunc 2 k0).S 1) (c j))
  rw [this]
  exact hc _ _ rfl
theorem stage0 (y yc : Yy) (g : Fin 3) (X : Arr τ) (hr : rkf yc.2 = 1)
    (hX : ∀ u, depth (X u).d + 2 ≤ 4) :
    s.decA (s.trunc 2 k0) 1 (s.clear true (wit y g false yc (Dof 1 X)) ()) = X := by
  funext u
  show dec true (cutc 1 (Dof 1 X (s.rk true yc) u)) = X u
  rw [rks, hr]
  have : cutc 1 (Dof 1 X 1 u) = encP 1 (X u) := if_pos (Dof_fit 1 X 1 u (by omega))
  rw [this]
  exact dec_enc 1 _ (hX u)
theorem hyp_mk (y yc : Yy) (g : Fin 3) (Dc : ℕ → Fin 3 → Cell) (h1 : y.1 = true) (hm : yc.1 = y.1)
    (hD : ∀ r u, r ≤ 3 → depth (Dc r u) + r ≤ 4) :
    Hyp y (hOf y g false yc Dc) g (wit y g false yc Dc) :=
  ⟨C_mk y g false yc Dc (fun h => absurd h (by decide)) hm hD, fun _ _ => rfl, h1, rfl⟩
theorem d_mk (t t' : Fin 8) (h2 : rkf t ∉ PL t') (h3 : ∀ n ∈ PL t', rkf t < n → n ∈ PL t) :
    s.DescentConds true ((true, t) : Yy) ((true, t') : Yy) := by
  unfold Sys.DescentConds
  rw [rks]
  exact ⟨⟨rfl, rfl⟩, h2, h3⟩
/-- type-B array: base witness for (true, t=1) -/
def aB : Wd := ⟨true, (true, 1), Dz, true, false, 0, 0, fun _ => .zero, true, true⟩
def XB : Arr τ := cst aB s.zrho
/-- type-N array: nests the object (true, t=4) of rank 3, whose slot 3 encrypts XB -/
def aN : Wd := ⟨false, (true, 4), Dof 3 XB, true, false, 0, 0, fun _ => .zero, false, true⟩
def XN : Arr τ := cst aN (Dof 3 XB 3, 3)
theorem XB_con (t : Fin 8) (k : Key τ) (g : Fin 3) (hk : k.td = true) :
    s.Con k s.dg ((true, t) : Yy) g g fun j => XB (s.pp g g j) :=
  con_cst k (true, t) aB s.zrho ⟨hk.symm, Or.inl ⟨rfl, ⟨rfl, rfl⟩, rfl⟩⟩ rfl rfl (fun _ => Nat.le_refl 4) g
theorem XN_con (k : Key τ) (g : Fin 3) (hk : k.td = true) :
    s.Con k s.dg ((true, 5) : Yy) g g fun j => XN (s.pp g g j) := by
  refine con_cst k (true, 5) aN (Dof 3 XB 3, 3) ⟨hk.symm, Or.inr (Or.inr ⟨rfl, rfl, rfl, ?_, ?_⟩)⟩ rfl rfl
    (fun u => Dof_fit 3 XB 3 u (by omega)) g
  · rw [rks]
    have : ∀ n ∈ PL 4, n ∈ PL 5 ∧ ¬ n = rkf 5 := by decide
    exact this
  · rw [rks]; rfl
theorem XN_fit (u : Fin 3) : depth (XN u).d + 2 ≤ 4 := by
  have : depth (XN u).d + 3 ≤ 4 := Dof_fit 3 XB 3 u (by omega)
  omega
theorem nonvac_base (g : Fin 3) : ∃ y h t, s.C y h g t ∧ (∀ g' ∈ s.G g, t.tb g' = s.Wir g') ∧
    s.Bad k0.td y ∧ t.b = true :=
  ⟨(true, 1), _, _, C_mk (true, 1) g true (true, 1) Dz (fun _ => ⟨rfl, rfl⟩) rfl Dz_fit,
    fun _ _ => rfl, rfl, rfl⟩
/-- a held object of rank 1 that nests an object of rank 3 -/
theorem nonvac_held : s.Held k0 ((true, 5) : Yy) (Dof 1 XN) true (cst wz (Dof 1 XN 1, 1)) :=
  ⟨⟨rfl, rfl⟩, rfl, fun u => by rw [rks]; exact ⟨Dof_fit 1 XN 1 u (by omega), rfl⟩⟩
/-- NEST at stage 0: t = 5 over t' = 4 -/
theorem nonvac_nest0 (g : Fin 3) : ∃ y h t, Hyp y h g t ∧
    s.DescentConds k0.td y (t.ys (s.J k0.td y t.ys t.w)) ∧ caseOf y g t = .nest (s.clear true t ()) := by
  refine ⟨(true, 5), _, _, hyp_mk (true, 5) (true, 4) g (Dof 3 XB) rfl rfl (Dof_fit 3 XB),
    d_mk 5 4 (by decide) (by decide), ?_⟩
  unfold caseOf
  rw [rks]
  show s.unroll _ 1 _ (0 + 1) 0 _ ((true, 4) : Yy) _ = _
  rw [Sys.unroll, if_pos (by rw [rks]; decide)]
/-- NEST at stage 1 (Claim(0) => Claim(1) is used): t = 6 over t' = 5, which nests t'' = 4 -/
theorem nonvac_nest1 (g : Fin 3) : ∃ y h t, Hyp y h g t ∧
    s.DescentConds k0.td y (t.ys (s.J k0.td y t.ys t.w)) ∧ caseOf y g t = .nest XN := by
  refine ⟨(true, 6), _, _, hyp_mk (true, 6) (true, 5) g (Dof 1 XN) rfl rfl (Dof_fit 1 XN),
    d_mk 6 5 (by decide) (by decide), ?_⟩
  have hr : ∀ td, s.rk td ((true, 5) : Yy) = 1 := fun _ => rks _ _
  unfold caseOf
  rw [rks]
  show s.unroll (s.trunc 2 k0) 2 _ (1 + 1) 0 _ ((true, 5) : Yy) (Dof 1 XN) = _
  rw [Sys.unroll, hr, if_neg (by omega), if_neg (noViol _ XN rfl XN_fit XN_con _),
    stage0 _ _ g XN rfl XN_fit,
    if_neg (by rintro (h | h) <;> exact Bool.false_ne_true h)]
  show s.unroll _ 2 _ (0 + 1) _ _ ((true, 4) : Yy) _ = _
  rw [Sys.unroll, if_pos (by rw [rks]; decide)]
/-- CARRY of a base witness: t = 2 over t' = 1 -/
theorem nonvac_carry (g : Fin 3) : ∃ y h t, Hyp y h g t ∧
    s.DescentConds k0.td y (t.ys (s.J k0.td y t.ys t.w)) ∧ caseOf y g t = .carry XB := by
  refine ⟨(true, 2), _, _, hyp_mk (true, 2) (true, 1) g (Dof 1 XB) rfl rfl (Dof_fit 1 XB),
    d_mk 2 1 (by decide) (by decide), ?_⟩
  have hr : ∀ td, s.rk td ((true, 1) : Yy) = 1 := fun _ => rks _ _
  have hf : ∀ u, depth (XB u).d + 2 ≤ 4 := fun _ => (by decide : 0 + 2 ≤ 4)
  unfold caseOf
  rw [rks]
  show s.unroll (s.trunc 2 k0) 2 _ (1 + 1) 0 _ ((true, 1) : Yy) (Dof 1 XB) = _
  rw [Sys.unroll, hr, if_neg (by omega), if_neg (noViol _ XB rfl hf (XB_con 1) _),
    stage0 _ _ g XB rfl hf, if_pos (by exact Or.inl rfl)]
theorem gp_bad (sk : Bool) (r : ℕ) :
    ¬ depth (dec sk (cutc r .zero)).d + (dec sk (cutc r .zero)).rho.2 ≤ 4 := by
  rw [cut_zero]; exact (by decide : ¬ 0 + 5 ≤ 4)
theorem viol_leaf (k : Key τ) (y yc : Yy) (g : Fin 3) (i m : ℕ) :
    s.Viol k s.dg yc Dz (s.rootN k (wit y g false yc Dz) g i m
      (s.clear true (wit y g false yc Dz) ()) yc Dz) := by
  have hn : ¬ s.ConAt k (fun g => g) (s.clear true (wit y g false yc Dz) ()) yc g :=
    fun h => gp_bad (k.S (s.rk k.td yc)) (s.rk k.td yc) (h.2 0).2.1
  have hf : (s.G g).find? (fun g' => decide (¬ s.ConAt k (fun g => g)
      (s.clear true (wit y g false yc Dz) ()) yc g')) = some g :=
    List.find?_cons_of_pos (decide_eq_true hn)
  show s.Viol k s.dg yc Dz (s.leaf k (fun g => g) (fun _ => ()) g _ yc)
  unfold Sys.leaf
  rw [hf]
  refine ⟨⟨rfl, rfl⟩, fun j => ⟨?_, (cut_zero _).symm⟩, hn⟩
  show depth (cutc _ Cell.zero) + s.rk k.td yc ≤ 4
  rw [cut_zero, rks]
  have := rkf_rng yc.2
  show 0 + _ ≤ 4
  omega
/-- RECORD of a forged child (a real break): t = 2 over garbage at t' = 1 -/
theorem nonvac_record (g : Fin 3) : ∃ y h t nu, Hyp y h g t ∧
    s.DescentConds k0.td y (t.ys (s.J k0.td y t.ys t.w)) ∧ caseOf y g t = .record (s.clear true t ()) nu := by
  refine ⟨(true, 2), _, _, s.rootN (s.trunc 2 k0) (wit (true, 2) g false (true, 1) Dz) g 2 0
      (s.clear true (wit (true, 2) g false (true, 1) Dz) ()) (true, 1) Dz,
    hyp_mk (true, 2) (true, 1) g Dz rfl rfl Dz_fit, d_mk 2 1 (by decide) (by decide), ?_⟩
  unfold caseOf
  rw [rks]
  show s.unroll (s.trunc 2 k0) 2 (s.rootN (s.trunc 2 k0) _ g 2) (1 + 1) 0 _ ((true, 1) : Yy) Dz = _
  rw [Sys.unroll, if_neg (by rw [rks]; decide), if_pos (viol_leaf _ _ _ g 2 0)]
theorem nonvac_break : ∃ y h pi nu, s.Break k0 y h pi nu :=
  ⟨(true, 1), Dz, true, _, ⟨rfl, rfl⟩, rfl, viol_leaf k0 (true, 2) (true, 1) 0 2 0⟩
theorem out_a (k : Key τ) (y yc : Yy) (p : Fin 3) :
    (s.out y (0 : Fin 3) (wit0 false yc Dz) 1 k p).a =
      s.bit k y (bits (s.clear k.td (wit0 false yc Dz) ())) ⟨false, s.aux0.nu, s.aux0.w0⟩
        (s.clear k.td (wit0 false yc Dz) () s.z).rho p := by
  unfold Sys.out
  rw [if_neg (by exact Bool.false_ne_true)]
  show (s.outOf k 1 y (s.unroll k 1 _ (0 + 1) 0 (s.clear k.td (wit0 false yc Dz) ()) yc _) p).a = _
  rw [Sys.unroll, if_pos (by rw [rks]; exact (rkf_rng _).1)]
  show (if _ then _ else _ : Plain τ).a = _
  rw [if_pos (by exact (by decide : 0 + (1 + 1) ≤ 4))]
theorem ctl (t t' : Fin 8) (h1 : rkf t = 1) (hn : ¬ (rkf t' ∈ PL t ∧ ¬ rkf t' = 1)) :
    ¬ Concl (true, t) 0 (wit (true, t) 0 false (true, t') Dz) := by
  have hr : ∀ td, s.rk td ((true, t) : Yy) = 1 := fun _ => (rks _ _).trans h1
  unfold Concl
  rw [hr]
  intro h
  have h0 : cC (s.trunc 1 k0) (true, t)
      (hdOf (s.out (true, t) (0 : Fin 3) (wit0 false (true, t') Dz) 1 (s.trunc 1 k0) (1 : Fin 3)).a)
      (auxOf (s.out (true, t) (0 : Fin 3) (wit0 false (true, t') Dz) 1 (s.trunc 1 k0) (0 : Fin 3)).a)
      _ := h.1.1 rfl
  rw [out_a, out_a, ← clBad_fixpoint] at h0
  unfold Sys.bit at h0
  have n1 : ¬ (1 : Fin 3) ∈ s.U2 :=
    fun h => absurd (List.mem_singleton.1 h) (by decide : ¬ (1 : Fin 3) = 0)
  have n0 : (0 : Fin 3) ∈ s.U2 := List.mem_singleton.2 rfl
  rw [if_neg n1, if_pos n0] at h0
  rcases h0.2 with ⟨hb, _⟩ | ⟨_, hb, _⟩ | ⟨_, _, _, hs, _⟩
  · exact Bool.false_ne_true hb
  · exact Bool.false_ne_true hb
  · rw [hr] at hs
    exact hn (hs (rk_mem t'))
/-- control: every hypothesis of c_core holds except (D2), and its conclusion fails -/
theorem ctl_leastRank : s.WF k0 ∧ s.DecCorrect k0 ∧ ∃ y h g t, Hyp y h g t ∧
    (s.Bad k0.td (t.ys (s.J k0.td y t.ys t.w)) ∧ s.le k0.td (t.ys (s.J k0.td y t.ys t.w)) y) ∧
    (∀ n ∈ s.P k0.td (t.ys (s.J k0.td y t.ys t.w)), s.rk k0.td y < n → n ∈ s.P k0.td y) ∧ ¬ Concl y g t :=
  ⟨wf, e1, (true, 1), _, 0, _, hyp_mk (true, 1) (true, 1) 0 Dz rfl rfl Dz_fit, ⟨rfl, rfl⟩,
    fun _ hn _ => hn, ctl 1 1 rfl (by decide)⟩
/-- control: every hypothesis of c_core holds except (D3), and its conclusion fails -/
theorem ctl_DRankAbove : s.WF k0 ∧ s.DecCorrect k0 ∧ ∃ y h g t, Hyp y h g t ∧
    (s.Bad k0.td (t.ys (s.J k0.td y t.ys t.w)) ∧ s.le k0.td (t.ys (s.J k0.td y t.ys t.w)) y) ∧
    s.rk k0.td y ∉ s.P k0.td (t.ys (s.J k0.td y t.ys t.w)) ∧ ¬ Concl y g t :=
  ⟨wf, e1, (true, 1), _, 0, _, hyp_mk (true, 1) (true, 2) 0 Dz rfl rfl Dz_fit, ⟨rfl, rfl⟩,
    by show s.rk true _ ∉ _; rw [rks]; exact (by decide : rkf 1 ∉ PL 2), ctl 1 2 rfl (by decide)⟩

theorem decA_held : s.decA k0 1 (cst wz (Dof 1 XN 1, 1)) = XN := by
  funext u
  show dec true (cutc 1 (Dof 1 XN 1 u)) = XN u
  have : cutc 1 (Dof 1 XN 1 u) = encP 1 (XN u) := if_pos (Dof_fit 1 XN 1 u (by omega))
  rw [this]
  exact dec_enc 1 _ (XN_fit u)
theorem decA_XN : s.decA k0 3 XN = XB := by
  funext u
  show dec true (cutc 3 (Dof 3 XB 3 u)) = XB u
  have : cutc 3 (Dof 3 XB 3 u) = encP 3 (XB u) := if_pos (Dof_fit 3 XB 3 u (by omega))
  rw [this]
  exact dec_enc 3 _ (Nat.le_refl 4)
/-- Ext on the held object: one N round (rank 1 -> 3), then the base witness -/
theorem nonvac_ext : s.ext k0 s.L ((true, 5) : Yy) (Dof 1 XN) true (cst wz (Dof 1 XN 1, 1)) =
    .base ((true, 1) : Yy) true := by
  have h5 : ∀ td, s.rk td ((true, 5) : Yy) = 1 := fun _ => rks _ _
  have h4 : ∀ td, s.rk td ((true, 4) : Yy) = 3 := fun _ => rks _ _
  have c5 : ¬ ∃ g, ¬ s.ConAt k0 s.Wir (cst wz (Dof 1 XN 1, 1)) ((true, 5) : Yy) g := by
    rintro ⟨g, hg⟩
    apply hg
    unfold Sys.ConAt
    rw [h5, decA_held]
    exact XN_con _ g rfl
  have c4 : ¬ ∃ g, ¬ s.ConAt k0 s.Wir XN ((true, 4) : Yy) g := by
    rintro ⟨g, hg⟩
    apply hg
    unfold Sys.ConAt
    rw [h4, decA_XN]
    exact XB_con 4 _ g rfl
  show s.ext k0 (2 + 1) _ _ _ _ = _
  rw [Sys.ext, dif_neg c5, h5, decA_held, if_neg (by exact Bool.false_ne_true),
    if_neg (by exact Bool.false_ne_true)]
  show s.ext k0 (1 + 1) ((true, 4) : Yy) _ _ XN = _
  rw [Sys.ext, dif_neg c4, h4, decA_XN, if_pos (by exact rfl)]
  rfl

/-- type-R array: records the garbage object (true, t=1) -/
def aR : Wd := ⟨false, (true, 1), Dz, true, true, 0, 0, fun _ => .zero, false, true⟩
def XR : Arr τ := cst aR s.zrho
theorem XR_con (k : Key τ) (g : Fin 3) (hk : k.td = true) :
    s.Con k s.dg ((true, 2) : Yy) g g fun j => XR (s.pp g g j) := by
  refine con_cst k (true, 2) aR s.zrho ⟨hk.symm, Or.inr (Or.inl ⟨rfl, rfl, ?_, ⟨rfl, rfl⟩,
    fun j => ⟨?_, rfl⟩, fun h => ?_⟩)⟩ rfl rfl (fun _ => Nat.le_refl 4) g
  · rw [rks, rks]; exact (by decide : rkf 1 < rkf 2)
  · rw [rks]; exact (by decide : 0 + rkf 1 ≤ 4)
  · exact (by decide : ¬ 0 + 5 ≤ 4) (h.2 0).2.1
theorem noViolR (nu : Nu τ) : ¬ s.Viol (s.trunc 3 k0) s.dg ((true, 2) : Yy) (Dof 2 XR) nu := by
  have hr : ∀ td, s.rk td ((true, 2) : Yy) = 2 := fun _ => rks _ _
  obtain ⟨g, e, pe, c, pa⟩ := nu
  unfold Sys.Viol
  rw [hr]
  rintro ⟨⟨_, he⟩, ho, hn⟩
  have he' : e = g := he
  subst he'
  apply hn
  have : (fun j => s.Dec 2 ((s.trunc 3 k0).S 2) (c j)) = fun j => XR (s.pp e e j) := by
    funext j
    have h1 : encP 2 (XR (s.pp e e j)) = c j := (ho j).2
    rw [← h1]
    exact dec_enc 2 _ (by decide : 0 + (2 + 1) ≤ 4)
  show s.Con _ _ _ e e (fun j => s.Dec 2 ((s.trunc 3 k0).S 2) (c j))
  rw [this]
  exact XR_con _ _ rfl
/-- CARRY of a record: t = 4 over t' = 2, whose slot 2 records a break at t'' = 1 -/
theorem nonvac_carryR (g : Fin 3) : ∃ y h t, Hyp y h g t ∧
    s.DescentConds k0.td y (t.ys (s.J k0.td y t.ys t.w)) ∧ caseOf y g t = .carry XR := by
  refine ⟨(true, 4), _, _, hyp_mk (true, 4) (true, 2) g (Dof 2 XR) rfl rfl (Dof_fit 2 XR),
    d_mk 4 2 (by decide) (by decide), ?_⟩
  have hr : ∀ td, s.rk td ((true, 2) : Yy) = 2 := fun _ => rks _ _
  have st : s.decA (s.trunc 3 k0) 2
      (s.clear true (wit (true, 4) g false (true, 2) (Dof 2 XR)) ()) = XR := by
    funext u
    show dec true (cutc 2 (Dof 2 XR (s.rk true ((true, 2) : Yy)) u)) = XR u
    rw [hr]
    have : cutc 2 (Dof 2 XR 2 u) = encP 2 (XR u) := if_pos (Dof_fit 2 XR 2 u (by omega))
    rw [this]
    exact dec_enc 2 _ (by decide : 0 + (2 + 1) ≤ 4)
  unfold caseOf
  rw [rks]
  show s.unroll (s.trunc 3 k0) 3 _ (2 + 1) 0 _ ((true, 2) : Yy) (Dof 2 XR) = _
  rw [Sys.unroll, hr, if_neg (by omega), if_neg (noViolR _), st, if_pos (by exact Or.inr rfl)]
/-- Hyp, Concl and caseOf are exactly c_core's hypotheses, conclusion and the case inside out -/
theorem concl_of {y h g t} (H : Hyp y h g t) (D : s.DescentConds k0.td y (t.ys (s.J k0.td y t.ys t.w))) :
    Concl y g t := Sys.c_core wf e1 H.1 H.2.1 H.2.2.1 fun _ => D
theorem out_case {y g} {t : Wit τ} (hb : t.b = false) :
    s.out y g t (s.rk true y) (s.trunc (s.rk true y) k0) =
      s.outOf (s.trunc (s.rk true y) k0) (s.rk true y) y (caseOf y g t) := by
  unfold Sys.out
  rw [if_neg (by rw [hb]; exact Bool.false_ne_true)]
  rfl
/-- keys matter: the zero key held by k_i at rank >= i does not decrypt -/
theorem key_matters (i : ℕ) (x : Plain τ) : s.Dec i ((s.trunc i k0).S i) (encP i x) = gp := by
  have : (s.trunc i k0).S i = false := if_neg (Nat.lt_irrefl i)
  rw [this]
  rfl
/-- all hypotheses of c_break hold together (binding roots: the closure error is what occurs) -/
theorem nonvac_cbreak : ∃ y h t, ∃ nu : Nu τ, s.C y h nu.g t ∧ s.Bad k0.td y ∧ s.Viol k0 s.dg y h nu := by
  have hr : ∀ td, s.rk td ((true, 1) : Yy) = 1 := fun _ => rks _ _
  have hn := ctl 1 1 rfl (by decide)
  refine ⟨(true, 1), hOf (true, 1) 0 false (true, 1) Dz, wit (true, 1) 0 false (true, 1) Dz,
    ⟨(0 : Fin 3), (0 : Fin 3), (), fun j => hOf (true, 1) 0 false (true, 1) Dz 1 (s.pp (0 : Fin 3) (0 : Fin 3) j),
      fun _ => ()⟩, (hyp_mk (true, 1) (true, 1) 0 Dz rfl rfl Dz_fit).1, rfl, ?_⟩
  unfold Concl at hn
  unfold Sys.Viol
  rw [hr] at hn ⊢
  exact ⟨⟨rfl, rfl⟩, fun j => ⟨Dof_fit 1 (fun p => s.out (true, 1) (0 : Fin 3)
    (wit0 false (true, 1) Dz) 1 (s.trunc 1 k0) p) 1 _ (by omega), rfl⟩, hn⟩

/-- control: on an honest, accepted base object, every hypothesis of ext_ok holds except Bad(y), and its conclusion fails -/
theorem ctl_bad : s.WF k0 ∧ s.DecCorrect k0 ∧ ∃ y h t X, s.C y h (0 : Fin 3) t ∧ t.b = true ∧ s.V s.dg y h true ∧
    (∀ u, s.fits (s.rk k0.td y) (X u).d ∧ s.opens (h (s.rk k0.td y)) u (X u).d (X u).pa) ∧
    ¬ s.ResOK k0 y (s.ext k0 s.L y h true X) := by
  have hr : ∀ td, s.rk td ((false, 1) : Yy) = 1 := fun _ => rks _ _
  have hf : ∀ u, depth (hOf (false, 1) 0 true (false, 1) Dz 1 u) + 1 ≤ 4 := fun u =>
    Dof_fit 1 (fun p => s.out (false, 1) (0 : Fin 3) (wit0 true (false, 1) Dz) 1 (s.trunc 1 k0) p)
      1 u (by omega)
  refine ⟨wf, e1, (false, 1), hOf (false, 1) 0 true (false, 1) Dz, wit (false, 1) 0 true (false, 1) Dz,
    cst wz (hOf (false, 1) 0 true (false, 1) Dz 1, 1),
    C_mk (false, 1) 0 true (false, 1) Dz (fun _ => ⟨rfl, rfl⟩) rfl Dz_fit, rfl, ⟨rfl, rfl⟩,
    fun u => by rw [hr]; exact ⟨hf u, rfl⟩, ?_⟩
  have c : ∃ g, ¬ s.ConAt k0 s.Wir (cst wz (hOf (false, 1) 0 true (false, 1) Dz 1, 1))
      ((false, 1) : Yy) g := by
    refine ⟨(0 : Fin 3), ?_⟩
    unfold Sys.ConAt
    rw [hr]
    intro hc
    have h0 : cC (s.trunc 1 k0) (false, 1)
        (hdOf (dec true (cutc 1 (hOf (false, 1) 0 true (false, 1) Dz 1 1))).a) _ _ := hc.1.1 rfl
    rw [← clBad_fixpoint] at h0
    have h1 : (dec true (cutc 1 (hOf (false, 1) 0 true (false, 1) Dz 1 1))).a.y.1 = true := h0.1
    have e : cutc 1 (hOf (false, 1) 0 true (false, 1) Dz 1 1) =
        hOf (false, 1) 0 true (false, 1) Dz 1 1 := if_pos (hf 1)
    rw [e] at h1
    have h2 : (s.bit (s.trunc 1 k0) (false, 1) ((wit0 true (false, 1) Dz).Wj ())
        ⟨false, s.aux0.nu, true⟩ s.zrho (1 : Fin 3)).y.1 = true := h1
    have n1 : ¬ (1 : Fin 3) ∈ s.U2 :=
      fun h => absurd (List.mem_singleton.1 h) (by decide : ¬ (1 : Fin 3) = 0)
    unfold Sys.bit at h2
    rw [if_neg n1] at h2
    exact Bool.false_ne_true h2
  show ¬ s.ResOK k0 _ (s.ext k0 (2 + 1) _ _ _ _)
  rw [Sys.ext, dif_pos c]
  exact fun h => Bool.false_ne_true h.2.1

end NonvacuityRuns

namespace DescentGeneric
set_option linter.deprecated false
/-! The word-level instance for EVERY descent system: WF, DecCorrect, and C is satisfiable at every step. -/
structure DS where
  (Y W Td Ch : Type)
  y0 : Y
  w0 : W
  c1 : Ch
  L : ℕ
  Base : Y → W → Prop
  Mrg : Y → (Ch → Y) → W → Prop
  Bad : Td → Y → Prop
  J : Td → Y → (Ch → Y) → W → Ch
  le : Td → Y → Y → Prop
  P : Td → Y → Set ℕ
  td : Td
structure DS.OK (D : DS) : Prop where
  P_ne : ∀ y, (D.P D.td y).Nonempty
  P_rng : ∀ y, ∀ n ∈ D.P D.td y, 1 ≤ n ∧ n ≤ D.L
  le_refl : ∀ y, D.le D.td y y
  le_trans : ∀ a b c, D.le D.td a b → D.le D.td b c → D.le D.td a c
inductive Cell (Y W : Type)
  | zero
  | enc (key be : Bool) (y : Y) (h : ℕ → Fin 3 → Cell Y W) (dg isR : Bool) (g e : Fin 3)
      (c : Fin 4 → Cell Y W) (w0 : W) (pi : Bool) (root : Fin 3 → Cell Y W) (rr : ℕ) (d : Cell Y W)
structure Wd (Y W : Type) where
  be : Bool
  y : Y
  h : ℕ → Fin 3 → Cell Y W
  dg : Bool
  isR : Bool
  g : Fin 3
  e : Fin 3
  c : Fin 4 → Cell Y W
  w0 : W
  pi : Bool
def depth {Y W : Type} : Cell Y W → ℕ
  | .zero => 0
  | .enc _ _ _ _ _ _ _ _ _ _ _ _ _ d => depth d + 1
variable (D : DS)
abbrev Ce := Cell D.Y D.W
@[reducible] def τ : Ty :=
  { Y := D.Y, W := D.W, Td := D.Td, Sk := Bool, Pos := Fin 3, A := Wd D.Y D.W, E := Fin 3,
    Cell := Ce D, Root := Fin 3 → Ce D, Path := Unit, Dg := Bool, DPath := Unit, Pi := Bool,
    Ch := D.Ch }
def cutc (r : ℕ) (d : Ce D) : Ce D := if depth d + r ≤ D.L + 1 then d else .zero
def wz : Wd D.Y D.W :=
  ⟨false, D.y0, fun _ _ => .zero, false, false, 0, 0, fun _ => .zero, D.w0, false⟩
def gp : Plain (τ D) := ⟨wz D, (fun _ => Cell.zero, D.L + 2), (), Cell.zero⟩
def encP (i : ℕ) (x : Plain (τ D)) : Ce D :=
  .enc true x.a.be x.a.y x.a.h x.a.dg x.a.isR x.a.g x.a.e x.a.c x.a.w0 x.a.pi x.rho.1 x.rho.2
    (cutc D (i + 1) x.d)
def dec (sk : Bool) : Ce D → Plain (τ D)
  | .zero => gp D
  | .enc key be y h dg isR g e c w pi root rr d =>
    if key = sk then ⟨⟨be, y, h, dg, isR, g, e, c, w, pi⟩, (root, rr), (), d⟩ else gp D
def hdOf (a : Wd D.Y D.W) : Hd (τ D) := ⟨a.be, a.y, a.h, a.dg⟩
def auxOf (a : Wd D.Y D.W) : Aux (τ D) := ⟨a.isR, ⟨a.g, a.e, (), a.c, fun _ => ()⟩, a.w0⟩
def encAux (x : Aux (τ D)) : Wd D.Y D.W :=
  ⟨false, D.y0, fun _ _ => .zero, false, x.isR, x.nu.g, x.nu.e, x.nu.c, x.w0, false⟩
def k0 : Key (τ D) := ⟨D.td, fun _ => true⟩
abbrev CT := Key (τ D) → D.Y → Hd (τ D) → Aux (τ D) → (Fin 3 → Ce D) × ℕ → Prop
def mk (c : CT D) : Sys (τ D) where
  L := D.L
  Base := D.Base
  Mrg := D.Mrg
  Bad := D.Bad
  J := D.J
  le := D.le
  P := D.P
  c1 := D.c1
  sk0 := false
  Dec _ sk d := dec D sk d
  Enc i f d := d = encP D i (f ⟨D.td, fun j => if j < i then true else false⟩)
  fits r d := depth d + r ≤ D.L + 1
  cut := cutc D
  opens rt p d _ := rt p = d
  opensD dg g e _ := dg = true ∧ e = g
  zc := Cell.zero
  zroot := fun _ => Cell.zero
  zpa := fun _ => ()
  zero := gp D
  V dg _ _ pi := dg = true ∧ pi = true
  pu _ := (1 : Fin 3)
  pv _ := (1 : Fin 3)
  z := (0 : Fin 3)
  obeys k dg y rho e a u _ := (e = (0 : Fin 3) → c k y (hdOf D u) (auxOf D a) rho) ∧
    (e = (1 : Fin 3) → a.dg = dg) ∧ (e = (2 : Fin 3) → u.be = true ∨ (u.dg = true ∧ a.pi = true))
  Wir g := g
  Wpa _ := ()
  dg := true
  U0 := [(1 : Fin 3)]
  U2 := [(0 : Fin 3)]
  hd a := hdOf D (a (1 : Fin 3))
  pi a := (a (2 : Fin 3)).pi
  aux a := auxOf D (a (0 : Fin 3))
  wire2 _ _ _ x _ _ := encAux D x
  aux0 := auxOf D (wz D)
theorem viol_congr (c c' : CT D) (y : D.Y) (k : Key (τ D))
    (hc : ∀ k' : Key (τ D), k'.td = k.td → c k' y = c' k' y) (dg : Bool)
    (h : ℕ → Fin 3 → Ce D) (nu : Nu (τ D)) :
    (mk D c).Viol k dg y h nu ↔ (mk D c').Viol k dg y h nu := by
  have e : ∀ k' : Key (τ D), k'.td = k.td → (mk D c).obeys k' dg y = (mk D c').obeys k' dg y := by
    intro k' hk; funext rho e a u v
    show ((_ → c k' y _ _ _) ∧ _) = ((_ → c' k' y _ _ _) ∧ _)
    rw [hc k' hk]
  unfold Sys.Viol Sys.Con
  rw [e ((mk D c).trunc ((mk D c).rk k.td y) k) rfl]
  exact Iff.rfl
theorem clBad_congr (c c' : CT D) (y : D.Y) (k : Key (τ D))
    (hc : ∀ y', sInf (D.P k.td y') < sInf (D.P k.td y) → ∀ k' : Key (τ D), k'.td = k.td →
      c k' y' = c' k' y') : (mk D c).ClBad k y = (mk D c').ClBad k y := by
  funext H x rho
  apply propext
  unfold Sys.ClBad
  refine and_congr Iff.rfl (or_congr Iff.rfl (or_congr ?_ Iff.rfl))
  refine and_congr Iff.rfl (and_congr Iff.rfl ?_)
  exact and_congr_right fun hlt => viol_congr D c c' H.y k (hc _ hlt) H.dg H.h x.nu
def cN : ℕ → CT D
  | 0 => fun _ _ _ _ _ => False
  | n + 1 => (mk D (cN n)).ClBad
theorem cN_stab : ∀ (n : ℕ) (k : Key (τ D)) (y : D.Y), sInf (D.P k.td y) < n →
    cN D n k y = cN D (n + 1) k y
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, k, y, h => clBad_congr D (cN D n) (cN D (n + 1)) y k fun y' h' k' hk =>
      cN_stab n k' y' (by rw [hk]; omega)
def s : Sys (τ D) := mk D (cN D (D.L + 1))
variable {D}
theorem clBad_fixpoint (ok : D.OK) (k : Key (τ D)) (hk : k.td = D.td) (y : D.Y) :
    (s D).ClBad k y = cN D (D.L + 1) k y := by
  refine (cN_stab D (D.L + 1) k y ?_).symm
  rw [hk]
  have := (ok.P_rng y _ (Nat.sInf_mem (ok.P_ne y))).2
  omega
theorem wf (ok : D.OK) : (s D).WF (k0 D) where
  P_ne := ok.P_ne
  P_rng := ok.P_rng
  le_refl := ok.le_refl
  le_trans := ok.le_trans
  fits_mono r r' d _ h1 _ h3 := by
    have h4 : depth d + r' ≤ D.L + 1 := h3
    show depth d + r ≤ D.L + 1
    omega
  cut_id r d h := if_pos h
  zc_fits := Nat.le_of_eq (Nat.zero_add _)
  zero_d := rfl
  z_opens _ := rfl
  dg_opens _ := ⟨rfl, rfl⟩
  z_mem := List.mem_singleton.2 rfl
  U0_U1 u hu h2 := by
    have a := List.mem_singleton.1 hu; have b := List.mem_singleton.1 h2
    exact absurd (a.symm.trans b) (by decide : ¬ (1 : Fin 3) = 0)
  reads1 _ _ := ⟨fun h => absurd (List.mem_singleton.1 h) (by decide : ¬ (1 : Fin 3) = 0),
    fun h => absurd (List.mem_singleton.1 h) (by decide : ¬ (1 : Fin 3) = 0)⟩
  reads2 _ _ := ⟨List.mem_cons_self, List.mem_cons_self⟩
  rule1 g hg _ _ _ _ _ _ _ h := ⟨fun h0 => absurd (List.mem_singleton.2 h0) hg, h.2.1, h.2.2⟩
  sound0 _ _ _ _ H := (H (1 : Fin 3) (List.mem_singleton.2 rfl)).2.1 rfl
  sound1 _ _ _ _ H := (H (2 : Fin 3)
    (fun h => absurd (List.mem_singleton.1 h) (by decide : ¬ (2 : Fin 3) = 0))).2.2 rfl
  sound2 i _ y rho a H := by
    rw [clBad_fixpoint ok ((s D).trunc i (k0 D)) rfl]
    exact (H (0 : Fin 3) (List.mem_singleton.2 rfl)).1 rfl
  complWire i _ y rho a x b _ h0 h2 hc g hg := by
    have hg0 : g = (0 : Fin 3) := List.mem_singleton.1 hg
    subst hg0
    refine ⟨fun _ => ?_, fun h => absurd h (by decide : ¬ (0 : Fin 3) = 1),
      fun h => absurd h (by decide : ¬ (0 : Fin 3) = 2)⟩
    show cN D (D.L + 1) _ y (hdOf D (b (1 : Fin 3))) (auxOf D (b (0 : Fin 3))) rho
    rw [h0 (1 : Fin 3) (List.mem_singleton.2 rfl), h2 (0 : Fin 3) (List.mem_singleton.2 rfl),
      ← clBad_fixpoint ok ((s D).trunc i (k0 D)) rfl]
    exact hc
theorem dec_enc (i : ℕ) (x : Plain (τ D)) (h : depth x.d + (i + 1) ≤ D.L + 1) :
    dec D true (encP D i x) = x := by
  have e : cutc D (i + 1) x.d = x.d := if_pos h
  unfold encP
  rw [e]
  rfl
theorem e1 : (s D).DecCorrect (k0 D) := by
  intro i f c _ _ hc hf
  have hc' : c = encP D i (f ((s D).trunc i (k0 D))) := hc
  rw [hc']
  exact dec_enc i _ hf
def wit0 (b : Bool) (w : D.W) (ys : D.Ch → D.Y) (Dc : D.Ch → ℕ → Fin 3 → Ce D)
    (sib : ℕ → ℕ → List (Bool × Nu (τ D))) : Wit (τ D) :=
  ⟨b, w, ys, Dc, fun g => g, fun _ => (),
   fun j _ => ⟨b, ys j, Dc j, true, false, 0, 0, fun _ => .zero, D.w0, true⟩,
   Dc, fun _ _ _ => (), sib, fun _ _ => Cell.zero, fun _ _ => ()⟩
noncomputable def hOf (y : D.Y) (g : Fin 3) (t : Wit (τ D)) : ℕ → Fin 3 → Ce D :=
  fun i p => encP D i ((s D).out y g t i ((s D).trunc i (k0 D)) p)
noncomputable def wit (y : D.Y) (g : Fin 3) (b : Bool) (w : D.W) (ys : D.Ch → D.Y)
    (Dc : D.Ch → ℕ → Fin 3 → Ce D) (sib : ℕ → ℕ → List (Bool × Nu (τ D))) : Wit (τ D) :=
  { wit0 b w ys Dc sib with oc := hOf y g (wit0 b w ys Dc sib) }
/-- C is satisfiable at every Base or Mrg step, every g, any fitting child cells, any siblings -/
theorem C_mk (y : D.Y) (g : Fin 3) (b : Bool) (w : D.W) (ys : D.Ch → D.Y)
    (Dc : D.Ch → ℕ → Fin 3 → Ce D) (sib : ℕ → ℕ → List (Bool × Nu (τ D)))
    (hb : b = true → D.Base y w ∧ ys D.c1 = y) (hm : b = false → D.Mrg y ys w)
    (hD : ∀ j r u, r ≤ D.L → depth (Dc j r u) + r ≤ D.L + 1) :
    (s D).C y (hOf y g (wit0 b w ys Dc sib)) g (wit y g b w ys Dc sib) where
  base := hb
  mrg := hm
  ent _ _ := ⟨rfl, rfl⟩
  cells _ j r u _ h2 _ := ⟨hD j r u h2, rfl⟩
  b0 _ := rfl
  b1 hg _ := ⟨k0 D, y, (s D).zrho, fun h0 => absurd (List.mem_singleton.2 h0) hg, fun _ => rfl,
    fun _ => Or.inr ⟨rfl, rfl⟩⟩
  c _ _ _ _ := ⟨rfl, rfl⟩
/-- existential form for a merge step: witness with the given (ys, w), true entries -/
theorem C_ex (y : D.Y) (g : Fin 3) (w : D.W) (ys : D.Ch → D.Y) (hm : D.Mrg y ys w) :
    ∃ h t, (s D).C y h g t ∧ t.b = false ∧ t.ys = ys ∧ t.w = w ∧ t.tb = (s D).Wir :=
  ⟨_, _, C_mk y g false w ys (fun _ _ _ => Cell.zero) (fun _ _ => [])
    (fun h => absurd h Bool.false_ne_true) (fun _ => hm)
    (fun _ r _ h => by show 0 + r ≤ D.L + 1; omega), rfl, rfl, rfl, rfl⟩
theorem held_ex (ok : D.OK) (y : D.Y) (hb : D.Bad D.td y) : ∃ h pi X, (s D).Held (k0 D) y h pi X :=
  ⟨fun _ _ => Cell.zero, true, fun _ => gp D, ⟨rfl, rfl⟩, hb, fun _ => ⟨by
    have := (ok.P_rng y _ (Nat.sInf_mem (ok.P_ne y))).2
    show 0 + sInf (D.P D.td y) ≤ D.L + 1
    omega, rfl⟩⟩
end DescentGeneric

/-! ### the hypotheses of the compiled soundness theorems on the word-level instance -/
namespace DeterministicCore.CoreInstances
open NonvacuityRuns
def addr : Fin 3 → List Bool := ![[false, false], [true, false], [false, true]]
def pos : List Bool → Fin 3
  | [true, false] => 1
  | [false, true] => 2
  | _ => 0
noncomputable def ev : Ev NonvacuityRuns.τ := idealEv NonvacuityRuns.s k0 encP 2 addr pos
theorem addr_ok : ∀ g : Fin 3, pos (addr g) = g ∧ (addr g).length = 2 := by decide
theorem loc : Loc NonvacuityRuns.s :=
  ⟨fun _ _ h => congrArg hdOf (h (1 : Fin 3) (List.mem_singleton.2 rfl)),
   fun _ _ h => congrArg auxOf (h (0 : Fin 3) (List.mem_singleton.2 rfl)),
   fun _ _ _ _ _ _ _ => rfl, NonvacuityRuns.wf.z_mem, NonvacuityRuns.wf.U0_U1⟩
theorem decEv_ok : DecCorrectEv NonvacuityRuns.s ev k0 () := idealEv_decCorrect NonvacuityRuns.s k0 encP 2 addr pos (fun i x _ _ h => dec_enc i x h)
theorem enc_fit (i : ℕ) (x : Plain NonvacuityRuns.τ) (b : i ≤ 3) : depth (encP i x) + i ≤ 4 := by
  have := Dof_fit i (fun _ => x) i 0 b
  simpa [Dof] using this
theorem tools : Tools NonvacuityRuns.s ev (fun D => D) (fun _ _ => ()) where
  tree _ _ := rfl
  addr := addr_ok
  dg := NonvacuityRuns.wf.dg_opens
  len i _ _ _ _ _ _ b := enc_fit i _ b
  tab y h _ _ := ⟨fun _ => ⟨false, y, h, true, false, 0, 0, fun _ => .zero, false, true⟩, rfl,
    fun _ hg => ⟨k0, y, NonvacuityRuns.s.zrho, fun h0 => absurd (List.mem_singleton.2 h0) hg, fun _ => rfl,
      fun _ => Or.inr ⟨rfl, rfl⟩⟩⟩
  zfit i _ h := by
    have : i ≤ 3 := h
    show NonvacuityRuns.depth .zero + i ≤ 4
    simp only [NonvacuityRuns.depth]; omega
  tabB y := ⟨fun _ => ⟨true, y, Dz, true, false, 0, 0, fun _ => .zero, false, true⟩, rfl,
    fun _ hg => ⟨k0, y, NonvacuityRuns.s.zrho, fun h0 => absurd (List.mem_singleton.2 h0) hg, fun _ => rfl,
      fun _ => Or.inl rfl⟩⟩
  arg _ h _ := ⟨h, true, fun _ _ _ => rfl, rfl, rfl⟩
/-- Prove at t = 1 gives a Check-valid child, so the hypotheses of completeness_maul hold for t = 2 -/
theorem nonvac_merge_inputs : ∃ h pi D, Check NonvacuityRuns.s (fun D => D) ((true, 1) : Yy) h pi D ∧
    NonvacuityRuns.s.Mrg ((true, 2) : Yy) (fun _ => ((true, 1) : Yy)) true := by
  obtain ⟨t, _, _, _, _, h, pi, c⟩ :=
    completeness_prove tools (y := ((true, 1) : Yy)) (w := true) ⟨rfl, rfl⟩ (fun _ _ => ())
  exact ⟨h, pi, _, c, rfl⟩
/-- all hypotheses of honest_true (and of cc_break but Viol) at a merge: t = 6 over t' = 5, which nests t'' = 4 -/
theorem nonvac_honest : ∃ y t, Inputs NonvacuityRuns.s y t ∧ t.b = false ∧ t.tb = NonvacuityRuns.s.Wir ∧ NonvacuityRuns.s.Bad k0.td y ∧
    ¬ NonvacuityRuns.s.ClosErr k0.td y t :=
  ⟨(true, 6), wit0 false (true, 5) (Dof 1 XN),
    ⟨fun h => absurd h Bool.false_ne_true, fun _ => rfl, fun _ => ⟨rfl, rfl⟩,
      fun _ _ r u _ b => ⟨Dof_fit 1 XN r u b, rfl⟩, fun _ => rfl,
      fun g hg _ => ⟨k0, (true, 6), NonvacuityRuns.s.zrho, fun h0 => absurd (List.mem_singleton.2 h0) hg,
        fun _ => rfl, fun _ => Or.inr ⟨rfl, rfl⟩⟩⟩, rfl, rfl, rfl,
    fun h => h.2.2 (d_mk 6 5 (by decide) (by decide))⟩
/-- a World with Pr[break] = 1/10 (a forged tag), all error on eE: bound 3/10 -/
theorem nonvac_forged_tag_world : ∃ Γ : Game NonvacuityRuns.τ Unit, Nonempty (World Γ) ∧ Γ.Crypto coll clos 0 0 (1 / 10) 0 0 ∧
    Γ.μ0.m Γ.Brk = 1 / 10 := by
  obtain ⟨y, h, pi, nu, hb⟩ := nonvac_break
  have hp : (0 : ℝ) ≤ 1 / 10 := by norm_num
  have z : ∀ A : Set Unit, () ∉ A → (SubP.point () (1 / 10) hp).m A ≤ 0 := fun A a => by
    simp [SubP.point, a]
  have le : ∀ A : Set Unit, (SubP.point () (1 / 10) hp).m A ≤ 1 / 10 := fun A => by
    by_cases a : () ∈ A <;> simp [SubP.point, a]
  refine ⟨⟨fun _ => NonvacuityRuns.s, fun _ => k0, fun _ => y, fun _ => h, fun _ => pi, fun _ => nu, fun _ => True,
    fun _ _ => wit0 false (false, 1) Dz,
    fun g _ => CC NonvacuityRuns.s ev y h g (wit0 false (false, 1) Dz) (fun _ _ => []) (fun _ _ => ()),
    SubP.point () _ hp, fun _ => SubP.point () _ hp⟩,
    ⟨⟨fun _ => ev, fun _ => (), fun _ _ _ _ => [], fun _ _ _ _ => (), fun _ => NonvacuityRuns.wf, fun _ => loc,
      fun _ => decEv_ok, fun _ g => (addr_ok g).2, fun _ _ => Iff.rfl⟩⟩,
    ⟨z _ (fun a => a.2 trivial), fun g => by simp, fun g => le _, fun g => z _ ?_, fun g => z _ ?_⟩, ?_⟩
  · rintro ((⟨g', _, _, _, a⟩ | ⟨a, _, b⟩) | ⟨j, a, b, c⟩)
    · exact a rfl
    · exact b a.2
    · exact c (Eq.trans (Eq.symm a) b)
  · rintro ⟨a, b, _⟩
    exact Bool.false_ne_true (Eq.trans a b)
  · simp [SubP.point, Game.Brk, hb]
def t1 : Wit NonvacuityRuns.τ := wit0 false (true, 1) Dz
theorem in1 : Inputs NonvacuityRuns.s ((true, 1) : Yy) t1 :=
  ⟨fun h => absurd h Bool.false_ne_true, fun _ => rfl, fun _ => ⟨rfl, rfl⟩,
    fun _ _ r u _ b => ⟨Dz_fit r u b, rfl⟩, fun _ => rfl,
    fun _ hg _ => ⟨k0, (true, 1), NonvacuityRuns.s.zrho, fun h0 => absurd (List.mem_singleton.2 h0) hg,
      fun _ => rfl, fun _ => Or.inr ⟨rfl, rfl⟩⟩⟩
theorem outV_a (k : Key NonvacuityRuns.τ) (S SE : Fin 3 → Prop) (R : ℕ → Nu NonvacuityRuns.τ) (p : Fin 3) :
    (outV NonvacuityRuns.s k 1 ((true, 1) : Yy) (res NonvacuityRuns.s S SE t1) R p).a =
      NonvacuityRuns.s.bit k ((true, 1) : Yy) ((res NonvacuityRuns.s S SE t1).Wj ()) ⟨false, NonvacuityRuns.s.aux0.nu, NonvacuityRuns.s.aux0.w0⟩
        ((st0 NonvacuityRuns.s k ((true, 1) : Yy) (res NonvacuityRuns.s S SE t1)).1 NonvacuityRuns.s.z).rho p := by
  unfold outV
  rw [if_neg (by exact Bool.false_ne_true)]
  show (NonvacuityRuns.s.outOf k 1 _ (NonvacuityRuns.s.unroll k 1 _ (0 + 1) 0 _ ((true, 1) : Yy) _) p).a = _
  rw [Sys.unroll, if_pos (by rw [rks]; exact (rkf_rng _).1)]
  show (if _ then _ else _ : Plain NonvacuityRuns.τ).a = _
  rw [if_pos (by
    show depth (if S p then Cell.zero else Cell.zero) + (1 + 1) ≤ 4
    rw [ite_self]; decide)]
  rfl
noncomputable def h1 : ℕ → Fin 3 → Cell := honD NonvacuityRuns.s ev ((true, 1) : Yy) t1 (fun _ _ => ())
noncomputable def nu1 : Nu NonvacuityRuns.τ :=
  ⟨(0 : Fin 3), (0 : Fin 3), (), fun j => h1 1 (NonvacuityRuns.s.pp (0 : Fin 3) (0 : Fin 3) j), fun _ => ()⟩
/-- an HONEST Maul over a step violating DescentConds (t = t' = 1) outputs a break -/
theorem brk1 : NonvacuityRuns.s.Break k0 ((true, 1) : Yy) h1 true nu1 := by
  have hr : ∀ td, NonvacuityRuns.s.rk td ((true, 1) : Yy) = 1 := fun _ => rks _ _
  refine ⟨⟨rfl, rfl⟩, rfl, ?_⟩
  unfold Sys.Viol
  rw [hr]
  refine ⟨⟨rfl, rfl⟩, fun j => ⟨enc_fit 1 _ (by omega), rfl⟩, fun h => ?_⟩
  have h0 : ∃ (R : ℕ → Nu NonvacuityRuns.τ) (rho : (Fin 3 → Cell) × ℕ), cC (NonvacuityRuns.s.trunc 1 k0) (true, 1)
      (hdOf (outV NonvacuityRuns.s (NonvacuityRuns.s.trunc 1 k0) 1 ((true, 1) : Yy)
        (res NonvacuityRuns.s (outSupport NonvacuityRuns.s (1 : Fin 3)) (fun _ => False) t1) R (1 : Fin 3)).a)
      (auxOf (outV NonvacuityRuns.s (NonvacuityRuns.s.trunc 1 k0) 1 ((true, 1) : Yy)
        (res NonvacuityRuns.s (outSupport NonvacuityRuns.s (0 : Fin 3)) (fun _ => False) t1) R (0 : Fin 3)).a) rho :=
    ⟨_, _, h.1.1 rfl⟩
  obtain ⟨R, rho, h0⟩ := h0
  rw [outV_a, outV_a, ← NonvacuityRuns.clBad_fixpoint] at h0
  unfold Sys.bit at h0
  have n1 : ¬ (1 : Fin 3) ∈ NonvacuityRuns.s.U2 :=
    fun h => absurd (List.mem_singleton.1 h) (by decide : ¬ (1 : Fin 3) = 0)
  have n0 : (0 : Fin 3) ∈ NonvacuityRuns.s.U2 := List.mem_singleton.2 rfl
  have e : (res NonvacuityRuns.s (outSupport NonvacuityRuns.s (1 : Fin 3)) (fun _ => False) t1).Wj () (1 : Fin 3) =
      t1.Wj () (1 : Fin 3) := if_pos ⟨Or.inl rfl, n1⟩
  rw [if_neg n1, if_pos n0, e] at h0
  rcases h0.2 with ⟨hb, _⟩ | ⟨_, hb, _⟩ | ⟨_, _, _, hs, _⟩
  · exact Bool.false_ne_true hb
  · exact Bool.false_ne_true hb
  · rw [hr] at hs
    exact (hs (rk_mem 1)).2 rfl
theorem hp10 : (0 : ℝ) ≤ 1 / 10 := by norm_num
noncomputable def game1 (nu : Nu NonvacuityRuns.τ) : Game NonvacuityRuns.τ Unit :=
  ⟨fun _ => NonvacuityRuns.s, fun _ => k0, fun _ => ((true, 1) : Yy), fun _ => h1, fun _ => true,
    fun _ => nu, fun _ => True, fun _ _ => { t1 with oc := h1, op := fun _ _ => () }, fun _ _ => True,
    SubP.point () _ hp10, fun _ => SubP.point () _ hp10⟩
theorem world1 (nu : Nu NonvacuityRuns.τ) :
    Nonempty (World (game1 nu)) ∧ (game1 nu).Crypto coll clos 0 0 0 0 (1 / 10) := by
  have z : ∀ A : Set Unit, () ∉ A → (SubP.point () (1 / 10) hp10).m A ≤ 0 := fun A a => by
    simp [SubP.point, a]
  have le : ∀ A : Set Unit, (SubP.point () (1 / 10) hp10).m A ≤ 1 / 10 := fun A => by
    by_cases a : () ∈ A <;> simp [SubP.point, a]
  have hc := completeness_all NonvacuityRuns.s ev (fun D => D) (fun _ _ => ()) tools.tree tools.addr _ t1 in1 (fun _ _ => ())
  refine ⟨⟨⟨fun _ => ev, fun _ => (), _, fun _ _ _ _ => (), fun _ => NonvacuityRuns.wf, fun _ => loc,
      fun _ => decEv_ok, fun _ g => (addr_ok g).2, fun g _ => ⟨fun _ => hc g, fun _ => trivial⟩⟩⟩,
    ⟨z _ (fun a => a.2 trivial), fun g => le_of_eq (add_zero _).symm,
      fun g => z _ (fun a => a.2 trivial), fun g => z _ ?_, fun g => le _⟩⟩
  rintro ((⟨g', _, _, _, a⟩ | ⟨a, _, b⟩) | ⟨j, a, b, c⟩)
  · exact a rfl
  · exact b a.2
  · exact c (Eq.trans (Eq.symm a) b)
/-- a World where every extraction satisfies CC and the break (mass 1/10) costs only eC: bound 3/10;
in particular the hypotheses of cc_break are jointly satisfiable -/
theorem nonvac_closure_world : ∃ Γ : Game NonvacuityRuns.τ Unit, Nonempty (World Γ) ∧ (∀ g, Γ.sat g ()) ∧
    Γ.Crypto coll clos 0 0 0 0 (1 / 10) ∧ Γ.μ0.m Γ.Brk = 1 / 10 :=
  ⟨game1 nu1, (world1 _).1, fun _ => trivial, (world1 _).2, if_pos brk1⟩
/-- extract_or_break: a Check-valid bad object on which Ext returns a break, which is B's output in the World -/
theorem nonvac_extract_break : ∃ nu, (Nonempty (World (game1 nu)) ∧ (game1 nu).Crypto coll clos 0 0 0 0 (1 / 10)) ∧
    Check NonvacuityRuns.s (fun D => D) ((true, 1) : Yy) h1 true h1 ∧ NonvacuityRuns.s.Bad k0.td ((true, 1) : Yy) ∧
    NonvacuityRuns.s.ext k0 NonvacuityRuns.s.L ((true, 1) : Yy) h1 true (top NonvacuityRuns.s k0 (fun _ _ => ()) ((true, 1) : Yy) h1) =
      .brk ((game1 nu).y ()) ((game1 nu).h ()) ((game1 nu).pi ()) ((game1 nu).nu ()) := by
  have hr : ∀ td, NonvacuityRuns.s.rk td ((true, 1) : Yy) = 1 := fun _ => rks _ _
  have hg : ∃ g, ¬ NonvacuityRuns.s.ConAt k0 NonvacuityRuns.s.Wir (top NonvacuityRuns.s k0 (fun _ _ => ()) ((true, 1) : Yy) h1)
      ((true, 1) : Yy) g := ⟨(0 : Fin 3), fun h => by
    apply brk1.2.2.2.2
    have c : ∀ u, NonvacuityRuns.s.cut 1 (h1 1 u) = h1 1 u := fun u => NonvacuityRuns.wf.cut_id _ _ (enc_fit 1 _ (by omega))
    simp only [Sys.ConAt, Sys.decA, top, hr, c] at h ⊢
    exact h⟩
  refine ⟨_, world1 (NonvacuityRuns.s.mkNu NonvacuityRuns.s.Wir NonvacuityRuns.s.Wpa (top NonvacuityRuns.s k0 (fun _ _ => ()) ((true, 1) : Yy) h1)
    (NonvacuityRuns.s.rk k0.td ((true, 1) : Yy)) hg.choose),
    ⟨⟨rfl, rfl⟩, fun i _ b => ⟨rfl, fun _ => enc_fit i _ b⟩⟩, rfl, ?_⟩
  show NonvacuityRuns.s.ext k0 (2 + 1) _ _ _ _ = _
  rw [Sys.ext, dif_pos hg]
  rfl
end DeterministicCore.CoreInstances

/-! ### the prover as a function -/
namespace DeterministicCore
theorem check_iff {τ : Ty} {s : Sys τ} {HT y h pi D} : Check s HT y h pi D ↔ s.Check HT y h pi D := and_comm
/-- the tools as functions, with their completeness: run computes W_j on a dummy input or on an accepted one, prv the
proof, and nrm only resets the unused slots (0 and above L) of h -/
structure Alg {τ : Ty} (s : Sys τ) (ε : Ev τ) (HT : (τ.Pos → τ.Cell) → τ.Root)
    (pth : (τ.Pos → τ.Cell) → τ.Pos → τ.Path) where
  run : Bool → τ.Y → (ℕ → τ.Root) → τ.Pi → τ.Pos → τ.A
  nrm : (ℕ → τ.Root) → ℕ → τ.Root
  prv : τ.Y → (ℕ → τ.Root) → (τ.Pos → Wit τ × (ℕ → ℕ → List (Bool × ε.NC)) × (ℕ → τ.Pos → ε.Coin)) → τ.Pi
  tree : ∀ D u, s.opens (HT D) u (D u) (pth D u)
  addr : ∀ g, ε.pos (ε.addr g) = g ∧ (ε.addr g).length = ε.del
  dg : ∀ g, s.opensD s.dg g (s.Wir g) (s.Wpa g)
  len : ∀ i p y t R c, 1 ≤ i → i ≤ s.L → s.fits i (ε.out i p y t R c)
  zfit : ∀ i, 1 ≤ i → i ≤ s.L → s.fits i s.zc
  hrun : ∀ be y h pi, (if be then h = fun _ => HT fun _ => s.zc else s.V s.dg y h pi) →
    s.hd (run be y h pi) = ⟨be, y, h, s.dg⟩ ∧ ∀ g, g ∉ s.U2 → ∃ k1 y1 r1, s.Rule k1 y1 r1 (run be y h pi) g
  hnrm : ∀ h i, 1 ≤ i → i ≤ s.L → nrm h i = h i
  hprv : ∀ y h ws, (∀ g, CC s ε y h g (ws g).1 (ws g).2.1 (ws g).2.2 ∧ Opened s (ws g).1) →
    s.V s.dg y (nrm h) (prv y h ws)
namespace Alg
variable {τ : Ty} {s : Sys τ} {ε : Ev τ} {HT pth} (a : Alg s ε HT pth)
/-- steps 2 to 4: the roots, the proof and the arrays -/
noncomputable def finish (y : τ.Y) (t : Wit τ) (co : ℕ → τ.Pos → ε.Coin) :
    (ℕ → τ.Root) × τ.Pi × (ℕ → τ.Pos → τ.Cell) :=
  (a.nrm fun i => HT (honD s ε y t co i),
    a.prv y (fun i => HT (honD s ε y t co i)) fun g =>
      ({ t with oc := honD s ε y t co, op := fun i => pth (honD s ε y t co i) },
        fun i m => sibs (ε.nd s y t i m) (ε.addr g) 0 (fun q => ε.lf s y t i m (ε.pos q)), co),
    honD s ε y t co)
noncomputable def Step (y : τ.Y) (w : τ.W) (ys : τ.Ch → τ.Y) (hs : τ.Ch → ℕ → τ.Root) (pis : τ.Ch → τ.Pi)
    (Ds : τ.Ch → ℕ → τ.Pos → τ.Cell) :=
  a.finish y ⟨false, w, ys, hs, s.Wir, s.Wpa, fun j => a.run false (ys j) (hs j) (pis j), Ds,
    fun j r => pth (Ds j r), fun _ _ => [], fun _ _ => s.zc, fun _ => s.zpa⟩
noncomputable def Start (y : τ.Y) (w : τ.W) (pi0 : τ.Pi) :=
  a.finish y ⟨true, w, fun _ => y, fun _ _ => HT fun _ => s.zc, s.Wir, s.Wpa,
    fun _ => a.run true y (fun _ => HT fun _ => s.zc) pi0, fun _ _ _ => s.zc, fun _ _ => pth fun _ => s.zc,
    fun _ _ => [], fun _ _ => s.zc, fun _ => s.zpa⟩
theorem finish_valid {y t} (hI : Inputs s y t) (hO : Opened s t) (co) :
    s.Check HT y (a.finish y t co).1 (a.finish y t co).2.1 (a.finish y t co).2.2 :=
  ⟨fun i b c => ⟨a.hnrm _ i b c, fun _ => a.len _ _ _ _ _ _ b c⟩,
    a.hprv _ _ _ fun g => ⟨completeness_all s ε HT pth a.tree a.addr y t hI co g, hO⟩⟩
/-- Theorem 1(a) for Step: on valid inputs with Mrg = 1, the output is valid, for all randomness -/
theorem step_valid {y w ys hs pis Ds} (hm : s.Mrg y ys w) (hc : ∀ j, s.Check HT (ys j) (hs j) (pis j) (Ds j)) (co) :
    let o := a.Step y w ys hs pis Ds co
    s.Check HT y o.1 o.2.1 o.2.2 := by
  have op : ∀ j r u, 1 ≤ r → r ≤ s.L → s.fits r (Ds j r u) ∧ s.opens (hs j r) u (Ds j r u) (pth (Ds j r) u) :=
    fun j r u c d => ⟨((hc j).1 r c d).2 u, by rw [((hc j).1 r c d).1]; exact a.tree _ _⟩
  refine a.finish_valid ?_ ?_ co
  · exact ⟨fun h => by simp at h, fun _ => hm, a.dg, fun _ => op,
      fun j => (a.hrun false _ _ _ (hc j).2).1, fun g hg j => (a.hrun false _ _ _ (hc j).2).2 g hg⟩
  · exact ⟨rfl, rfl, op⟩
/-- Theorem 1(a) for Start -/
theorem start_valid {y w} (hb : s.Base y w) (pi0 co) :
    let o := a.Start y w pi0 co
    s.Check HT y o.1 o.2.1 o.2.2 := by
  refine a.finish_valid ?_ ?_ co
  · exact ⟨fun _ => ⟨hb, rfl⟩, fun h => by simp at h, a.dg, fun h => by simp at h,
      fun _ => (a.hrun true _ _ _ rfl).1, fun g hg _ => (a.hrun true _ _ _ rfl).2 g hg⟩
  · exact ⟨rfl, rfl, fun _ r _ c d => ⟨a.zfit r c d, a.tree _ _⟩⟩
end Alg
/-- such tools exist for the word-level instance, with a prover that outputs 1 exactly when all instances hold -/
noncomputable def CoreInstances.alg : Alg NonvacuityRuns.s CoreInstances.ev (fun D => D) (fun _ _ => ()) where
  run be y h pi := fun _ => ⟨be, y, h, true, false, 0, 0, fun _ => .zero, false, pi⟩
  nrm h := h
  prv y h ws := decide (∀ g, CC NonvacuityRuns.s CoreInstances.ev y h g (ws g).1 (ws g).2.1 (ws g).2.2)
  tree := CoreInstances.tools.tree
  addr := CoreInstances.tools.addr
  dg := CoreInstances.tools.dg
  len := CoreInstances.tools.len
  zfit := CoreInstances.tools.zfit
  hrun be y _ _ v := ⟨rfl, fun _ hg => ⟨NonvacuityRuns.k0, y, NonvacuityRuns.s.zrho,
    fun h0 => absurd (List.mem_singleton.2 h0) hg, fun _ => rfl, fun _ => by
      cases be
      exacts [.inr v, .inl rfl]⟩⟩
  hnrm _ _ _ _ := rfl
  hprv _ _ _ a := ⟨rfl, decide_eq_true fun g => (a g).1⟩
/-- finitely many wires with finitely many values cannot carry every list of roots indexed by ℕ: this is why hrun
speaks of dummy and accepted inputs only -/
theorem no_run_on_all_roots {τ : Ty} [Finite τ.Pos] [Finite τ.A] [Nontrivial τ.Root] (s : Sys τ)
    (run : (ℕ → τ.Root) → τ.Pos → τ.A) : ¬ ∀ h, (s.hd (run h)).h = h := fun e =>
  not_injective_infinite_finite run fun a b c => by rw [← e a, c, e b]

/-! An instance of the tools with one bit on each of T = 16 wires, L = 2 and two roots. The first part of the claim
circuit is made of NAND gates, a cell is one bit, a root is the parity of two cells, and V accepts a tag. -/
namespace BitTools
abbrev τ0 : Ty := ⟨Bool, Bool, Unit, Unit, Fin 16, Bool, Kind × Fin 16 × Fin 16, Bool, Bool, Fin 16 → Bool, Bool,
  Unit, Bool, Bool⟩
/-- wires 0 to 4 carry be, y, two roots and the table's root, wire 5 the proof, and wire 8 is be or the proof -/
def tb (g : Fin 16) : Kind × Fin 16 × Fin 16 := match g.val with
  | 4 => (.dg 0, g, g) | 6 => (.nand, 0, 0) | 7 => (.nand, 5, 5) | 8 => (.out, 6, 7) | _ => (.free, g, g)
def HT (D : Fin 16 → Bool) : Bool := xor (D 0) (D 1)
def two (a b : Bool) (i : ℕ) : Bool := if i = 1 then a else if i = 2 then b else false
def ob (dg a b c : Bool) : Kind → Prop
  | .nand => a = !(b && c) | .out => a = (!(b && c)) ∧ a = true | .dg _ => a = dg | _ => True
def nu0 : Nu τ0 := ⟨0, tb 0, (), fun _ => false, fun _ _ => false⟩
def s : Sys τ0 where
  L := 2
  Base := fun _ w => w = true
  Mrg := fun y ys _ => y = (ys false && ys true)
  Bad := fun _ _ => False
  J := fun _ _ _ _ => false
  le := fun _ _ _ => True
  P := fun _ _ => {1}
  c1 := false
  sk0 := ()
  Dec := fun _ _ c => ⟨c, (false, 3), fun _ => false, false⟩
  Enc := fun _ _ _ => True
  fits := fun r d => r ≤ 2 ∨ d = false
  cut := fun _ d => d
  opens := fun rt u d pa => pa u = d ∧ HT pa = rt
  opensD := fun _ g e _ => e = tb g
  zc := false
  zroot := false
  zpa := fun _ _ => false
  zero := ⟨false, (false, 3), fun _ => false, false⟩
  V := fun _ _ h pi => pi = true ∧ h = two (h 1) (h 2)
  pu := fun e => e.2.1
  pv := fun e => e.2.2
  z := 15
  obeys := fun _ dg _ _ e a b c => ob dg a b c e.1
  Wir := tb
  Wpa := fun _ => ()
  dg := true
  U0 := [0, 1, 2, 3, 4]
  U2 := [15]
  hd := fun a => ⟨a 0, a 1, two (a 2) (a 3), a 4⟩
  pi := fun a => a 5
  aux := fun _ => ⟨false, nu0, false⟩
  wire2 := fun _ _ _ _ _ _ => false
  aux0 := ⟨false, nu0, false⟩
def addr (g : Fin 16) : List Bool := (List.range 4).map g.val.testBit
def pos (q : List Bool) : Fin 16 := Fin.ofNat 16 (q.foldr (fun b n => 2 * n + b.toNat) 0)
/-- a cell is its coin -/
def ev : Ev τ0 := ⟨Unit, Unit, Bool, 4, addr, pos, fun _ _ _ _ _ => (), fun _ _ _ _ _ _ _ => (),
  fun _ _ _ _ _ c => c, fun _ _ _ _ _ => nu0⟩
def run (be y a b pi : Bool) (g : Fin 16) : Bool := match g.val with
  | 0 => be | 1 => y | 2 => a | 3 => b | 4 => true | 5 => pi | 6 => !be | 7 => !pi | 8 => be || pi | _ => false
theorem run_ok : ∀ be y a b pi : Bool, (be || pi) = true → ∀ g : Fin 16,
    ob true (run be y a b pi g) (run be y a b pi (tb g).2.1) (run be y a b pi (tb g).2.2) (tb g).1 := by
  intro be y a b pi h g
  fin_cases g <;> cases be <;> cases pi <;> simp_all [ob, run, tb]
noncomputable def alg : Alg s ev HT (fun D _ => D) where
  run be y h pi := run be y (h 1) (h 2) pi
  nrm h := two (h 1) (h 2)
  prv y h ws := decide (∀ g, CC s ev y h g (ws g).1 (ws g).2.1 (ws g).2.2)
  tree _ _ := ⟨rfl, rfl⟩
  addr := by show ∀ g : Fin 16, pos (addr g) = g ∧ (addr g).length = 4; decide
  dg _ := rfl
  len _ _ _ _ _ _ _ h := .inl h
  zfit _ _ h := .inl h
  hrun be y h pi v := by
    have : h = two (h 1) (h 2) ∧ (be || pi) = true := by
      cases be
      · exact ⟨v.2, v.1⟩
      · obtain rfl : h = fun _ => false := v
        exact ⟨funext fun i => by simp [two], rfl⟩
    exact ⟨congrArg (fun x => (⟨be, y, x, true⟩ : Hd τ0)) this.1.symm,
      fun g _ => ⟨⟨(), fun _ => ()⟩, y, (false, 0), run_ok be y _ _ pi this.2 g⟩⟩
  hnrm h i a b := by
    have : i ≤ 2 := b
    obtain rfl | rfl : i = 1 ∨ i = 2 := by omega
    all_goals rfl
  hprv _ _ _ a := ⟨decide_eq_true fun g => (a g).1, rfl⟩
/-- Start reaches every pair of roots, so Step has valid inputs with different roots; the wires are finitely many bits -/
theorem roots (y a b : Bool) : ∃ co, let o := alg.Start y true false co
    s.Check HT y o.1 o.2.1 o.2.2 ∧ o.1 1 = a ∧ o.1 2 = b :=
  ⟨fun i p => p = 0 && two a b i, alg.start_valid rfl _ _, by cases a <;> rfl, by cases b <;> rfl⟩
/-- the table refuses a run that is neither a base nor an accepted proof -/
theorem refuses (a : Fin 16 → Bool) (k y rho) (h : ∀ g, s.Rule k y rho a g) : a 0 = true ∨ a 5 = true := by
  have h6 : a 6 = !(a 0 && a 0) := h 6
  have h7 : a 7 = !(a 5 && a 5) := h 7
  have h8 : a 8 = (!(a 6 && a 7)) ∧ a 8 = true := h 8
  revert h6 h7 h8
  cases a 0 <;> cases a 5 <;> cases a 6 <;> cases a 7 <;> cases a 8 <;> simp
end BitTools
/-- an ideal prover for the toy word-level instance: its proof is one bit, accepted exactly when all instances hold -/
theorem CoreInstances.prover : ∃ prv : NonvacuityRuns.τ.Y → (ℕ → NonvacuityRuns.τ.Root) →
      (NonvacuityRuns.τ.Pos → Wit NonvacuityRuns.τ × (ℕ → ℕ → List (Bool × CoreInstances.ev.NC)) × (ℕ → NonvacuityRuns.τ.Pos → CoreInstances.ev.Coin)) → Bool,
    ∀ y h ws, (∀ g, CC NonvacuityRuns.s CoreInstances.ev y h g (ws g).1 (ws g).2.1 (ws g).2.2) ↔
      NonvacuityRuns.s.V NonvacuityRuns.s.dg y h (prv y h ws) :=
  ⟨fun y h ws => decide (∀ g, CC NonvacuityRuns.s CoreInstances.ev y h g (ws g).1 (ws g).2.1 (ws g).2.2),
    fun _ _ _ => ⟨fun a => ⟨rfl, decide_eq_true a⟩, fun a => of_decide_eq_true a.2⟩⟩
end DeterministicCore
theorem NegativeCases.loc : DeterministicCore.Loc NegativeCases.s := by
  have m0 : ∀ u ∈ ([0, 1, 2] : List NegativeCases.P30), u ∈ NegativeCases.s.U0 := fun _ h => h
  have m2 : ∀ u ∈ NegativeCases.U2, u ∈ NegativeCases.s.U2 := fun _ h => h
  refine ⟨fun a b h => ?_, fun a b h => ?_, fun k y a b x rho h => ?_, NegativeCases.wf.z_mem, NegativeCases.wf.U0_U1⟩
  · show (⟨a 0, a 1, fun _ => (), a 2⟩ : Hd (BTy NegativeCases.τ0)) = ⟨b 0, b 1, fun _ => (), b 2⟩
    rw [h 0 (m0 0 (by decide)), h 1 (m0 1 (by decide)), h 2 (m0 2 (by decide))]
  · show (⟨a 10, NegativeCases.nu0, a 11⟩ : Aux (BTy NegativeCases.τ0)) = ⟨b 10, NegativeCases.nu0, b 11⟩
    rw [h 10 (m2 10 (by decide)), h 11 (m2 11 (by decide))]
  · show NegativeCases.evF (NegativeCases.inp _ _ a _ _ _) 30 = NegativeCases.evF (NegativeCases.inp _ _ b _ _ _) 30
    congr 1
    funext g
    unfold NegativeCases.inp
    rw [h 0 (m0 0 (by decide)), h 1 (m0 1 (by decide)), h 2 (m0 2 (by decide))]
theorem NegativeCases.decEv_ok (del addr pos) : DeterministicCore.DecCorrectEv NegativeCases.s
    (DeterministicCore.idealEv NegativeCases.s NegativeCases.k0 (fun _ x => (x.a, x.rho.2) :: x.d) del addr pos) NegativeCases.k0 () :=
  DeterministicCore.idealEv_decCorrect _ _ _ _ _ _ (fun _ _ _ _ _ => rfl)
theorem DescentGeneric.loc {D : DescentGeneric.DS} (ok : D.OK) : DeterministicCore.Loc (DescentGeneric.s D) :=
  ⟨fun _ _ h => congrArg (DescentGeneric.hdOf D) (h (1 : Fin 3) (List.mem_singleton.2 rfl)),
   fun _ _ h => congrArg (DescentGeneric.auxOf D) (h (0 : Fin 3) (List.mem_singleton.2 rfl)),
   fun _ _ _ _ _ _ _ => rfl, (DescentGeneric.wf ok).z_mem, (DescentGeneric.wf ok).U0_U1⟩
theorem DescentGeneric.decEv_ok (D : DescentGeneric.DS) (del addr pos) : DeterministicCore.DecCorrectEv (DescentGeneric.s D)
    (DeterministicCore.idealEv (DescentGeneric.s D) (DescentGeneric.k0 D) (DescentGeneric.encP D) del addr pos) (DescentGeneric.k0 D) () :=
  DeterministicCore.idealEv_decCorrect _ _ _ _ _ _ (fun i x _ _ h => DescentGeneric.dec_enc i x h)

end RankedRecords.RankedCompiler
end
#print axioms RankedRecords.RankedCompiler.fold_keeps
#print axioms RankedRecords.RankedCompiler.Sys.viol_trunc
#print axioms RankedRecords.RankedCompiler.Sys.reads_Q
#print axioms RankedRecords.RankedCompiler.Sys.claim_zero
#print axioms RankedRecords.RankedCompiler.Sys.root_viol
#print axioms RankedRecords.RankedCompiler.Sys.claim_step
#print axioms RankedRecords.RankedCompiler.Sys.case_nest
#print axioms RankedRecords.RankedCompiler.Sys.case_record
#print axioms RankedRecords.RankedCompiler.Sys.case_carry
#print axioms RankedRecords.RankedCompiler.Sys.stages
#print axioms RankedRecords.RankedCompiler.Sys.con_out
#print axioms RankedRecords.RankedCompiler.Sys.c_core
#print axioms RankedRecords.RankedCompiler.Sys.c_break
#print axioms RankedRecords.RankedCompiler.Sys.ext_rounds
#print axioms RankedRecords.RankedCompiler.Sys.ext_ok
#print axioms RankedRecords.RankedCompiler.Sys.extract_or_break
#print axioms RankedRecords.RankedCompiler.ctLen_rec
#print axioms RankedRecords.RankedCompiler.strings_ok
#print axioms RankedRecords.RankedCompiler.binding_root_blowup
#print axioms RankedRecords.RankedCompiler.Nand.tableau
#print axioms RankedRecords.RankedCompiler.Nand.rule1
#print axioms RankedRecords.RankedCompiler.Nand.sound0
#print axioms RankedRecords.RankedCompiler.Nand.sound1
#print axioms RankedRecords.RankedCompiler.Nand.sound2
#print axioms RankedRecords.RankedCompiler.Nand.complWire
#print axioms RankedRecords.RankedCompiler.Sys.unroll_ne_none
#print axioms RankedRecords.RankedCompiler.Sys.out_stops
#print axioms RankedRecords.RankedCompiler.Sys.unroll_more
#print axioms RankedRecords.RankedCompiler.Sys.ext_more
#print axioms RankedRecords.RankedCompiler.Nand.wf
#print axioms RankedRecords.RankedCompiler.NegativeCases.ok
#print axioms RankedRecords.RankedCompiler.NegativeCases.wf
#print axioms RankedRecords.RankedCompiler.NegativeCases.e1
#print axioms RankedRecords.RankedCompiler.NegativeCases.types
#print axioms RankedRecords.RankedCompiler.NonvacuityRuns.clBad_fixpoint
#print axioms RankedRecords.RankedCompiler.NonvacuityRuns.wf
#print axioms RankedRecords.RankedCompiler.NonvacuityRuns.e1
#print axioms RankedRecords.RankedCompiler.NonvacuityRuns.C_mk
#print axioms RankedRecords.RankedCompiler.NonvacuityRuns.nonvac_base
#print axioms RankedRecords.RankedCompiler.NonvacuityRuns.nonvac_held
#print axioms RankedRecords.RankedCompiler.NonvacuityRuns.nonvac_ext
#print axioms RankedRecords.RankedCompiler.NonvacuityRuns.nonvac_nest0
#print axioms RankedRecords.RankedCompiler.NonvacuityRuns.nonvac_nest1
#print axioms RankedRecords.RankedCompiler.NonvacuityRuns.nonvac_carry
#print axioms RankedRecords.RankedCompiler.NonvacuityRuns.nonvac_carryR
#print axioms RankedRecords.RankedCompiler.NonvacuityRuns.nonvac_record
#print axioms RankedRecords.RankedCompiler.NonvacuityRuns.nonvac_break
#print axioms RankedRecords.RankedCompiler.NonvacuityRuns.nonvac_cbreak
#print axioms RankedRecords.RankedCompiler.NonvacuityRuns.ctl_leastRank
#print axioms RankedRecords.RankedCompiler.NonvacuityRuns.ctl_DRankAbove
#print axioms RankedRecords.RankedCompiler.NonvacuityRuns.concl_of
#print axioms RankedRecords.RankedCompiler.NonvacuityRuns.out_case
#print axioms RankedRecords.RankedCompiler.NonvacuityRuns.key_matters
#print axioms RankedRecords.RankedCompiler.NonvacuityRuns.ctl_bad
#print axioms RankedRecords.RankedCompiler.DescentGeneric.clBad_fixpoint
#print axioms RankedRecords.RankedCompiler.DescentGeneric.wf
#print axioms RankedRecords.RankedCompiler.DescentGeneric.e1
#print axioms RankedRecords.RankedCompiler.DescentGeneric.C_mk
#print axioms RankedRecords.RankedCompiler.DescentGeneric.C_ex
#print axioms RankedRecords.RankedCompiler.DescentGeneric.held_ex
#print axioms RankedRecords.RankedCompiler.DeterministicCore.SubP.list_le
#print axioms RankedRecords.RankedCompiler.DeterministicCore.break_bound_prob
#print axioms RankedRecords.RankedCompiler.DeterministicCore.extraction_bound_prob
#print axioms RankedRecords.RankedCompiler.DeterministicCore.fold_sibs
#print axioms RankedRecords.RankedCompiler.DeterministicCore.sibs_addr
#print axioms RankedRecords.RankedCompiler.DeterministicCore.dec_foldC
#print axioms RankedRecords.RankedCompiler.DeterministicCore.stage_local
#print axioms RankedRecords.RankedCompiler.DeterministicCore.out_local
#print axioms RankedRecords.RankedCompiler.DeterministicCore.leaf_local
#print axioms RankedRecords.RankedCompiler.DeterministicCore.completeness_all
#print axioms RankedRecords.RankedCompiler.DeterministicCore.C_of_CC
#print axioms RankedRecords.RankedCompiler.DeterministicCore.reads_Q
#print axioms RankedRecords.RankedCompiler.DeterministicCore.CC_local
#print axioms RankedRecords.RankedCompiler.DeterministicCore.check_of_inputs
#print axioms RankedRecords.RankedCompiler.DeterministicCore.completeness_maul
#print axioms RankedRecords.RankedCompiler.DeterministicCore.completeness_prove
#print axioms RankedRecords.RankedCompiler.DeterministicCore.held_of_check
#print axioms RankedRecords.RankedCompiler.DeterministicCore.idealEv_decCorrect
#print axioms RankedRecords.RankedCompiler.DeterministicCore.crypto_sat
#print axioms RankedRecords.RankedCompiler.DeterministicCore.crypto_rejected
#print axioms RankedRecords.RankedCompiler.DeterministicCore.cc_break
#print axioms RankedRecords.RankedCompiler.DeterministicCore.World.local
#print axioms RankedRecords.RankedCompiler.DeterministicCore.break_bound
#print axioms RankedRecords.RankedCompiler.DeterministicCore.extraction_bound
#print axioms RankedRecords.RankedCompiler.DeterministicCore.honest_true
#print axioms RankedRecords.RankedCompiler.DeterministicCore.CoreInstances.loc
#print axioms RankedRecords.RankedCompiler.DeterministicCore.CoreInstances.decEv_ok
#print axioms RankedRecords.RankedCompiler.DeterministicCore.CoreInstances.tools
#print axioms RankedRecords.RankedCompiler.DeterministicCore.CoreInstances.nonvac_merge_inputs
#print axioms RankedRecords.RankedCompiler.DeterministicCore.CoreInstances.nonvac_honest
#print axioms RankedRecords.RankedCompiler.DeterministicCore.CoreInstances.nonvac_forged_tag_world
#print axioms RankedRecords.RankedCompiler.DeterministicCore.SubP.ofMeasure
#print axioms RankedRecords.RankedCompiler.DeterministicCore.CoreInstances.brk1
#print axioms RankedRecords.RankedCompiler.DeterministicCore.CoreInstances.nonvac_closure_world
#print axioms RankedRecords.RankedCompiler.DeterministicCore.CoreInstances.world1
#print axioms RankedRecords.RankedCompiler.DeterministicCore.CoreInstances.nonvac_extract_break
#print axioms RankedRecords.RankedCompiler.DeterministicCore.CoreInstances.prover
#print axioms RankedRecords.RankedCompiler.DeterministicCore.Alg.step_valid
#print axioms RankedRecords.RankedCompiler.DeterministicCore.Alg.start_valid
#print axioms RankedRecords.RankedCompiler.DeterministicCore.no_run_on_all_roots
#print axioms RankedRecords.RankedCompiler.DeterministicCore.BitTools.roots
#print axioms RankedRecords.RankedCompiler.DeterministicCore.BitTools.refuses
#print axioms RankedRecords.RankedCompiler.DeterministicCore.CoreInstances.alg
#print axioms RankedRecords.RankedCompiler.Sys.trunc_congr
#print axioms RankedRecords.RankedCompiler.Nand.run1
#print axioms RankedRecords.RankedCompiler.NegativeCases.accepts
#print axioms RankedRecords.RankedCompiler.NegativeCases.off_table
#print axioms RankedRecords.RankedCompiler.NegativeCases.rank_zero
#print axioms RankedRecords.RankedCompiler.NegativeCases.loc
#print axioms RankedRecords.RankedCompiler.NegativeCases.decEv_ok
#print axioms RankedRecords.RankedCompiler.DescentGeneric.loc
#print axioms RankedRecords.RankedCompiler.DescentGeneric.decEv_ok
