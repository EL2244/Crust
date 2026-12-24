import Vrf.Vole.Gadget.Statement
/-! # The tables as lists of words

The form in which the crates hold the tables, a computation that checks such lists, and what it means that they are the tables.
The ties of the crates run the check on their constants. -/
namespace Vrf.Vole.Crt
open Polynomial Vrf.Math Faest

/-- The constants of rust/src/lean/crt/tables.rs. `tree` lists, for each group, the weights of 1, X, X², and so on. The first d
of them fix the others, where d is the depth, and that crate lists 2d − 1. -/
structure Words where
  (lift : List ℕ) (modulus : ℕ) (tree : List (List ℕ)) (f g weight : List ℕ)
/-- The number of entries before block k, where block i has n i entries. -/
def start {m : ℕ} (n : Fin m → ℕ) (k : Fin m) : ℕ := ∑ i : Fin k, n (Fin.castLE k.2.le i)
/-- The place of a bit of the challenge, and of a product, in the lists. -/
def pos {τ : ℕ} {n : Fin τ → ℕ} (x : Σ i, Fin (n i + 1)) : ℕ := start (fun i => n i + 1) x.1 + x.2
def index (e : Σ k, (places k).Form) : ℕ := start (fun k => (places k).forms.length) e.1 + e.2

section
variable {τ : ℕ} (d w : Fin τ → ℕ)
/-- The tables for the depths d and the moduli w. -/
noncomputable abbrev ofWords : Gadget := tables (∑ i, d i) (fun i => d i - 1) (fun _ => True) (fun i => poly (w i)) places
/-- What X^j in the residue of group i gives to uΔ. Row t of group i weighs bit s of a residue by `unit i (s + t)`. -/
noncomputable def unit (i : Fin τ) (j : ℕ) : Gf 128 := recombine (∑ i, d i) (fun i => d i - 1) (fun i => poly (w i)) places
  (fun y => if y.1 = i then atTrees (fun i => d i - 1) (fun i => poly (w i)) (X ^ j) y else 0, 0)
/-- The lists hold the tables. -/
structure Words.Hold (W : Words) : Prop where
  lift : ∀ c, (ofWords d w).lift c = ∑ x, c x • Gf.ofWord (W.lift.getD (pos x.1) 0)
  free : ∀ y, (ofWords d w).free y = Gf.ofWord W.modulus * ∑ s, y s • Gf.ofWord (2 ^ s.val)
  tree : ∀ i : Fin τ, ∀ j < (W.tree.getD i []).length, unit d w i j = Gf.ofWord ((W.tree.getD i []).getD j 0)
  long : ∀ i : Fin τ, d i ≤ (W.tree.getD i []).length
  rows : ∀ x ρ, (ofWords d w).treeWeight x ρ = ∑ s, ρ s • unit d w x.1 (s.val + x.2.val)
  f : ∀ e u, (ofWords d w).f e u = ∑ j : Fin 128, bit (W.f.getD (index e) 0) j * bit u.word j
  g : ∀ e x, (ofWords d w).g e x = bit (W.g.getD (index e) 0) (pos x.1)
  weight : ∀ e, (ofWords d w).weight e = Gf.ofWord (W.weight.getD (index e) 0)
end

/-! ## The check

The loops are written with recursors, which the kernel runs fast. -/
noncomputable section
def xorSum {n : ℕ} (f : Fin n → ℕ) : ℕ := Fin.foldl n (fun a i => a ^^^ f i) 0
/-- The word of the bits t of a list of words. -/
noncomputable def slice (l : List ℕ) (t : ℕ) : ℕ :=
  List.rec 0 (fun w _ a => Nat.add (Nat.mul 2 a) (Nat.land (Nat.shiftRight w t) 1)) l
/-- The word of the values of a form on a list of words. -/
noncomputable def pull (n form : ℕ) (l : List ℕ) : ℕ := xorSum fun t : Fin n => if form.testBit t then slice l t else 0
/-- The remainder modulo m, of degree n, of a word with at most n + k bits. -/
noncomputable def rem (m n k a : ℕ) : ℕ := Nat.rec (motive := fun _ => ℕ → ℕ) (fun a => a)
  (fun k ih a => ih (Nat.xor a (Nat.shiftLeft (Nat.mul m (Nat.land (Nat.shiftRight a (Nat.add n k)) 1)) k))) k a
/-- The residue at a place of a word with len bits. -/
def Place.word (P : Place) (len w : ℕ) : ℕ :=
  if P.inf then Nat.ofBits fun t : Fin P.deg => w.testBit (len - 1 - t) else rem P.modulus P.deg len w
/-- Elimination over F_2: what is left of w beside the rows B, and rows for the span of a list. -/
def reduce (B : List ℕ) (w : ℕ) : ℕ := B.foldl (fun w r => if w.testBit r.log2 then w ^^^ r else w) w
def basis (l : List ℕ) : List ℕ := l.foldl (fun B w => if reduce B w = 0 then B else B ++ [reduce B w]) []
/-- A matrix as a word. -/
def Place.pack (P : Place) (f : ℕ → ℕ → Bool) : ℕ := Nat.ofBits fun x : Fin (P.deg * P.deg) => f (x / P.deg) (x % P.deg)
def Place.square (P : Place) (e : P.Form) : ℕ := P.pack fun i j => P.forms[e].testBit i && P.forms[e].testBit j
def Place.goal (P : Place) (t : ℕ) : ℕ := P.pack fun i j => (pmod (2 ^ (i + j)) P.modulus).testBit t
/-- The products that add up to coefficient t, and what product e gives. -/
def Place.uses (P : Place) (t : ℕ) : ℕ :=
  reduce (basis (List.ofFn fun e => P.square e <<< P.forms.length ^^^ 2 ^ e.val)) (P.goal t <<< P.forms.length)
def Place.givesWord (P : Place) (e : P.Form) : ℕ := Nat.ofBits fun t : Fin P.deg => (P.uses t).testBit e
/-- An inverse by Euclid's algorithm. -/
def inverse : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _, _ => 0
  | k + 1, a, u, c, v => if a = 1 then u else if a.log2 < c.log2 then inverse k c v a u else
    inverse k (a ^^^ c <<< (a.log2 - c.log2)) (u ^^^ v <<< (a.log2 - c.log2)) c v
/-- The product of all moduli but u. -/
def others (w : List ℕ) (u : ℕ) : ℕ :=
  ((w ++ ((List.ofFn places).filter (!·.inf)).map (·.modulus)).filter (· != u)).foldr (fun m a => clmul a m) 1
/-- The multiple of o with the residue r modulo u, or at infinity. -/
def lifted (o u r : ℕ) : ℕ := clmul o (pmod (clmul r (inverse 100 (rem u u.log2 256 o) 1 u 0)) u)
def liftedTop (o len r : ℕ) : ℕ := clmul o (((List.range 32).find? fun a => (places 2).word len (clmul o a) == r).getD 0)
/-- A word with len bits and these residues modulo u and at infinity has the value v in K. -/
def good (len u q r top v : ℕ) : Prop :=
  q < 2 ^ len ∧ (u ≠ 0 → rem u u.log2 len q = r) ∧ (places 2).word len q = top ∧ rem (modulus 128) 128 len q = v
instance (len u q r top v : ℕ) : Decidable (good len u q r top v) := by unfold good; infer_instance
namespace Words
variable {τ : ℕ} (d w : Fin τ → ℕ) (W : Words)
def checkLift : Prop := W.lift.length = ∑ i, d i ∧ W.modulus = (List.ofFn w).foldr (fun m a => clmul a m) 1 ∧
  ∀ i, ∀ t : Fin (d i - 1 + 1), (fun q => q < 2 ^ ∑ i, d i ∧ ∀ j, rem (w j) (w j).log2 (∑ i, d i) q = if j = i then 2 ^ t.val else 0)
    (W.lift.getD (pos (n := fun i => d i - 1) ⟨i, t⟩) 0)
def checkTree : Prop := ∀ i : Fin τ, d i ≤ (W.tree.getD i []).length ∧ ∀ j < (W.tree.getD i []).length, good (127 + ∑ i, d i) (w i)
  (lifted (others (List.ofFn w) (w i)) (w i) (pmod (2 ^ j) (w i))) (pmod (2 ^ j) (w i)) 0 ((W.tree.getD i []).getD j 0)
def checkF (f : List ℕ) : Prop := ∀ k, ∀ e : (places k).Form, f.getD (index ⟨k, e⟩) 0 =
  pull (places k).deg (places k).forms[e] ((List.range 128).map fun j => (places k).word 128 (2 ^ j))
def checkG : Prop := ∀ k, ∀ e : (places k).Form, W.g.getD (index ⟨k, e⟩) 0 =
  pull (places k).deg (places k).forms[e] (W.lift.map ((places k).word (∑ i, d i)))
def checkWeight : Prop := ∀ k, ∀ e : (places k).Form, (fun len r v =>
  if k = 2 then good len 0 (liftedTop (others (List.ofFn w) 0) len r) 0 r v
  else good len (places k).modulus (lifted (others (List.ofFn w) (places k).modulus) (places k).modulus r) r 0 v)
    (127 + ∑ i, d i) ((places k).givesWord e) (W.weight.getD (index ⟨k, e⟩) 0)
instance : Decidable (W.checkLift d w) := by unfold checkLift; infer_instance
instance : Decidable (W.checkTree d w) := by unfold checkTree; infer_instance
instance (f : List ℕ) : Decidable (checkF f) := by unfold checkF; infer_instance
instance : Decidable (W.checkG d) := by unfold checkG; infer_instance
instance : Decidable (W.checkWeight d w) := by unfold checkWeight; infer_instance
/-- Each part is decided by the kernel. -/
def check : Prop := W.checkLift d w ∧ W.checkTree d w ∧ checkF W.f ∧ W.checkG d ∧ W.checkWeight d w
end Words
end
end Vrf.Vole.Crt
