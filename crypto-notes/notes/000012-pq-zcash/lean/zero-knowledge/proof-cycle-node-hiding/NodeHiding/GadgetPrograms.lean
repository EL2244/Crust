import NodeHiding.HidingDefinitions
/-! Gadget programs on values, on the table and on forms. Definitions.
Call n makes wire n; a wire not yet made reads as 0. -/
open Finset Classical
noncomputable section
namespace NodeHiding.GadgetLang
abbrev Pl := ℕ × ℕ
inductive Gd (F : Type)
  | word (p : Pl) | elt (p : Fin 3 → Pl)            -- fresh; word also reads outputs of calls and adders
  | lin (c : F) (l : List (F × ℕ))                  -- constant, sum, scaling, packing
  | short (c : F) (l : List (F × ℕ))                -- the same form, the value by a shortcut or by bit 0
  | mul (a c : ℕ) (p : Fin 3 → Pl) | dot (l : ℕ → ℕ × ℕ) (p : Fin 3 → Pl)
  | aMul (a c d : ℕ) | aDot (l : ℕ → ℕ × ℕ) (d : ℕ) | aZero (a : ℕ)      -- asserted
  | bit (p : Pl) | isBit (a : ℕ) | tie (a : ℕ) (p : Pl)
  | lay (p : Pl) | call (u : ℕ)                     -- a word that no wire reads; the tests of block u

variable {K F : Type} [Field K] [Field F] [Algebra K F] (b : Module.Basis (Fin 3) K F)
local notation "ι" => algebraMap K F
section
variable {M : Type} [AddCommGroup M] [Module F M] (un : Pl → M) (one : Pl) (f : ℕ → M)
def el (p : Fin 3 → Pl) : M := ∑ i, b i • un (p i)
/-- the wire of a call, from the words un and the earlier wires f -/
def Gd.wire : Gd F → M
  | .word p | .bit p => un p
  | .elt p | .mul _ _ p | .dot _ p => el b un p
  | .lin c l | .short c l => c • un one + (l.map fun x => x.1 • f x.2).sum
  | _ => 0
def tri (s : ℕ) (x y z : M) : M := if s = 0 then x else if s = 1 then y else if s = 2 then z else 0
def oct (s : ℕ) (l : ℕ → ℕ × ℕ) (z : M) : M :=
  if s = 8 then z else if s < 16 then 0 else if s < 24 then f (l (s - 16)).1 else f (l (s - 24)).2
/-- what a call writes into matrix s -/
def Gd.slot (s : ℕ) : Gd F → M
  | .mul a c p => tri s (f a) (f c) (el b un p) | .aMul a c d => tri s (f a) (f c) (f d)
  | .bit p => tri s (un p) (un p) (un p) | .isBit a => tri s (f a) (f a) (f a)
  | .aZero a => if s = 3 then f a else 0 | .tie a p => if s = 3 then f a - un p else 0
  | .dot l p => oct f s l (el b un p) | .aDot l d => oct f s l (f d)
  | _ => 0
end
def dots (v : ℕ → F) (l : ℕ → ℕ × ℕ) : F := ∑ i ∈ range 8, v (l i).1 * v (l i).2
/-- the value of a call's wire, from advice y and earlier values v -/
def Gd.val (y : Fin 3 → K) (v : ℕ → F) : Gd F → F
  | .word _ => ι (y 0) | .bit _ => if y 0 = 0 then 0 else 1 | .elt _ | .short _ _ => ∑ i, y i • b i
  | .lin c l => c + (l.map fun x => x.1 * v x.2).sum | .mul a c _ => v a * v c | .dot l _ => dots v l
  | _ => 0
def Gd.writes (y : Fin 3 → K) (v : ℕ → F) (g : Gd F) : List (Pl × K) := match g with
  | .word p | .lay p => [(p, y 0)] | .bit p => [(p, if y 0 = 0 then 0 else 1)]
  | .elt p | .mul _ _ p | .dot _ p => List.ofFn fun i => (p i, b.repr (g.val b y v) i)
  | .tie a p => [(p, Function.invFun ι (v a))] | _ => []

/-- The calls, the place of 1 and the rows are fixed.  row k r: the call at row r of kind k. -/
structure Text (K F : Type) where
  g : ℕ → Gd F
  len : ℕ
  one : Pl
  row : ℕ → ℕ → ℕ
  used : ℕ
  fill : (ℕ → ℕ → K) → ℕ → ℕ → K
  sel : ℕ → (ℕ → ℕ → K) → Prop           -- cur equals what the control bits select
  carry : Pl → Prop
  low : K → K
namespace Text
variable (T : Text K F) (y : ℕ → Fin 3 → K)
def unit (p : Pl) (u j : ℕ) : F := if (u, j) = p then 1 else 0
def forms : ℕ → ℕ → ℕ → ℕ → F
  | 0 => 0 | n + 1 => Function.update (forms n) n ((T.g n).wire b unit T.one (forms n))
def vals : ℕ → ℕ → F
  | 0 => 0 | n + 1 => Function.update (vals n) n ((T.g n).val b (y n) (vals n))
def writes : List (Pl × K) := (T.one, 1) :: (List.range T.len).flatMap fun n => (T.g n).writes b (y n) (T.vals b y n)
def table (u j : ℕ) : K := ((T.writes b y).lookup (u, j)).getD 0
def circ (A B C : ℕ → ℕ → ℕ → ℕ → F) : Circ F := ⟨fun s r => let n := T.row (if s < 3 then 0 else if s = 3 then 1 else 2) r
  if n < T.len then (T.g n).slot b unit (T.forms b n) s else 0, A, B, C⟩
/-- no assertion fails on values -/
def Pass : Prop := ∀ n < T.len, let v := T.vals b y n
  match T.g n with
  | .aMul a c d => v a * v c = v d | .aDot l d => dots v l = v d | .aZero a => v a = 0
  | .call u => T.sel u (T.table b y) | _ => True
structure G (S : Setup K F) (A B C : ℕ → ℕ → ℕ → ℕ → F) : Prop where
  places : ((T.writes b y).map Prod.fst).Nodup ∧ T.used ≤ 3968 ∧ ∀ w ∈ T.writes b y, w.1.1 < T.used ∧ w.1.2 < 208
  tieWords : ∀ n < T.len, ∀ a p, T.g n = .tie a p → ∃ w, ι w = T.vals b y n a          -- ties copy word wires
  shortcuts : ∀ n < T.len, ∀ c l, T.g n = .short c l → (T.g n).val b (y n) (T.vals b y n) = (Gd.lin c l).val b (y n) (T.vals b y n)
  blocks : ∀ u < T.used, T.sel u (T.table b y) → ∀ i < 64, ∀ j < 256, let z := zb S (T.fill (T.table b y)) u
    app A z i j * app B z i j = app C z i j
  idleSelected : ∀ u < T.used, (∃ n < T.len, T.g n = .call u) ∨ T.sel u (T.table b y)      -- words without a call are selected by the control bits
  fillOutside : ∀ u j, T.used ≤ u ∨ 208 ≤ j → T.fill (T.table b y) u j = T.table b y u j
  fillWrites : T.Pass b y → ∀ w ∈ T.writes b y, T.fill (T.table b y) w.1.1 w.1.2
    = if T.carry w.1 then T.low (T.table b y w.1.1 w.1.2) else T.table b y w.1.1 w.1.2
  bits : ∀ n < T.len, ∀ a, T.g n = .isBit a → T.vals b y n a = 0 ∨ T.vals b y n a = 1
  carries : T.Pass b y → ¬ T.carry T.one ∧ ∀ n < T.len, (∀ p, T.g n ≠ .lay p) →
    ∀ w ∈ (T.g n).writes b (y n) (T.vals b y n), T.carry w.1 → T.low w.2 = w.2
end Text
end NodeHiding.GadgetLang
