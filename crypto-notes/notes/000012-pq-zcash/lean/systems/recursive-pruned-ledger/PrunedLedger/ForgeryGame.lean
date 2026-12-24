import PrunedLedger.DeviceClaims
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sum
import Mathlib.Algebra.Order.Field.Rat
/-! The forgery game and its reductions. H is fixed, the adversary deterministic, seeds uniform
below n. X names (kind, label); Y names the other points under s1 (parts, tags). b = true is the signer of tokens. -/
namespace PrunedLedger.M.ForgeryGame
open scoped BigOperators
variable (H : Hash Nat) (S : Scheme Nat) (G : Tokens) {U n : Nat} {X Y : Type} [DecidableEq X] [DecidableEq Y]
  (enc : X ⊕ Y → List Nat)
def pub (b : Bool) (s : Nat) : Nat := if b then H .tk [s] else S.pub s
def sg (b : Bool) (s η m : Nat) : Nat := if b then G.sign η s m else S.sign s m
def vf (b : Bool) (pk η m t : Nat) : Bool := if b then G.ver (H .ot [η, pk]) m t else S.ver pk m t
/-- r, ask, and the vr of a single account -/
structure Key where (sec : Bool → Nat) (vr : Nat)
def key (r ask vr : Nat) : Key := ⟨fun b => if b then ask else r, vr⟩
structure Dev (X Y : Type) where (key : X → Key) (aux : Y → Nat)
/-- the device whose functions under s1 and s2 are f false and f true -/
def dev (f : Bool → X ⊕ Y → Nat) : Dev X Y :=
  ⟨fun x => key (H .key [f false (.inl x), 5]) (f true (.inl x)) (H .key [f false (.inl x), 4]), fun y => f false (.inr y)⟩
def under (b : Bool) (s : Nat) (z : X ⊕ Y) : Nat := H (if b then .prf else .acc) (s :: enc z)
def kids (c : Nat → Nat) : Dev X Y := dev H fun b => under H enc b (c (b.toNat + 1))
def real (seed : Nat) : Dev X Y := kids H enc fun j => H .kid [seed, j]
inductive Op | pub | sign (b : Bool) (η m : Nat) | strip (b : Bool) deriving DecidableEq
def Op.run (k : Key) : Op → List Nat
  | .pub => [ForgeryGame.pub H S false (k.sec false), ForgeryGame.pub H S true (k.sec true), k.vr]
  | .sign b η m => [sg S G b (k.sec b) η m] | .strip b => [k.sec b]
def Op.log (b : Bool) : Op → List Nat | .sign b' _ m => if b' = b then [m] else [] | _ => []
/-- devices sign what they are asked; aux gives a part or a tag; try tests a tag -/
inductive Adv (U : Nat) (X Y : Type) | stop | out (a : Fin U) (x : X) (b : Bool) (η m t : Nat)
  | use (a : Fin U) (x : X) (o : Op) (k : List Nat → Adv U X Y) | aux (a : Fin U) (y : Y) (k : Nat → Adv U X Y)
  | try (a : Fin U) (y : Y) (t : Nat) (k : Bool → Adv U X Y) | corrupt (a : Fin U) (k : Nat → Adv U X Y)
/-- a tag never given, or a signature or token on a word that an exported, unstripped key never signed -/
def forges (sd : Fin U → Fin n) : Adv U X Y → List (Fin U × X × Op) → List (Fin U × Y) → List (Fin U) → Bool
  | .stop, _, _, _ => false
  | .out a x b η m t, u, _, c => a ∉ c ∧ (a, x, .pub) ∈ u ∧ (a, x, .strip b) ∉ u ∧
      (∀ e ∈ u, e.1 = a → e.2.1 = x → m ∉ e.2.2.log b) ∧ vf H S G b (pub H S b (((real H enc (sd a)).key x).sec b)) η m t
  | .use a x o k, u, g, c => forges sd (k (o.run H S G ((real H enc (sd a)).key x))) ((a, x, o) :: u) g c
  | .aux a y k, u, g, c => forges sd (k ((real H enc (sd a)).aux y)) u ((a, y) :: g) c
  | .try a y t k, u, g, c => (a ∉ c ∧ (a, y) ∉ g ∧ t = (real H enc (sd a)).aux y) ||
      forges sd (k (t = (real H enc (sd a)).aux y)) u g c
  | .corrupt a k, u, g, c => forges sd (k (sd a)) u g (a :: c)
def add (l : List X) (x : X) : List X := if x ∈ l then l else l ++ [x]
/-- at most L labels a device and q tags tried -/
def Adv.Lim (L : Nat) : Adv U X Y → (Fin U → List X) → Nat → Prop
  | .use a x _ k, nm, q => (add (nm a) x).length ≤ L ∧ ∀ r, (k r).Lim L (Function.update nm a (add (nm a) x)) q
  | .aux _ _ k, nm, q | .corrupt _ k, nm, q => ∀ r, (k r).Lim L nm q
  | .try _ _ _ k, nm, q => 0 < q ∧ ∀ r, (k r).Lim L nm (q - 1)
  | _, _, _ => True

/-! Reductions: they run the game with own seeds o, and d for device a -/
variable (a : Fin U) (o : Fin U → Fin n) (d : Dev X Y)
def dv (a' : Fin U) : Dev X Y := if a' = a then d else real H enc (o a')
/-- a forgery under key b of the i-th label of a, whose keys are read from t -/
def win (i : Nat) (b : Bool) (t : X → Key) : Adv U X Y → List X → List Nat → Bool
  | .stop, _, _ => false
  | .out a' x b' η m s, nm, lg => a' = a ∧ b' = b ∧ nm[i]? = some x ∧ m ∉ lg ∧ vf H S G b (pub H S b ((t x).sec b)) η m s
  | .use a' x p k, nm, lg => if a' = a ∧ (add nm x)[i]? = some x then
        p ≠ .strip b && win i b t (k (p.run H S G (t x))) (add nm x) (p.log b ++ lg)
      else win i b t (k (p.run H S G ((dv H enc a o d a').key x))) (if a' = a then add nm x else nm) lg
  | .aux a' y k, nm, lg => win i b t (k ((dv H enc a o d a').aux y)) nm lg
  | .try a' y s k, nm, lg => win i b t (k (s = (dv H enc a o d a').aux y)) nm lg
  | .corrupt a' k, nm, lg => a' ≠ a && win i b t (k (o a')) nm lg
/-- the tags tried at a that were not given, each answered no -/
def tries : Adv U X Y → List Y → List (Y × Nat)
  | .use a' x p k, g => tries (k (p.run H S G ((dv H enc a o d a').key x))) g
  | .aux a' y k, g => tries (k ((dv H enc a o d a').aux y)) (if a' = a then y :: g else g)
  | .try a' y s k, g => if a' = a ∧ y ∉ g then (y, s) :: tries (k false) g else tries (k (s = (dv H enc a o d a').aux y)) g
  | .corrupt a' k, g => if a' = a then [] else tries (k (o a')) g
  | _, _ => []
/-- forgers against one key of signer b -/
inductive Euf | stop | out (η m t : Nat) | sign (η m : Nat) (k : Nat → Euf)
def euf (b : Bool) (s : Nat) : Euf → List Nat → Bool
  | .stop, _ => false | .out η m t, lg => m ∉ lg ∧ vf H S G b (pub H S b s) η m t
  | .sign η m k, lg => euf b s (k (sg S G b s η m)) (m :: lg)
/-- the forger: input pk; it never reads (t x).sec b -/
def embed (i : Nat) (b : Bool) (pk : Nat) (t : X → Key) : Adv U X Y → List X → Euf
  | .stop, _ => .stop
  | .out a' x b' η m s, nm => if a' = a ∧ b' = b ∧ nm[i]? = some x then .out η m s else .stop
  | .use a' x p k, nm => if a' = a ∧ (add nm x)[i]? = some x then match p with
        | .pub => let w := pub H S (!b) ((t x).sec !b)
          embed i b pk t (k [if b then w else pk, if b then pk else w, (t x).vr]) (add nm x)
        | .sign b' η m => if b' = b then .sign η m fun s => embed i b pk t (k [s]) (add nm x)
          else embed i b pk t (k (p.run H S G (t x))) (add nm x)
        | .strip b' => if b' = b then .stop else embed i b pk t (k (p.run H S G (t x))) (add nm x)
      else embed i b pk t (k (p.run H S G ((dv H enc a o d a').key x))) (if a' = a then add nm x else nm)
  | .aux a' y k, nm => embed i b pk t (k ((dv H enc a o d a').aux y)) nm
  | .try a' y s k, nm => embed i b pk t (k (s = (dv H enc a o d a').aux y)) nm
  | .corrupt a' k, nm => if a' = a then .stop else embed i b pk t (k (o a')) nm

variable [Fintype X] [Fintype Y] (A : Adv U X Y)
def ind (b : Bool) : ℚ := if b then 1 else 0
/-- the goals: a key (some (i, b)) or a tag (none) -/
def goal : Option (Nat × Bool) → Bool
  | some (i, b) => win H S G enc a o d i b d.key A [] [] | none => (tries H S G enc a o d A []).any fun e => e.2 = d.aux e.1
def side (γ : Option (Nat × Bool)) : Bool := γ.any (·.2)
/-- function b is the oracle f, the other is under the own key s -/
def half (b : Bool) (s : Nat) (f : X ⊕ Y → Nat) : Dev X Y := dev H fun b' => if b' = b then f else under H enc b' s
omit o d
variable (n)
/-- H_kid(seed, ·) at 1 and 2 against uniform words -/
def adv1 (γ : Option (Nat × Bool)) : ℚ := 𝔼 o : Fin U → Fin n,
  ((𝔼 s : Fin n, ind (goal H S G enc a o (kids H enc fun j => H .kid [s, j]) A γ)) -
    𝔼 s1 : Fin n, 𝔼 s2 : Fin n, ind (goal H S G enc a o (kids H enc fun j => if j = 1 then s1 else s2) A γ))
/-- the function under s1 or s2 against a uniform function -/
def adv2 (γ : Option (Nat × Bool)) : ℚ := 𝔼 o : Fin U → Fin n, 𝔼 s : Fin n,
  ((𝔼 k : Fin n, ind (goal H S G enc a o (half H enc (side γ) s (under H enc (side γ) k)) A γ)) -
    𝔼 F : X ⊕ Y → Fin n, ind (goal H S G enc a o (half H enc (side γ) s fun z => F z) A γ))
/-- H_key(sk, ·) at 5 and 4 against uniform words, for the i-th label -/
def adv3 (i : Nat) : ℚ := 𝔼 o : Fin U → Fin n, 𝔼 s : Fin n, 𝔼 F : X ⊕ Y → Fin n,
  let D := fun r vr : Nat => ind (win H S G enc a o (half H enc false s fun z => F z) i false
    (fun x => key r (under H enc true s (.inl x)) vr) A [] [])
  (𝔼 sk : Fin n, D (H .key [sk, 5]) (H .key [sk, 4])) - 𝔼 vr : Fin n, 𝔼 r : Fin n, D r vr
/-- success of the forger against a uniform secret k of signer b -/
def advEuf (i : Nat) (b : Bool) : ℚ := 𝔼 o : Fin U → Fin n, 𝔼 s : Fin n, 𝔼 F : X ⊕ Y → Fin n,
  let d := half H enc b s fun z => F z
  𝔼 vr : Fin n, 𝔼 k : Fin n, ind (euf H S G b k (embed H S G enc a o d i b (pub H S b k)
    (fun x => if b then d.key x else ⟨(d.key x).sec, vr⟩) A []) [])
end PrunedLedger.M.ForgeryGame
