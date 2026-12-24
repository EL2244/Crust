import PaymentGames.IdealLedger
import Std.Data.HashMap
import Std.Data.HashSet
/-! Free terms, what a coalition can derive, and the pattern of a view (static equivalence = equal patterns).
    Terms carry a 64-bit digest and are compared by it. Rules marked (c) are conservative: they may only add leak. -/
namespace Pay
open Std

inductive Fn where
  | atom (kind : String) (n : Nat) | num (n : Nat) | tup | fix (n : Nat) | h (tag : String) | cut (b : Nat)
  | mask | prp | enc | ek | ct | ss | vk | sig | cert | box (n bits : Nat)
  deriving BEq, Hashable, Repr, Inhabited
inductive Term where
  | mk (d : UInt64) (bits : Nat) (f : Fn) (a : List Term)
  deriving Inhabited
namespace Term
def d : Term → UInt64 | mk d .. => d
def bits : Term → Nat | mk _ b .. => b
def f : Term → Fn | mk _ _ f _ => f
def a : Term → List Term | mk _ _ _ a => a
instance : BEq Term := ⟨fun x y => x.d == y.d⟩
instance : Hashable Term := ⟨d⟩
def mix (x y : UInt64) : UInt64 :=
  let z := (x ^^^ (y * 0x9E3779B97F4A7C15)) * 0xBF58476D1CE4E5B9
  let z := (z ^^^ (z >>> 29)) * 0x94D049BB133111EB
  z ^^^ (z >>> 32)
/-- bytes of ek and ct (ML-KEM-1024) -/
def kemB : Nat × Nat := (1568, 1568)
def app (f : Fn) (a : List Term) : Term :=
  let b := match f, a with
    | .num n, _ => max 64 (n.log2 + 1) | .tup, [] => 8 | .tup, [x] => x.bits + 8 | .tup, _ => (a.map bits).sum | .fix n, _ => 8 * n | .cut b, _ => b
    | .mask, [_, m] => m.bits | .prp, [_, m] => m.bits | .enc, [_, _, m] => m.bits + 128
    | .ek, _ => 8 * kemB.1
    | .ct, _ :: _ => 8 * kemB.2
    | .cert, [_, x] => x.bits + 8 * 32 * 40 | .box _ b, _ => b | _, _ => 256
  mk (a.foldl (fun s x => mix s x.d) (mix 7 (hash f))) b f a
def atom (k : String) (n : Nat) : Term := app (.atom k n) []
/-- what a wrong key gives: the same layout, unrelated contents -/
partial def junk (k : Term) (m : Term) : Term :=
  match m.f with
  | .tup => app .tup (m.a.zipIdx.map fun (x, i) => junk (app (.h "j") [k, app (.num i) []]) x)
  | .fix n => (match m.a.map f with
    | [.num _] => app (.fix n) [app (.num (k.d.toNat % 2 ^ (8 * n))) []]
    | [.tup] => app (.fix n) (m.a.map (junk k))
    | _ => app (.fix n) [app (.cut (8 * n)) [app (.h "junk") [k]]])
  | .num _ => app (.num (1000003 + k.d.toNat % 1000003)) []
  | _ => app (.cut m.bits) [app (.h "junk") [k]]
def inv (g : Fn) (k c : Term) : Term :=
  match c.a with
  | [k', m] => if c.f == g then (if k == k' then m else junk (app (.h "un") [k, c]) m) else junk (app (.h "un") [k, c]) c
  | _ => junk (app (.h "un") [k, c]) c
partial def str (t : Term) (n : Nat := 4) : String :=
  let args := fun _ : Unit => if n == 0 then ".." else ",".intercalate (t.a.map (str · (n-1)))
  match t.f with
  | .atom k i => s!"{k}{i}" | .num i => s!"{i}" | .tup => s!"[{args ()}]" | .fix _ => args ()
  | .h g => s!"{g}({args ()})" | .cut b => s!"cut{b}({args ()})" | .box i b => s!"#{i}:{b}" ++ (if t.a.isEmpty then "" else s!"({args ()})")
  | .mask => s!"mask({args ()})" | .prp => s!"prp({args ()})" | .enc => s!"enc({args ()})" | .ek => s!"ek({args ()})"
  | .ct => s!"ct({args ()})" | .ss => s!"ss({args ()})" | .vk => s!"vk({args ()})" | .sig => s!"sig({args ()})" | .cert => s!"cert({args ()})"
end Term
open Term

instance : Box Term where
  num n := app (.num n) []
  num? t := match t.f with | .num n => some n | _ => none
  tup := app .tup
  tup? t := if t.f == .tup then some t.a else none
  fix n t := app (.fix n) [match t.f with
    | .num k => app (.num (k % 2 ^ (8 * n))) []
    | _ => if t.bits ≤ 8 * n then t else app (.cut (8 * n)) [t]]      -- what does not fit is lost
  unfix t := match t.f, t.a with | .fix _, [x] => x | _, _ => t
  H g := app (.h g)
  cut b t := app (.cut b) [t]
  mask k m := app .mask [k, m]
  unmask := inv .mask
  prp k m := app .prp [k, m]
  unprp := inv .prp
  enc k ad m := app .enc [k, ad, m]
  dec k ad c := match c.f, c.a with | .enc, [k', ad', m] => if k == k' && ad == ad' then some m else none | _, _ => none
  ek s := app .ek [s]
  isEk t := t.f == .ek
  ct e r := app .ct [e, r]
  ss e r := app .ss [e, r]
  decap s c := match c.f, c.a with
    | .ct, [e, r] => (match e.f with
      | .ek => if e.a == [s] then app .ss [e, r] else app (.h "rej") [s, c]
      | _ => app (.h "rej") [s, c])
    | _, _ => app (.h "rej") [s, c]
  vk s := app .vk [s]
  sig s m := app .sig [s, m]
  vfy v m g := match g.f, g.a with | .sig, [s, m'] => v == app .vk [s] && m == m' | _, _ => false
  cert? t := match t.f, t.a with | .cert, [b, x] => some (b, x) | _, _ => none
  size := bits

/-- Knowledge: words held, longest prefix held of each XOF stream, pads used twice. -/
structure Know where
  s : HashSet Term := {}
  cuts : HashMap Term Nat := {}
  pads : HashSet Term := {}
  deriving Inhabited
/-- Atoms that everybody has: the adversary's own, block hashes, public coins. -/
def pubKind (k : String) : Bool := k == "adv" || k == "blk" || k == "ext"
/-- Derivable by construction; words of under `guess` bits are taken as guessed. -/
partial def dedM (K : Know) (guess : Nat) (t : Term) : StateM (HashMap Term Bool) Bool := do
  if K.s.contains t then return true
  match t.f with
  | .num _ => return true
  | .atom k _ => return pubKind k
  | .cert => (match t.a with
    | [b, x] => (match b.f with | .atom "adv" _ => dedM K guess x | _ => return false)   -- a fake header
    | _ => return false)
  | _ =>
    if let some b := (← get)[t]? then return b
    let short := match t.f, t.a with
      | .cut b, [w] => b < guess || K.cuts.getD w 0 ≥ b
      | _, _ => false
    let b ← if short then pure true else
      match t.f, t.a with
      | .mask, [k, m] => pure ((K.pads.contains k || (← dedM K guess k)) && (← dedM K guess m))
      | _, as => as.allM (dedM K guess)
    modify (·.insert t b)
    return b
def Know.ded (K : Know) (t : Term) : Bool := (dedM K 0 t |>.run {}).1
/-- what the adversary may file or submit: words of under 64 bits are guessed or ground -/
def Know.forge (K : Know) (t : Term) : Bool := (dedM K 64 t |>.run {}).1
partial def shortCuts (K : Know) (t : Term) : List Term :=
  if K.ded t then [] else match t.f with
    | .cut b => if b < 128 then [t] else t.a.flatMap (shortCuts K)
    | _ => t.a.flatMap (shortCuts K)
/-- exhaustive search by the adversary: the unknown short words of as, if they hold under 128 bits together -/
def search (K : Know) (as : List Term) : Option (List Term) :=
  let c := (as.flatMap (shortCuts K)).eraseDups
  if (c.map Term.bits).sum < 128 then some c else none
partial def Know.add (K : Know) (t : Term) : Know :=
  if K.s.contains t then K else
  let K := { K with s := K.s.insert t }
  match t.f, t.a with
  | .tup, as | .fix _, as | .cert, as => as.foldl Know.add K
  | .sig, [s, m] => (K.add (vk s)).add m                                       -- (c) signatures hide nothing
  | .cut b, [w] => { K with cuts := K.cuts.insert w (max b (K.cuts.getD w 0)) }
  | _, _ => K
/-- Closure under analysis. -/
partial def Know.close (K : Know) (maul : Bool := false) : Know := Id.run do
  let mut new : List Term := []
  let mut pads : HashMap Term Term := {}
  let mut K' := K
  let mut m0 : HashMap Term Bool := {}
  let mut m1 : HashMap Term Bool := {}
  for t in K.s do
    match t.f, t.a with
    | .enc, [k, _, m] | .prp, [k, m] =>                                        -- (c) the key alone opens
      let (b, m') := (dedM K 128 k).run m1; m1 := m'
      if b then if let some c := search K [k] then new := m :: c ++ new
    | .mask, [k, m] =>
      let (b, m') := (dedM K 128 k).run m1; m1 := m'
      if b then if let some c := search K [k] then new := m :: c ++ new
      if K.pads.contains k then new := m :: new
      if maul then
        let (g, m') := (dedM K 0 m).run m0; m0 := m'
        if g then K' := { K' with pads := K'.pads.insert k }                   -- known plaintext gives the pad
      match pads[k]? with
      | some _ => K' := { K' with pads := K'.pads.insert k }                   -- (c) a pad used twice opens both
      | none => pads := pads.insert k m
    | .ek, [s] =>
      let (g, m') := (dedM K 128 s).run m1; m1 := m'
      if g then if let some c := search K [s] then new := c ++ new
    | .ct, [e, r] =>
      match e.f, e.a with
      | .ek, [s] =>
        let (b, m') := (dedM K 0 s).run m0; m0 := m'
        if b then new := r :: new                                              -- Decaps returns the coins
        let (g, m') := ([e, r].allM (dedM K 128)).run m1; m1 := m'
        if g then if let some c := search K [e, r] then new := c ++ new
      | _, _ => new := r :: new                                                -- (c) a malformed key hides nothing
    | .h _, as | .cut _, as | .ss, as | .vk, as =>                             -- (c) short secrets are searched
      let (b, m') := (as.allM (dedM K 128)).run m1; m1 := m'
      if b then if let some c := search K as then new := c ++ new
    | _, _ => pure ()
  let n := K.s.size + K.pads.size
  K' := new.foldl Know.add K'
  if K'.s.size + K'.pads.size == n then K' else K'.close maul
def know (φ : List Term) (maul : Bool := false) : Know := (φ.foldl Know.add {}).close maul

structure PS where
  memo : HashMap Term Term := {}
  ids : HashMap Term Nat := {}
  ded : HashMap Term Bool := {}
def opaq (key : Term) (b : Nat) (a : List Term := []) : StateM PS Term := do
  let s ← get
  match s.ids[key]? with
  | some i => return app (.box i b) a
  | none => set { s with ids := s.ids.insert key s.ids.size }; return app (.box s.ids.size b) a
partial def layout (m : Term) : Term := match m.f with
  | .tup => tup (m.a.map layout) | .fix n => tup [num n, tup (m.a.map layout)] | .num _ => num 0 | _ => num m.bits
/-- The pattern of a word: rebuilt where its arguments are derivable, else a numbered box with its length. -/
partial def pat (K : Know) (t : Term) : StateM PS Term := do
  if let some p := (← get).memo[t]? then return p
  let dd := fun (x : Term) => (modifyGet fun s => let (b, m) := (dedM K 0 x).run s.ded; (b, { s with ded := m }) : StateM PS Bool)
  let lay := fun (m : Term) => if m.f == .tup || m.a.any (·.f == .tup) && (m.f matches .fix _) then [layout m] else []           -- a wrong key shows the layout
  let p ← match t.f, t.a with
    | .num _, _ => pure t
    | .atom k _, _ => if pubKind k then pure t else opaq t 256
    | .tup, as | .fix _, as | .cert, as => return app t.f (← as.mapM (pat K))
    | .sig, [s, m] => opaq t t.bits [← pat K (vk s), ← pat K m]
    | g, as =>
      if ← as.allM dd then pure (app g (← as.mapM (pat K))) else
      match g, as with
      | .enc, [k, _, m] => if ← dd k then opaq t t.bits [← pat K k, ← pat K m] else opaq t t.bits
      | .mask, [k, m] => if K.pads.contains k then opaq (app (.h "pad of") [k]) t.bits [← pat K m] else opaq t t.bits (lay m)
      | .prp, [_, m] => opaq t t.bits (lay m)
      | .cut b, [w] => opaq (app (.h "xof of") [w]) b
      | .ct, _ => opaq t t.bits [num 1]                                        -- (c) ciphertexts and keys are not fillers
      | .ek, _ => opaq t t.bits [num 2]
      | _, _ => opaq t t.bits
  modify fun s => { s with memo := s.memo.insert t p }
  return p
def pattern (φ : List Term) : Term :=
  let K := know φ
  tup ((φ.mapM (pat K)).run {}).1
/-- The boxes that occur in a pattern: (number, bits). -/
partial def boxes (t : Term) (acc : HashMap Nat Nat := {}) : HashMap Nat Nat :=
  let acc := match t.f with | .box i b => acc.insert i (max b (acc.getD i 0)) | _ => acc
  t.a.foldl (fun s x => boxes x s) acc
/-- Replace x by y everywhere. -/
partial def substM (x y t : Term) : StateM (HashMap Term Term) Term := do
  if t == x then return y
  if t.a.isEmpty then return t
  if let some r := (← get)[t]? then return r
  let r := app t.f (← t.a.mapM (substM x y))
  modify (·.insert t r)
  return r
def subst (x y t : Term) : Term := (substM x y t |>.run {}).1
partial def subterms (t : Term) (acc : HashSet Term := {}) : HashSet Term :=
  if acc.contains t then acc else t.a.foldl (fun s x => subterms x s) (acc.insert t)

end Pay
