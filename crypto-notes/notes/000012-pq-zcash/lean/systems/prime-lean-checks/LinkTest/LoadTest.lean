import LinkTest.RemainingRows
/-! The load test. -/
namespace PrimeDesign.CircuitLink
abbrev App := Ctx → File → G Unit
def kidG (X : Ctx) (f : File) (i : Nat) (t : K) (l : HF × Dv) : G Unit := chk (t = 0 || i + 1 < f.kid.length / 4 && X.ed l.2 (f.root i) && X.e l.1.t (X.k t))
def Rule.go (p : Rule) : App := fun X f => do
  let l ← head X; let r ← head X; let o ← head X; eqd X o.2 f.pub; kidG X f 0 p.tl l; kidG X f 1 p.tr r; seek 0; p.run X l.1 r.1 o.1
/-- The signer's rows are assumed on these two words. -/
def sigG (X : Ctx) (key msg : Dv) : G Unit := chk (X.sig.any fun p => X.ed key (dAt p.1) && X.ed msg (dAt p.2))
/-- A hint: rising bits to split on. Programs to try, by the values taken so far (last first). -/
abbrev Sel := Ctx → File → List Form
structure Plan where (first : Sel) (more : List Sel) (apps : List Nat → List App)
def Ctx.at (X : Ctx) (u : List Form) (k : Nat) : Ctx := X.under (u.zipIdx.map fun x => if k ≤ x.2 then add x.1 (X.k 1) else x.1)
def splits (apps : List Nat → List App) (f : File) : List Sel → List Nat → Ctx → Bool
  | [], ks, X => X.bad || (apps ks).any fun p => p X f 0 fun _ _ => true
  | s :: r, ks, X => X.bad || let u := s X f; rising X u && (List.range u.length).all fun k => splits apps f r (k :: ks) (X.at u k)
def Plan.covered (p : Plan) (f : File) (X : Ctx) (u : List Form) : List Nat := (List.range u.length).filter fun k => splits p.apps f p.more [k] (X.at u k)
def load (ps : List Plan) (X : Ctx) (f : File) : Option Form :=
  ps.findSome? fun p => let u := p.first X f
    if rising X u then let ks := p.covered f X u; if ks = [] then none else some (N X.m (ks.foldr (fun k s => add ((hot u).getD k []) s) [])) else none
/-- The i-th chain of length n; a bit. -/
def nth (n i : Nat) : Sel := fun X _ => (X.us.filter (·.length = n)).getD i []
def onBit (g : Ctx → File → Form) : Sel := fun X f => [g X f, X.k 1]
end PrimeDesign.CircuitLink
