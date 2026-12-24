import Validator.ValidatorProofs.CoreIface
/-! What the join takes when net and files come after G. -/
open Classical
namespace ByteValidator
open Core
/-- The first 84 bytes of the input of ty (pid, 0, bd, 2, K, E, lag, life) and the bytes of the tables. -/
abbrev Ty := Str × Str
def TyOf (g : Log) (κ : Ty) (ty : Str) (D : List Pt) : Prop := κ.1.length = 84 ∧ ∃ pm u t, dig g 1 (role "pm") κ.2 = some (pm, u) ∧
  dig g 1 (role "id") (κ.1 ++ pm) = some (ty, t) ∧ D = t ++ u
/-- An octet with its type, the calls of its type, its ctx. -/
structure Oc0 extends Oc where
  (κ : Ty) (D : List Pt) (cx : Str)
/-- The leaf of EVERY type, as a function of its bytes (chk is False if they fail a test). nm erases stubs, deps, step, branch. Has: a witness. -/
structure Leaf0 (V : Validator) where
  nm : Stmt → Stmt
  nm_n : ∀ x, (nm x).n = x.n
  so : Ty → Str → Str → List Str → Str → Str → ℕ → Stmt
  ok : Ty → ℕ → Ans → Prop
  places : Ans → List ℕ
  keep : Ty → List Ans → Str → Str → ℕ → Str → Bool
  chk : Ty → Stmt → Str → Str → List Str → List Ans → Prop
  Tied : (Str → Prop) → Stmt → Str → Prop
  Has : Ty → (Str → Prop) → Stmt → Str → Str → Prop
  places_ok : ∀ a, places a ≠ [] ∧ ∀ p ∈ places a, p < 2 ^ 16
  know : ∀ κ x c1 rt (f : ℕ → Str), Core.Safe mL (ok κ) (fun ms as => ∀ T : Finset ℕ, (∀ p ∈ T, p < 2 ^ 16 ∧ keep κ as ms[0]! ms[5]! p (f p)) →
    mL < (U Ans).P (fun a => ok κ 6 a ∧ ∀ p ∈ places a, p ∈ T) → chk κ x c1 rt ms as → ∀ Kn : Str → Prop, (∀ s, Spelled 0 (Rows V T f) s → Kn s) → Has κ Kn x c1 rt) 6 [] []
variable {V : Validator} (L : Leaf0 V)
/-- The report adds the calls of the type to the deps of each round. -/
def Leaf0.pub (o : Oc0) : Octet := ⟨o.rs.map (·.pt), o.rs.map (·.deps ++ o.D), o.xs.length, L.places (o.an 6), o.cx⟩
def Leaf0.Der (g : Log) (o : Oc0) : Prop := (∃ st no, octet g st no = some o.toOc) ∧ (∀ x ∈ o.xs, TyOf g o.κ x.ty o.D ∧ ∃ p q, dig g 1 rNx x.pre = some (x.nx, p) ∧
  nrOf g (o.κ.1.take 31) x.recs.reverse = some (x.nr, q) ∧ x.deps = p ++ q ∧ L.nm x = L.so o.κ x.ty x.pre x.recs x.nx x.nr x.g) ∧ ∀ i < 7, L.ok o.κ i (o.an i)
end ByteValidator
