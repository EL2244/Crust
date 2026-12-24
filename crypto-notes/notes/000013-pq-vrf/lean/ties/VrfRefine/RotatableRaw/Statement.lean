import VrfRefine.Rotatable.Statement.Hiding
import VrfRefine.Raw.Statement.Cells
/-! # The games of rotatable-vrf with oracles on strings

G gives L bytes at each string, for SHAKE128 (left) and SHAKE256 (right), which are taken as two independent random oracles. The attacker calls G alone, at any string, and gets all
L bytes. The code runs on any outside calls X G that compute the table read from G. The bounds are those of Rotatable. -/
noncomputable section
namespace VrfRefine.RotatableRaw
open Classical rotatable_vrf Vrf.Transparency Vrf.Transparency.Bytes Common Rotatable
open Rust (bytes)
abbrev Block (L : ℕ) := Fin L → Fin 256
abbrev Oracle (L : ℕ) := Bytes ⊕ Bytes → Block L
abbrev Caller (L : ℕ) := Prog (Bytes ⊕ Bytes) fun _ => Block L
variable (cap : ℕ) {L : ℕ} {α : Type}
/-- The first cap bits, as `RotatableHash.shake` reads them. -/
def cut (v : Block L) : Fin (2 ^ cap) := .ofNat _ (number ((List.ofFn v).take ((cap + 7) / 8)))
def table (G : Oracle L) : Table cap := fun z => cut cap (G z.text)
/-- A with the answers of G. A call at the text of a point also calls the point, so that an extractor sees it. -/
def seen (G : Oracle L) (A : Caller L α) : Run cap α :=
  A.via fun s => if h : ∃ z : Pt, z.text = s then (fun _ => G s) <$> call h.choose else pure (G s)
/-- **The reduction** answers the text of a point by one call of the point and private bytes that fit, and other strings in private. -/
def turned (A : Caller L α) : Run cap α :=
  ((Raw.single (fun _ => True) Pt.text fun _ => cut cap).bridge fun _ => unif _).layer.run (fun _ : Unit => A) ()
/-- The mean of f over uniform G exists and is at most ε. -/
def Below (f : Oracle L → ℝ) (ε : ℝ) : Prop := ∃ p ≤ ε, Raw.Mean (fun _ => unif _) f p
/-- A gets the answers of G. A call costs one call. A judge that reads G's table after A has the chance of the model at the reduction. -/
def Turns : Prop := ∀ cap L, cap ≤ 8 * L → ∀ (α : Type) (A : Caller L α), (∀ G g, fixed g (seen cap G A) = fixed G A) ∧
  (∀ q, Law.Calls (fun _ => true) A q → Asks (turned cap A) q ∧ ∀ G, Asks (seen cap G A) q) ∧ ∀ w : α → Run cap Prop,
    Raw.Mean (fun _ => unif _) (fun G => (Env.fixed (table cap G)).Pr (seen cap G A >>= w)) ((Env.random (law cap)).Pr (turned cap A >>= w))
/-- Few oracles give a table that stalls. -/
def Seldom : Prop := ∀ cap L, 137 ≤ cap → cap ≤ 8 * L →
  Below (fun G : Oracle L => if Stalls (table cap G) then 1 else 0) (2 ^ 256 * (1 - passes) ^ 2 ^ 32)

/-- A claim on all families of outside calls, one for each oracle. -/
def OnStrings (P : ℕ → ∀ {L : ℕ}, (Oracle L → Ext) → Prop) : Prop :=
  ∀ cap L (X : Oracle L → Ext), 2 ^ 25 ≤ cap → cap ≤ 8 * L → (∀ G, Computes (X G) (table cap G)) → P cap X
/-- A makes at most q calls of G and lists at most m proofs, each for at most D names, or for more than the crate takes. -/
def Within (D : ℕ) (A : Caller L (List Item)) (q m : ℕ) : Prop :=
  D ≤ 2 ^ 16 ∧ Law.Calls (fun _ => true) A q ∧ Leaves (fun l => l.length ≤ m ∧ ∀ c ∈ l, c.2.1.names ≤ D ∨ 2 ^ 16 < c.2.1.names) A
/-- **Accepted proofs yield keys that bear their claims out.** The extractor watches the one run of A on G. -/
def Knows (X : Oracle L → Ext) : Prop := ∀ h D A q m, Within D A q m → (∀ G, Asks (mine h D (seen cap G A)) (spent D q m)) ∧
  Below (fun G => (Env.fixed (table cap G)).Pr do
    let r ← mine h D (seen cap G A); fooled (X G) r.items fun long => {k | k ∈ r.keys long}) (err D q m) ∧
  Below (fun G => (Env.fixed (table cap G)).Pr do let l ← seen cap G A; fooled (X G) l fun _ => .univ) (err D q m)
/-- The game f costs the error of extraction, the chance of the reduction to binding, and ε. -/
def Bound (long : Bool) (f : Oracle L → ℝ) (A : Caller L (List Item)) (ε : ℝ) : Prop := ∀ h D q m, Within D A q m →
  let B := binder h D long (turned cap A)
  Below f (err D q m + binds long B + ε) ∧ Asks B (spent D q m) ∧ Leaves (·.length ≤ 8 * m ^ 3) B
variable (X : Oracle L → Ext)
/-- **No forks under any key,** at one size of key. -/
def Unique : Prop := ∀ long odd (A : Caller L ((Octets × Octets × Among) × Among)),
  Bound cap long (fun G => (vrf (X := X G) long odd).forks (.fixed (table cap G)) fun _ => seen cap G A)
    ((fun a => offer long a.1.1 a.1.2.1 a.1.2.2 ++ offer long a.1.1 a.1.2.1 a.2) <$> A) 0
/-- **Under one key, two names share a label only if they share a hash.** -/
def Apart : Prop := ∀ long odd (A : Caller L (Octets × (Octets × Among) × Octets × Among)) q, Law.Calls (fun _ => true) A q →
  Bound cap long (fun G => (vrf (X := X G) long odd).collides (.fixed (table cap G)) fun _ =>
      (fun a => ((a.1, a.2.1), (a.1, a.2.2))) <$> seen cap G A)
    ((fun a => offer long a.1 a.2.1.1 a.2.1.2 ++ offer long a.1 a.2.2.1 a.2.2.2) <$> A) ((q + 2) ^ 2 / 2 ^ 321)
/-- **No audited row holds one of a name's two labels without the other.** -/
def Moves : Prop := ∀ long (A : Caller L Move), Bound cap long (fun G => strays long (table cap G) (X G) (seen cap G A))
  ((fun o => (long, .rotation o.old o.new o.y o.y', o.π) :: offer long o.old o.x o.a ++ offer long o.new o.x o.a') <$> A) 0

/-! ## Hiding -/
/-- A client calls G and the server. -/
abbrev Client (L : ℕ) := Prog ((Bytes ⊕ Bytes) ⊕ Order) (Two (fun _ => Block L) fun _ => Option Bytes) Prop
def serving (D : ℕ) (X : Ext) (B : Client L) : Caller L Prop := B.via fun
  | .inl s => call s
  | .inr o => if o.2.large D then pure none else
      (fun s => got (proof o (Rust.unbytes (.ofFn s)))) <$> sample (unif (Fin (2 ^ 15) → Fin 256))
/-- The reduction, which passes orders on. -/
def met (B : Client L) : Rotatable.Client cap :=
  ((Raw.single (fun _ => True) Pt.text fun _ => cut cap).bridge fun _ => unif _).turn (fun _ : Unit => B) ()
/-- **The proofs hide the keys,** for q calls of G and n orders. -/
def Hidden : Prop := ∀ h D t (B : Client L) q n, D ≤ 2 ^ 16 → 0 < t → Law.Calls Sum.isLeft B q → Law.Calls Sum.isRight B n →
  let B' := met cap B; Law.Calls Sum.isLeft B' q ∧ Law.Calls Sum.isRight B' n ∧
  Below (fun G => (Env.fixed G).Pr (serving D (X G) B)) (simulated D h t B' + recovers D h t B' + leak D t q n) ∧
  Below (fun G => -(Env.fixed G).Pr (serving D (X G) B)) (-simulated D h t B' + recovers D h t B' + leak D t q n)
end VrfRefine.RotatableRaw
