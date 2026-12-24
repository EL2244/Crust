import Vrf.Transparency.Quantum.Statement.Privacy
import Vrf.Transparency.Statement.Hidden
/-! # Theorem 4 against quantum queries

The game is that of `Vrf.Transparency.Anchored.Theorem4`. No hash is programmed: the keys of hidden entries rest on a game in which
fresh keys are used at hashed points. -/
noncomputable section
namespace Vrf.Transparency.Post
open Classical Common Vrf.Nizk Vrf.Core Alternating Anchored

/-- **The assumption on entry keys.** A request names a place `z`, whose points `pt z` hashes to. At a new place it gets the values of
`f` at these points under a fresh key, or uniform values. A place that comes again is refused. -/
def sealing {Q Pl Key F : Type} {A : Q → Type} [Fintype F] [Nonempty F] [Fintype Key] [Nonempty Key] (E : Env Q A)
    (pt : Pl → Prog Q A (Fin 4 → F)) (f : Key → F → F) (D : Prog (Q ⊕ Pl) (Two A fun _ => Option (Fin 4 → F)) Prop) : ℝ :=
  let play (g : Pl → Prog Q A (Fin 4 → F)) := E.Pr (Prod.fst <$> D.serve (fun
    | .inl c, l => (·, l) <$> call c
    | .inr z, l => if z ∈ l then pure (none, l) else (fun v => (some v, z :: l)) <$> g z) [])
  play (fun z => do let h ← pt z; let k ← sample (unif Key); pure fun i => f k (h i)) - play fun _ => sample (unif _)
/-- One call of a front that stores its proofs if `keep` is set, as in `stored`. -/
def storing {G X U Y Key Pub Z P S : Type} {R : G → Type} {V : Z → Type} {N : ℕ} (keep : Bool) :
    (c : Transparency.Back ((G ⊕ X) ⊕ Z) X S N) → List (S × Option P) →
    Front R X U Y Key Pub V P S N (c.Reply (Hashes R X U V) Y Key Pub P × List (S × Option P))
  | .prove s j j' late, l => (l.find? fun y => keep ∧ y.1 = s).elim
      ((fun π => (π, (s, π) :: l)) <$> call (Transparency.Back.prove s j j' late)) fun y => pure (y.2, l)
  | c, l => (·, l) <$> call c

variable {X Key S F Sh C Sd Z P : Type} [Field F] [AddCommGroup Sh] {V : Z → Type} {N : ℕ} [Fintype F] [Fintype Key] [Nonempty Key]
  [Fintype S] [Nonempty S] (c : Cipher Key F Sh) (T : Tester (Anchored.Says S F Sh) (Key × Key) P V)
/-- All hashes are random oracles, and `E₀` holds the oracles of the proofs. -/
def anchoredWorld [Fintype Sd] [Nonempty Sd] (E₀ : Env Z V) : Env _ (All.Ans X S F C P Sd V) :=
  world (.random fun | .inl c => keyLaw c | .inr (.inl _) => unif _ | .inr (.inr _) => unif _)
    (fun | .name _ => (unif F).map .inl | _ => (unif F).map .inr) E₀
/-- The four further points of a place. -/
def further (z : Pk S F × F) : Prog _ (All.Ans X S F C P Sd V) (Fin 4 → F) := call (Sum.inl (Sum.inl (Sum.inr (Sum.inl z))))
/-- The back with all late generations ideal and all proofs simulated. No generation is under test, so only the oracles are called. -/
def settled (keep : Bool) (q : Transparency.Back (All X S F C P Sd Z) (Arg X S F Sd) (Anchored.Says S F Sh) N)
    (s : List (_ × Option P) × Labelling.Held (Arg X S F Sd) F Key (Pub S F) N × T.σ × List (_ × Fin N × Fin N)) :=
  let L := Anchored.labelling (S := S) (C := C) (P := P) (Sd := Sd) c.E
  (fun r => (r.1.1, r.1.2, r.2)) <$> ((storing keep q s.1).serve (back L T false N) s.2).via (R' := All.Ans X S F C P Sd V) fun
    | .inl (.pass x) => call x | .inl .pub => left (left (L.fake 0)) | .inl (.label _) => pure 0 | .inr _ => pure false
/-- The distinguisher on entry keys. It runs the server once on that back, and asks for the values of each late hidden entry at a
new place. -/
def sealer (keep : Bool) (A : Server X Key S F Sh C P Sd V N Prop) :
    Prog (All X S F C P Sd Z ⊕ Pk S F × F) (Two (All.Ans X S F C P Sd V) fun _ => Option (Fin 4 → F)) Prop :=
  let low q s := left (R' := fun _ : Pk S F × F => Option (Fin 4 → F)) (settled c T keep q s)
  Prod.fst <$> A.serve (fun
    | .inl q, s => (fun r => (r.1, r.2, s.2)) <$> low q s.1
    | .inr (j, late, hid, p, y), s => if late ∧ hid ∧ (p, y) ∉ s.2 then do
        let r ← (do pure (← points p y, ← firstPoint p y) : Below X Key S F Sh C P Sd V N _).serve low s.1
        let v : Option (Fin 4 → F) ← call (Sum.inr (p, y))
        pure ((c.cut 0, Fin.cons r.1.2 r.1.1, v.getD 0), r.2, (p, y) :: s.2)
      else (fun r => (r.1, r.2, (p, y) :: s.2)) <$> (do sealAt c j late p y (← points p y)).serve low s.1)
    (([], ⟨fun _ => none, fun _ => none, fun _ => [], []⟩, T.start, []), [])

/-- **Theorem 4.** With `N` generations and `a` registrations and updates, the advantage is at most two gaps of hiding, two chances
that an honest public key has a second key, 2N advantages against one generation, two against entry keys, and the chance that a new
hidden label meets an earlier one. The attacker's queries are not counted. -/
def Hidden : Prop := ∀ (X Key S F Sh C Sd Z P K : Type) [Field F] [Fintype F] [AddCommGroup Sh] [Fintype Key] [Nonempty Key]
    [Fintype S] [Nonempty S] [Fintype Sd] [Nonempty Sd] [Inhabited C] (V : Z → Type) (N : ℕ) [NeZero N] (c : Cipher Key F Sh)
    (Γ : System (c.rel (S := S)) V P K) (T : Tester _ (Key × Key) P V) (keep : Bool) (dig : Placed S F C → F) (le : F → F → Bool)
    (cutA : List (AnchorRow F) → List (List (AnchorRow F))) (cut : List (CarryRow F Sh) → List (List (CarryRow F Sh)))
    (first : ℕ) (hidden : X → Prop) (E₀ : Env Z V) (a : ℕ) (A : Anchored.Attacker X Key S F Sh C P Sd V N),
  let M b := Anchored.run c dig le cutA cut first hidden b A
  let B b := stored keep (sealed c (M b))
  let L := Anchored.labelling c.E
  let W := anchoredWorld E₀
  Setting F Sh → (unif F).map c.cut = unif Key → (∀ l, ∀ s ∈ cutA l, s ⊆ l) → (∀ l, ∀ s ∈ cut l, s ⊆ l) →
  Law.Calls (· matches .put ..) A a →
  |W.Pr (L.real Γ (B false)) - W.Pr (L.real Γ (B true))| ≤
    ∑ b, (max (gap Γ T W (only c.rel) (kept keep (asker L Anchored.Says.pubs (sealed c (M b)))))
        (gap Γ T W (only c.rel) (kept keep (asker L Anchored.Says.pubs (Not <$> sealed c (M b))))) + doubles L.opens W (namer L Γ Anchored.Says.pubs keep (sealed c (M b)))) +
    ∑ b, ∑ t : Fin N, |fresh L W t (teller L T false t (B b))| +
    ∑ b, |sealing W further (fun k => c.E k) (sealer c T keep (M b))| + 2 * (a * N) ^ 2 / Fintype.card F
end Vrf.Transparency.Post
