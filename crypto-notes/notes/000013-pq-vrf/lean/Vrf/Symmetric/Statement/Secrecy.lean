import Vrf.Symmetric.Statement.Frame
import Vrf.Nizk.Statement.Reductions
import Vrf.Math.Steady
/-! # What holds for each frame: uniqueness, and pseudorandomness from the listing game

The paragraphs "Uniqueness" and "Pseudorandomness" of designs/d-symmetric/proofs.md, section 6. E is any mixture of tables. -/
noncomputable section
namespace Vrf.Symmetric
open Classical Common Vrf.Core Function
open Quantum (Code)
open Nizk (World own Asker Ask)
variable {G Z W P K Y α β : Type} {RG : G → Type} {V : Z → Type}
namespace Frame
variable (F : Frame RG V W K) {rel : F.St → W → Prop} (Γ : Nizk.System rel V P K)

/-! ## Uniqueness -/
/-- **The liar** checks the listed claims, and gives the statement and the proof of the first that passes with no witness, or of c₀. -/
def liar (c₀ : (F.core Γ).Claim) (A : Unit → World RG V (List (F.core Γ).Claim)) : World RG V (F.St × P) := do
  let c ← (← A ()).foldr (fun c w => do
    let s ← F.stmt c.1 c.2.1 c.2.2.1
    if (← own (Γ.verify s c.2.2.2)) = true ∧ ¬ ∃ w, rel s w then pure c else w) (pure c₀)
  pure (← F.stmt c.1 c.2.1 c.2.2.1, c.2.2.2)
/-- The chance that a listed key has two openings. -/
def ambiguous (E : Env (G ⊕ Z) (Two RG V)) (A : Unit → World RG V (List (F.core Γ).Claim)) : ℝ :=
  E.Pr do anyOf (← A ()) fun c => F.twice c.1

/-! ## From outputs to values -/
/-- The owner who gives a value with each proof, also if the prover gives up, and no value otherwise. -/
@[reducible] def proving : System (G ⊕ Z) (Two RG V) :=
  { F.keyed.values with
    output := fun _ _ _ => pure none, Act := F.In, Ans := fun _ => F.Val × Option P,
    act := fun pk x k => do
      let y ← F.keyed.value pk k x; let s ← F.stmt pk x y
      pure ((y, ← own (Γ.prove s (← left (F.witness s k)))), k)
    done := fun _ _ => true, opens := fun l x => (x, true) ∈ l }
/-- One honest user of the VRF. A request for a proof opens its input, also if no proof comes. -/
abbrev user (Y : Type) := (F.scheme Γ Y).system ((F.scheme Γ Y).lasting 1 false true)
/-- A guess at a value, sent before its input was proved, was right, as a later proof or the list v shows. -/
def Early (v : List (F.In × F.Val)) (l : (F.proving Γ).guessing.Log) : Prop := ∃ x y l', ⟨.act (.inr (x, y)), ()⟩ :: l' <:+ l ∧
  (∀ r, ⟨.act (.inl x), r⟩ ∉ l') ∧ ((x, y) ∈ v ∨ ∃ π, ⟨.act (.inl x), (y, π)⟩ ∈ l)
/-- The last word names inputs, whose values are then shown. -/
def shown : (F.proving Γ).guessing.Goal (List F.In) := fun w s =>
  (F.Early Γ · s.2.2) <$> w.mapM fun x => (x, ·) <$> F.keyed.value s.1 s.2.1 x
def early (E : Env (G ⊕ Z) (Two RG V)) (B : (F.proving Γ).guessing.Player (List F.In)) : ℝ := (F.proving Γ).guessing.chance E (F.shown Γ) B
/-- **The spy** holds H′ and answers challenges by draws. It hands in each call of H′ at pk as a guess. For an output it asks
for the proof, and at the end it names the challenged inputs. -/
def spy (μ : PMF Y) : Layer (F.user Γ Y).Pub (F.user Γ Y).Tests Prop F.PK (Two (Two RG V) (F.proving Γ).guessing.Reply) (List F.In) :=
  let ask (c : (F.proving Γ).guessing.Ask) := left (R' := fun _ : (F.PK × F.In) × F.Val => Y) (right (R := Two RG V) (call c))
  { σ := F.PK × List F.In × (F.In → Option Y), Z := (F.PK × F.In) × F.Val, V := fun _ => Y, ν := fun _ => μ
    first pk := pure (fun _ => pk, pk, [], fun _ => none)
    host
      | .inl (.inl c), s => (·, s) <$> left (left (call c))
      | .inl (.inr z), s => do
        if z.1.1 = s.1 then ask (.act (.inr (z.1.2, z.2)))
        (·, s) <$> right (call (R := fun _ => Y) z)
      | .inr (.inl (.output e)), s => do
        (some ·, s) <$> right (call (R := fun _ => Y) ((s.1, e.2), (← ask (.act (.inl e.2))).1))
      | .inr (.inl (.act (.prove _ x _))), s => (fun r => ((r.2.map (r.1, ·), ()), s)) <$> ask (.act (.inl x))
      | .inr (.inl (.act (.corrupt _))), s => pure (none, s)
      | .inr (.inl (.peek p)), _ => p.elim
      | .inr (.inr e), s => (fun u => (some u, s.1, e.2 :: s.2.1, update s.2.2 e.2 (some u))) <$> (s.2.2 e.2).elim (sample μ) pure
    last _ s := pure s.2.1 }

/-! ## From proofs to simulated proofs -/
/-- Code of the scheme, run by an adversary against the proof system. -/
def up (p : World RG V α) : Asker RG V F.St W P α := p.via fun | .inl g => call (Ask.other g) | .inr z => call (Ask.hash z)
/-- The statement at x with the value y, where d was read at the start. -/
def claim (pk : F.PK) (d : F.D) (x : F.In) (y : F.Val) : Prog G RG F.St := do pure ⟨pk, x, y, d, ← F.point pk x, ← F.extra pk x y⟩
/-- The answers to requests for proofs. -/
abbrev Memo := F.In → Option (F.Val × Option P)
/-- **The asker** makes the key, plays the owner, and has its proofs made, with once for each input once only. It accepts after
an early guess, or if the key is not good. -/
def asker (good : F.Key → Prop) (once : Prop) :
    Code F.PK (Two (Two RG V) (F.proving Γ).guessing.Reply) (List F.In) Unit (Ask.Reply (S := F.St) (W := W) RG V P) Prop where
  σ := (F.D × F.Memo (P := P)) × (F.proving Γ).guessing.State
  first _ := do let y ← F.up F.keygen; pure (y.1, (← F.up (F.read y.1), fun _ => none), y.1, y.2, [])
  host
    | .inr (.act (.inl x)), s => do
      let r ← ((s.1.2 x).filter fun _ => once).elim (do
        let y ← F.up (F.keyed.value s.2.1 s.2.2.1 x); let t ← F.up (left (F.claim s.2.1 s.1.1 x y))
        (y, ·) <$> call (R := Ask.Reply RG V P) (Ask.prove t (← F.up (left (F.witness t s.2.2.1))))) pure
      pure (r, (s.1.1, update s.1.2 x (some r)), s.2.1, s.2.2.1, ⟨.act (.inl x), r⟩ :: s.2.2.2)
    | c, s => (fun r => (r.1, s.1, r.2)) <$> F.up ((F.proving Γ).guessing.host c s.2)
  last w s := (· ∨ ¬ good s.2.2.1) <$> F.up (F.shown Γ w s.2)
end Frame
/-- What a form of the proof adds for hiding: the statements that a query hashes into a salt, and a check of each proof. -/
structure Watch (V : Z → Type) (S P : Type) where (salted : Z → List S) (β : Type) (audit : S → P → Prog Z V β)
/-- Nothing is added. -/
def Watch.none {S : Type} : Watch V S P := ⟨fun _ => [], Unit, fun _ _ => pure ()⟩
section
variable {S : Type} (T : Watch V S P)
def Watch.host : (c : Ask G Z S W) → List S × List S × Prop → Asker RG V S W P (c.Reply RG V P × List S × List S × Prop)
  | .other g, u => (·, u) <$> call (Ask.other g)
  | .hash z, u => (·, T.salted z ++ u.1, u.2) <$> call (Ask.hash z)
  | .prove s w, u => do
    let some π ← call (R := Ask.Reply RG V P) (Ask.prove s w) | pure (Option.none, u)
    let _ ← (T.audit s π).via fun z => call (Ask.hash z)
    pure (some π, u.1, s :: u.2.1, u.2.2 ∨ s ∈ u.1 ∧ s ∉ u.2.1)
/-- B with the checks, which also accepts if a statement was hashed into a salt before its first proof. -/
def Watch.run (B : Asker RG V S W P Prop) : Asker RG V S W P Prop := (fun r => r.1 ∨ r.2.2.2) <$> B.serve T.host ([], [], False)
end
namespace Frame
variable (F : Frame RG V W K) {rel : F.St → W → Prop} (Γ : Nizk.System rel V P K) (T : Watch V F.St P)
/-- A query, answered with the points that the simulator has set, and written down. -/
def query (z : Z) (t : Γ.σ × Nizk.Log V) : World RG V (V z × Γ.σ × Nizk.Log V) :=
  (fun v => (v, t.1, ⟨z, v⟩ :: t.2)) <$> own (Γ.patched t.1 z)
/-- **The lister** sees values alone and simulates the proofs. It asks for each value once, hands on the guesses at values,
those in salts among them, and lists the guesses at the offset that the queries stand for. No value is missing, so y₀ is not read. -/
def lister (once : Prop) (y₀ : F.Val) :
    Code F.PK (Two (Two RG V) (F.proving Γ).guessing.Reply) (List F.In) F.PK (Two (Two RG V) F.keyed.values.guessing.Reply) (List K) :=
  let ask (c : F.keyed.values.guessing.Ask) := right (R := Two RG V) (call c)
  { σ := F.PK × F.D × F.Memo (P := P) × Γ.σ × Nizk.Log V
    first pk := do pure (pk, pk, ← left (F.read pk), fun _ => none, Γ.start, [])
    host
      | .inl (.inl g), s => (·, s) <$> left (left (call g))
      | .inl (.inr z), s => do
        (T.salted z).foldr (fun t w => do ask (.act (.inr (t.x, t.y))); w) (pure ())
        (fun r => (r.1, s.1, s.2.1, s.2.2.1, r.2)) <$> left (F.query Γ z s.2.2.2)
      | .inr (.output _), s => pure (none, s)
      | .inr (.act (.inl x)), s => ((s.2.2.1 x).filter fun _ => once).elim (do
        let o ← (s.2.2.1 x).elim (ask (.output x)) (pure <| some ·.1)
        let y := o.getD y₀
        let t ← left (left (F.claim s.1 s.2.1 x y))
        let r ← left (own (Γ.simulate t s.2.2.2.1))
        let u ← r.1.elim (pure (r.2, s.2.2.2.2)) fun π => Prod.snd <$> left ((T.audit t π).serve (F.query Γ) (r.2, s.2.2.2.2))
        pure ((y, r.1), s.1, s.2.1, update s.2.2.1 x (some (y, r.1)), u)) fun r => pure (r, s)
      | .inr (.act (.inr g)), s => (·, s) <$> ask (.act (.inr g))
      | .inr (.peek p), _ => p.elim
    last w s := do
      w.foldr (fun x w => do let _ ← ask (.output x); w) (pure ())
      pure ((s.2.2.2.2.flatMap (Γ.guess s.2.2.2.1)).map Prod.snd) }
/-- The code of the key calls the proof's oracles only where a query is no guess and no salt. -/
def Quiet : Prop := ∃ loud : Z → Bool, (∀ z, ¬ loud z → T.salted z = [] ∧ ∀ u v, Γ.guess u ⟨z, v⟩ = []) ∧
  Law.Calls (Sum.elim (fun _ => false) loud) F.keygen 0 ∧ ∀ pk, Law.Calls (Sum.elim (fun _ => false) loud) (F.read pk) 0
end Frame

/-- A claim on each frame with a proof system, in each mixture of tables. -/
def Each (C : ∀ {G Z W P K : Type} {RG : G → Type} {V : Z → Type} (F : Frame RG V W K) (rel : F.St → W → Prop),
    Nizk.System rel V P K → Env (G ⊕ Z) (Two RG V) → Prop) : Prop :=
  ∀ (G Z W P K : Type) (RG : G → Type) (V : Z → Type) (F : Frame RG V W K) rel (Γ : Nizk.System rel V P K) E, Math.Steady E → C F rel Γ E
/-- **Uniqueness.** A wrong value is a false statement with an accepted proof, or its key has two openings. -/
def Unique : Prop := Each fun F rel Γ E => F.Forces rel → (∀ s π, NoDraw (Γ.verify s π)) → ∀ c₀ A,
  (F.core Γ).wrong E F.truth A ≤ Γ.sound E (F.liar Γ c₀ A) + F.ambiguous Γ E A
/-- **The outer hash.** An unopened output is uniform unless H′ is asked at its value. -/
def Outer : Prop := Each fun F _ Γ E => ∀ (Y : Type) (μ : PMF Y) A,
  (F.user Γ Y).pseudorandom (beside E (.random fun _ => μ)) (fun _ => μ) A ≤ F.early Γ E ((F.spy Γ μ).run A)
/-- **Simulated proofs.** What an attacker guesses beside proofs, it lists from values alone. -/
def Simulated : Prop := Each fun F _ Γ E => ∀ T good (once : Prop) y₀ B, F.Honest Γ good → F.Quiet Γ T → (∀ z, Γ.set Γ.start z = none) →
  (∀ s s', Γ.same s s' → s.x = s'.x) → (once → ∀ g s w, ∃ π, fixed g (Γ.prove s w) = .pure π) → (¬ once → ∀ z, T.salted z = []) →
  F.early Γ E B ≤ Γ.slack E (T.run ((F.asker Γ good once).run B ())) +
    F.keyed.listing E ((F.lister Γ T once y₀).run B) + E.Pr ((¬ good ·.2) <$> F.keygen)
end Vrf.Symmetric
