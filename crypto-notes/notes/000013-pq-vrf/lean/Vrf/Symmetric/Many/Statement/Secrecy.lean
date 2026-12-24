import Vrf.Symmetric.Many.Statement.Keys
import Vrf.Symmetric.Statement.Named
/-! # Pseudorandomness from the listing game, for many owners

The steps of Statement/Secrecy.lean and Statement/Named.lean for m honest owners. A guess or a hashed statement holds a public key,
and the reductions hand it to the owner of that key. No leading term grows with m but the calls for the keys and the chance of a flawed key. -/
noncomputable section
namespace Vrf.Symmetric.Many
open Classical Common Vrf.Core Function Vole
open Quantum (Code)
open Nizk (World own Asker Ask)
variable {Q G Z W P P' K Y α : Type} {A : Q → Type} {RG : G → Type} {V : Z → Type}
variable (F : Frame RG V W K) (m : ℕ) {rel rel' : F.St → W → Prop} (Γ : Nizk.System rel V P K)

/-- An owner with an input. -/
abbrev Seat := Fin m × F.In
abbrev keys := F.keyed.crowd m
/-- The owners, who give a value with each proof. -/
@[reducible] def proving : System (G ⊕ Z) (Two RG V) :=
  { (keys F m).values with
    output := fun _ _ _ => pure none, Act := Seat F m, Ans := fun _ => F.Val × Option P,
    act := fun pk e k => (fun r => (r.1, k)) <$> (F.proving Γ).act (pk e.1) e.2 (k e.1)
    done := fun _ _ => true, opens := fun l e => (e, true) ∈ l }
abbrev Talk := Two (Two RG V) (proving F m Γ).guessing.Reply
/-- The honest users of the VRF. -/
abbrev users (Y : Type) := (F.scheme Γ Y).system ((F.scheme Γ Y).lasting m false true)
/-- A guess at a value, sent before its input was proved, was right, as a later proof or the list v shows. -/
def Early (v : List (Seat F m × F.Val)) (l : (proving F m Γ).guessing.Log) : Prop := ∃ e y l', ⟨.act (.inr (e, y)), ()⟩ :: l' <:+ l ∧
  (∀ r, ⟨.act (.inl e), r⟩ ∉ l') ∧ ((e, y) ∈ v ∨ ∃ π, ⟨.act (.inl e), (y, π)⟩ ∈ l)
/-- The last word names inputs, whose values are then shown. Two equal public keys also win. -/
def shown : (proving F m Γ).guessing.Goal (List (Seat F m)) := fun w s =>
  (Early F m Γ · s.2.2 ∨ ¬ Injective s.1) <$> w.mapM fun e => (e, ·) <$> (keys F m).value s.1 s.2.1 e
def early (E : Env (G ⊕ Z) (Two RG V)) (B : (proving F m Γ).guessing.Player (List (Seat F m))) : ℝ :=
  (proving F m Γ).guessing.chance E (shown F m Γ) B
/-- A guess y at the input x under the public key p, sent by ask if p has an owner. -/
def tip {m : ℕ} {PK In Val : Type} (pk : Fin m → PK) (ask : (Fin m × In) × Val → Prog Q A Unit) (p : PK) (x : In) (y : Val) : Prog Q A Unit :=
  (holder pk p).elim (pure ()) fun i => ask ((i, x), y)
/-- What is read for all keys. -/
def reads (pk : Fin m → F.PK) : World RG V (Fin m → F.D) := each m fun i => F.read (pk i)

/-- **The spy.** -/
def spy (μ : PMF Y) : Layer (users F m Γ Y).Pub (users F m Γ Y).Tests Prop (Fin m → F.PK) (Talk F m Γ) (List (Seat F m)) :=
  let ask (c : (proving F m Γ).guessing.Ask) := left (R' := fun _ : (F.PK × F.In) × F.Val => Y) (right (R := Two RG V) (call c))
  { σ := (Fin m → F.PK) × List (Seat F m) × (Seat F m → Option Y), Z := (F.PK × F.In) × F.Val, V := fun _ => Y, ν := fun _ => μ
    first pk := pure (pk, pk, [], fun _ => none)
    host
      | .inl (.inl c), s => (·, s) <$> left (left (call c))
      | .inl (.inr z), s => do
        tip s.1 (fun g => ask (.act (.inr g))) z.1.1 z.1.2 z.2
        (·, s) <$> right (call (R := fun _ => Y) z)
      | .inr (.inl (.output e)), s => do
        (some ·, s) <$> right (call (R := fun _ => Y) ((s.1 e.1, e.2), (← ask (.act (.inl e))).1))
      | .inr (.inl (.act (.prove i x _))), s => (fun r => ((r.2.map (r.1, ·), ()), s)) <$> ask (.act (.inl (i, x)))
      | .inr (.inl (.act (.corrupt _))), s => pure (none, s)
      | .inr (.inl (.peek p)), _ => p.elim
      | .inr (.inr e), s => (fun u => (some u, s.1, e :: s.2.1, update s.2.2 e (some u))) <$> (s.2.2 e).elim (sample μ) pure
    last _ s := pure s.2.1 }
abbrev Memo (P : Type) := Seat F m → Option (F.Val × Option P)
/-- **The asker** makes the keys and plays the owners. -/
def asker (good : F.Key → Prop) (once : Prop) :
    Code (Fin m → F.PK) (Talk F m Γ) (List (Seat F m)) Unit (Ask.Reply (S := F.St) (W := W) RG V P) Prop where
  σ := ((Fin m → F.D) × Memo F m P) × (proving F m Γ).guessing.State
  first _ := do let y ← F.up (keys F m).keygen; pure (y.1, (← F.up (reads F m y.1), fun _ => none), y.1, y.2, [])
  host
    | .inr (.act (.inl e)), s => do
      let r ← ((s.1.2 e).filter fun _ => once).elim (do
        let y ← F.up ((keys F m).value s.2.1 s.2.2.1 e); let t ← F.up (left (F.claim (s.2.1 e.1) (s.1.1 e.1) e.2 y))
        (y, ·) <$> call (R := Ask.Reply RG V P) (Ask.prove t (← F.up (left (F.witness t (s.2.2.1 e.1)))))) pure
      pure (r, (s.1.1, update s.1.2 e (some r)), s.2.1, s.2.2.1, ⟨.act (.inl e), r⟩ :: s.2.2.2)
    | c, s => (fun r => (r.1, s.1, r.2)) <$> F.up ((proving F m Γ).guessing.host c s.2)
  last w s := (· ∨ ∃ i, ¬ good (s.2.2.1 i)) <$> F.up (shown F m Γ w s.2)
/-- **The lister** lists each guess at an offset under the owner of the key in its statement. -/
def lister (T : Watch V F.St P) (once : Prop) (y₀ : F.Val) : Code (Fin m → F.PK) (Talk F m Γ) (List (Seat F m)) (Fin m → F.PK)
    (Two (Two RG V) (keys F m).values.guessing.Reply) (List (Fin m × K)) :=
  let ask (c : (keys F m).values.guessing.Ask) := right (R := Two RG V) (call c)
  { σ := (Fin m → F.PK) × (Fin m → F.D) × Memo F m P × Γ.σ × Nizk.Log V
    first pk := do pure (pk, pk, ← left (reads F m pk), fun _ => none, Γ.start, [])
    host
      | .inl (.inl g), s => (·, s) <$> left (left (call g))
      | .inl (.inr z), s => do
        (T.salted z).foldr (fun t w => do tip s.1 (fun g => ask (.act (.inr g))) t.pk t.x t.y; w) (pure ())
        (fun r => (r.1, s.1, s.2.1, s.2.2.1, r.2)) <$> left (F.query Γ z s.2.2.2)
      | .inr (.output _), s => pure (none, s)
      | .inr (.act (.inl e)), s => ((s.2.2.1 e).filter fun _ => once).elim (do
        let o ← (s.2.2.1 e).elim (ask (.output e)) (pure <| some ·.1)
        let y := o.getD y₀
        let t ← left (left (F.claim (s.1 e.1) (s.2.1 e.1) e.2 y))
        let r ← left (own (Γ.simulate t s.2.2.2.1))
        let u ← r.1.elim (pure (r.2, s.2.2.2.2)) fun π => Prod.snd <$> left ((T.audit t π).serve (F.query Γ) (r.2, s.2.2.2.2))
        pure ((y, r.1), s.1, s.2.1, update s.2.2.1 e (some (y, r.1)), u)) fun r => pure (r, s)
      | .inr (.act (.inr g)), s => (·, s) <$> ask (.act (.inr g))
      | .inr (.peek p), _ => p.elim
    last w s := do
      w.foldr (fun e w => do let _ ← ask (.output e); w) (pure ())
      pure ((s.2.2.2.2.flatMap (Γ.guess s.2.2.2.1)).filterMap fun g => (holder s.1 g.1.pk).map (·, g.2)) }
section
variable [Nonempty F.D] [Nonempty F.H] [Nonempty F.X] (Γ' : Nizk.System rel' V P' K) (J : Subjects V F.St) (rc : P → P')
/-- The swap of names with statements, where d holds the data of the keys pk. -/
def swaps {m : ℕ} (pk : Fin m → F.PK) (d : Fin m → F.D) := F.flips fun p => pure ((holder pk p).elim (Classical.arbitrary _) d)
/-- **The renamer.** -/
def renamer : Code (Fin m → F.PK) (Talk F m Γ') (List (Seat F m)) (Fin m → F.PK) (Talk F m Γ) (List (Seat F m)) :=
  let ask (c : (proving F m Γ).guessing.Ask) := right (R := Two RG V) (call c)
  { σ := (Fin m → F.PK) × (Fin m → F.D)
    first pk := (pk, pk, ·) <$> left (reads F m pk)
    host
      | .inl c, s => (·, s) <$> left (J.world (swaps F s.1 s.2) c)
      | .inr (.output _), s => pure (none, s)
      | .inr (.act (.inl e)), s => (fun r => ((r.1, r.2.map rc), s)) <$> ask (.act (.inl e))
      | .inr (.act (.inr g)), s => (·, s) <$> ask (.act (.inr g))
      | .inr (.peek p), _ => p.elim
    last w _ := pure w }
/-- The whole reduction, from a tester of the VRF with named hashes to the listing game. -/
def reduction (T : Watch V F.St P) (once : Prop) (y₀ : F.Val) (μ : PMF Y) (A : (users F m Γ' Y).Tester) :
    (keys F m).values.guessing.Player (List (Fin m × K)) :=
  (lister F m Γ T once y₀).run ((renamer F m Γ Γ' J rc).run ((spy F m Γ' μ).run A))
end

/-- **The outer hash.** -/
def Outer : Prop := Each fun F _ Γ E => ∀ m (Y : Type) (μ : PMF Y) A,
  (users F m Γ Y).pseudorandom (beside E (.random fun _ => μ)) (fun _ => μ) A ≤ early F m Γ E ((spy F m Γ μ).run A)
/-- **Simulated proofs.** -/
def Simulated : Prop := Each fun F _ Γ E => ∀ m T good (once : Prop) y₀ B, F.Honest Γ good → F.Quiet Γ T → (∀ z, Γ.set Γ.start z = none) →
  (∀ s s', Γ.same s s' → s.pk = s'.pk ∧ s.x = s'.x) → (once → ∀ g s w, ∃ π, fixed g (Γ.prove s w) = .pure π) →
  (¬ once → ∀ z, T.salted z = []) → early F m Γ E B ≤ Γ.slack E (T.run ((asker F m Γ good once).run B ())) +
    F.keyed.listingAny m E ((lister F m Γ T once y₀).run B) + F.keyed.flawed m good E
/-- **Names cost nothing.** -/
def Renamed : Prop := EachNamed fun F _ _ _ _ _ Γ' Γ J rc => ∀ m B E o, Math.Steady E → J.Loose o E → F.Renames Γ' Γ J rc →
  Law.Calls o F.keygen 0 → (∀ pk, Law.Calls o (F.read pk) 0) → early F m Γ' E B ≤ early F m Γ E ((renamer F m Γ Γ' J rc).run B)
/-- **Pseudorandomness from hiding,** as Symmetric.Hidden, for m owners and n requests in all. -/
def Hidden : Prop := EachNamed fun {_ _ W P _ _ RG V} F _ _ _ _ _ Γ' Γ J rc => ∀ m E o T good (once : Prop) y₀ (ε : ℕ → ℕ → ℝ),
  Math.Steady E → J.Loose o E → F.Renames Γ' Γ J rc → Law.Calls o F.keygen 0 → (∀ pk, Law.Calls o (F.read pk) 0) →
  F.Honest Γ good → F.Quiet Γ T → (∀ z, Γ.set Γ.start z = none) → (∀ s s', Γ.same s s' → s.pk = s'.pk ∧ s.x = s'.x) →
  (once → ∀ g s w, ∃ π, fixed g (Γ.prove s w) = .pure π) → (¬ once → ∀ z, T.salted z = []) →
  (∀ (B : Asker RG V F.St W P Prop) q n, B.Fits q n → Γ.slack E (T.run B) ≤ ε q n) →
  ∀ (Y : Type) (μ : PMF Y) (A : (users F m Γ' Y).Tester) u n a b, Law.Calls Sum.isRight F.keygen a → (∀ pk, Law.Calls Sum.isRight (F.read pk) b) →
  (∀ k, Law.Calls (below Sum.isRight) (A k) u) → (∀ k, Law.Calls onRequest (A k) n) →
  (users F m Γ' Y).pseudorandom (beside E (.random fun _ => μ)) (fun _ => μ) A ≤
    ε (u + m * (a + 2 * b)) n + F.keyed.listingAny m E (reduction F m Γ Γ' J rc T once y₀ μ A) + F.keyed.flawed m good E
/-- The reduction's calls are those of Symmetric.ReductionCounts, with the reading of each key. -/
def ReductionCounts : Prop := EachNamed fun F _ _ _ _ _ Γ' Γ J rc => ∀ m T once y₀ (Y : Type) (μ : PMF Y) (A : (users F m Γ' Y).Tester) u n l h b pk,
  (∀ pk, Law.Calls Sum.isRight (F.read pk) b) → (∀ k, Law.Calls (below Sum.isRight) (A k) u) → (∀ k, Law.Calls onRequest (A k) n) →
  (∀ k, Law.Calls onChallenge (A k) l) → (∀ k, Law.Calls onOuter (A k) h) → let B := reduction F m Γ Γ' J rc T once y₀ μ A pk
  Law.Calls onValue B (n + l) ∧ (∀ j, (∀ z, (T.salted z).length ≤ j) → Law.Calls onGuess B (h + j * (u + m * b))) ∧
  (∀ t na, (∀ v z, (Γ.guess v z).length ≤ t) → (∀ s π, Law.Calls (fun _ => true) (T.audit s π) na) → Ends (·.length ≤ t * (u + m * b + n * na)) B) ∧
  (∀ a ns na, Law.Calls Sum.isRight F.keygen a → (∀ s v, Law.Calls (fun _ => true) (Γ.simulate s v) ns) → (∀ s π, Law.Calls (fun _ => true) (T.audit s π) na) →
    Law.Calls (onOracle Sum.isRight) B (u + 2 * m * b + n * (ns + na))) ∧
  ∀ o v a b c d e, F.Costs (Sum.elim o fun _ => false) a b c d e → (∀ k, Law.Calls (below (Sum.elim o fun _ => false)) (A k) v) →
    Law.Calls (onOracle (Sum.elim o fun _ => false)) B (v + 2 * m * b + (u + n) * (c + d))
end Vrf.Symmetric.Many
