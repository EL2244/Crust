import Vrf.Symmetric.Many.Statement.Ascon
import Vrf.Symmetric.Statement.DeltaBridge
/-! # Simulation of the whole VRF against classical queries, for many users

The steps of Statement/Delta.lean and Statement/DeltaBridge.lean for m honest users. -/
noncomputable section
namespace Vrf.Symmetric.Many
open Classical Common Vrf.Core Function Vole Fintype AsconVrf Vrf.Ascon
open Quantum (Code Tabled)
open Nizk (World own)
section Frames
variable {G Z W P P' K Y : Type} {RG : G → Type} {V : Z → Type}
variable (F : Frame RG V W K) (m : ℕ) {rel rel' : F.St → W → Prop} (Γ' : Nizk.System rel' V P' K)
/-- The owner and input of a point of H′, if d shows its value there. -/
def known {m : ℕ} (pk : Fin m → F.PK) (d : Seat F m → Option F.Val) (z : (F.PK × F.In) × F.Val) : Option (Seat F m) :=
  (holder pk z.1.1).bind fun i => if d (i, z.1.2) = some z.2 then some (i, z.1.2) else none
abbrev Plays (Y : Type) := Two (Two (Two RG V) fun _ : (F.PK × F.In) × F.Val => Y) (users F m Γ' Y).Reply
/-- **The keeper** of H′ and of the table of outputs. -/
def keeper (μ : PMF Y) : Layer (users F m Γ' Y).Pub (Plays F m Γ' Y) Prop (Fin m → F.PK) (Talk F m Γ') (Prop × List (Seat F m)) :=
  let ask (c : (proving F m Γ').guessing.Ask) := left (R' := fun _ : (F.PK × F.In) × F.Val ⊕ Seat F m => Y) (right (R := Two RG V) (call c))
  { σ := (Fin m → F.PK) × List (Seat F m) × (Seat F m → Option F.Val), Z := (F.PK × F.In) × F.Val ⊕ Seat F m, V := fun _ => Y, ν := fun _ => μ
    first pk := pure (pk, pk, [], fun _ => none)
    host
      | .inl (.inl c), s => (·, s) <$> left (left (call c))
      | .inl (.inr z), s => (known F s.1 s.2.2 z).elim (do
          tip s.1 (fun g => ask (.act (.inr g))) z.1.1 z.1.2 z.2
          (·, s) <$> right (call (R := fun _ => Y) (.inl z))) fun e => (·, s) <$> right (call (R := fun _ => Y) (.inr e))
      | .inr (.output e), s => (some ·, s.1, e :: s.2.1, s.2.2) <$> right (call (R := fun _ => Y) (.inr e))
      | .inr (.act (.prove i x _)), s =>
        (fun r => ((r.2.map (r.1, ·), ()), s.1, s.2.1, update s.2.2 (i, x) (some r.1))) <$> ask (.act (.inl (i, x)))
      | .inr (.act (.corrupt _)), s => pure (none, s)
      | .inr (.peek p), _ => p.elim
    last a s := pure (a, s.2.1) }
variable [Nonempty F.D] [Nonempty F.H] [Nonempty F.X] (Γ : Nizk.System rel V P K) (J : Subjects V F.St) (rc : P → P') (once : Prop)
abbrev Mimic := (Fin m → F.PK) × (Fin m → F.D) × Memo F m P × Γ.σ
def seen (c : G ⊕ Z) (s : Mimic F m Γ) : World RG V (Two RG V c) :=
  (J.world (swaps F s.1 s.2.1) c).via fun | .inl g => left (call g) | .inr z => own (Γ.patched s.2.2.2 z)
def faked {Q : Type} {A : Q → Type} (up : (c : G ⊕ Z) → Prog Q A (Two RG V c)) (value : Prog Q A F.Val) (x : Seat F m) (s : Mimic F m Γ) :
    Prog Q A ((F.Val × Option P') × Mimic F m Γ) :=
  (fun r => ((r.1.1, r.1.2.map rc), r.2)) <$> ((s.2.2.1 x).filter fun _ => once).elim (do
    let y ← value; let t ← (left (F.claim (s.1 x.1) (s.2.1 x.1) x.2 y)).via up; let r ← (own (Γ.simulate t s.2.2.2)).via up
    pure ((y, r.1), s.1, s.2.1, update s.2.2.1 x (some (y, r.1)), r.2)) fun r => pure (r, s)
/-- **The teller** asks for values, simulates the proofs and makes no test. -/
def teller (y₀ : F.Val) : Code (Fin m → F.PK) (Talk F m Γ') (Prop × List (Seat F m)) (Fin m → F.PK)
    (Two (Two RG V) (F.keyed.testedAny m).Reply) Prop where
  σ := Mimic F m Γ
  first pk := do pure (pk, pk, ← left (reads F m pk), fun _ => none, Γ.start)
  host
    | .inl c, s => (·, s) <$> left (seen F m Γ J c s)
    | .inr (.output _), s => pure (none, s)
    | .inr (.act (.inl x)), s => faked F m Γ rc once (fun c => left (call c))
      ((·.getD y₀) <$> right (call (R := (F.keyed.testedAny m).Reply) (.output x))) x s
    | .inr (.act (.inr _)), s => pure ((), s)
    | .inr (.peek p), _ => p.elim
  last w _ := pure w.1
/-- **The simulator** shows independent public keys of law ω and draws values of law η. -/
def simulator (Y : Type) (ω : PMF F.PK) (η : PMF F.Val) : (users F m Γ' Y).Sim :=
  let up (c : G ⊕ Z) : (users F m Γ' Y).Reads (fun _ : Seat F m => F.Val) _ := left (left (left (call c)))
  let outer (z : (F.PK × F.In) × F.Val) : (users F m Γ' Y).Reads (fun _ : Seat F m => F.Val) Y := left (left (right (call z)))
  { τ := Mimic F m Γ, Z := Seat F m, V := fun _ => F.Val, ν := fun _ => η
    start := do let pk ← sample (each m fun _ => ω); pure (pk, pk, ← (reads F m pk).via up, fun _ => none, Γ.start)
    oracle
      | .inl c, s => (·, s) <$> (seen F m Γ J c s).via up
      | .inr z, s => (·, s) <$> (known F s.1 (fun e => (s.2.2.1 e).map Prod.fst) z).elim (outer z) fun e => do
          (← right (call (R := fun _ => Option Y) e)).elim (outer z) pure
    defined _ _ := pure true
    agrees | .prove .., s => pure (true, s) | .corrupt _, s => pure (false, s)
    act
      | .prove i x _, _, s => (fun r => ((r.1.2.map (r.1.1, ·), ()), r.2)) <$> faked F m Γ rc once up (left (right (call (i, x)))) (i, x) s
      | .corrupt _, _, s => pure (none, s)
    keeps | .prove .., _ => Hop.leaves_map _ fun _ => Bool.or_true _ | .corrupt _, _ => rfl }
variable (T : Watch V F.St P) (y₀ : F.Val) (μ : PMF Y) (A : (users F m Γ' Y).Player Prop)
/-- The players of the two games. -/
def listed : (keys F m).values.guessing.Player (List (Fin m × K)) :=
  (lister F m Γ T once y₀).run ((renamer F m Γ Γ' J rc).run fun pk => Prod.snd <$> (keeper F m Γ' μ).run A pk)
def told : (F.keyed.testedAny m).Player Prop := (teller F m Γ' Γ J rc once y₀).run ((keeper F m Γ' μ).run A)
end Frames

/-- **δ from hiding,** under the premises of Hidden. -/
def Simulable : Prop := EachNamed fun {_ _ W P _ _ RG V} F _ _ _ _ _ Γ' Γ J rc => ∀ m E o T good (once : Prop) y₀ (ε : ℕ → ℕ → ℝ),
  Tabled E (fun _ => true) → J.Loose o E → F.Renames Γ' Γ J rc → Law.Calls o F.keygen 0 → (∀ pk, Law.Calls o (F.read pk) 0) →
  F.Honest Γ good → F.Quiet Γ T → (∀ z, Γ.set Γ.start z = none) → (∀ s s', Γ.same s s' → s.pk = s'.pk ∧ s.x = s'.x) →
  (once → ∀ g s w, ∃ π, fixed g (Γ.prove s w) = .pure π) → (¬ once → ∀ z, T.salted z = []) →
  (∀ (B : Nizk.Asker RG V F.St W P Prop) q n, B.Fits q n → Γ.slack E (T.run B) ≤ ε q n) →
  ∀ (Y : Type) (μ : PMF Y) ω η (A : (users F m Γ' Y).Player Prop) u n a b, Law.Calls Sum.isRight F.keygen a →
  (∀ pk, Law.Calls Sum.isRight (F.read pk) b) → (∀ k, Law.Calls (below Sum.isRight) (A k) u) → (∀ k, Law.Calls Sum.isRight (A k) n) →
  (simulator F m Γ' Γ J rc once Y ω η).delta (beside E (.random fun _ => μ)) (fun _ => μ) A ≤
    ε (u + m * (a + 2 * b)) n + F.keyed.listingAny m E (listed F m Γ' Γ J rc once T y₀ μ A) +
      F.keyed.tellingAny m E ω η (told F m Γ' Γ J rc once y₀ μ A) + F.keyed.flawed m good E
/-- The calls of the two players, for u calls of the proof's oracles, n requests and h calls of H′. -/
def DeltaCounts : Prop := EachNamed fun F _ _ _ _ _ Γ' Γ J rc => ∀ m T once y₀ (Y : Type) (μ : PMF Y) (A : (users F m Γ' Y).Player Prop) u n h b pk,
  (∀ pk, Law.Calls Sum.isRight (F.read pk) b) → (∀ k, Law.Calls (below Sum.isRight) (A k) u) → (∀ k, Law.Calls Sum.isRight (A k) n) →
  (∀ k, Law.Calls onOuter (A k) h) → let B := listed F m Γ' Γ J rc once T y₀ μ A pk; let C := told F m Γ' Γ J rc once y₀ μ A pk
  Law.Calls onValue B (2 * n) ∧ (∀ j, (∀ z, (T.salted z).length ≤ j) → Law.Calls onGuess B (h + j * (u + m * b))) ∧
  (∀ t na, (∀ v z, (Γ.guess v z).length ≤ t) → (∀ s π, Law.Calls (fun _ => true) (T.audit s π) na) → Ends (·.length ≤ t * (u + m * b + n * na)) B) ∧
  Law.Calls onValue C n ∧ Law.Calls (· matches .inr (.peek _)) C 0 ∧
  ∀ o v a b c d e, F.Costs (Sum.elim o fun _ => false) a b c d e → (∀ k, Law.Calls (below (Sum.elim o fun _ => false)) (A k) v) →
    Law.Calls (onOracle (Sum.elim o fun _ => false)) B (v + 2 * m * b + (u + n) * (c + d)) ∧
    Law.Calls (onOracle (Sum.elim o fun _ => false)) C (v + m * b + (u + n) * (c + d))
/-- Their calls of the proof's oracles, where a simulation makes ns and a check na. -/
def DeltaHashes : Prop := EachNamed fun F _ _ _ _ _ Γ' Γ J rc => ∀ m T once y₀ (Y : Type) (μ : PMF Y) (A : (users F m Γ' Y).Player Prop) u n a b ns na pk,
  Law.Calls Sum.isRight F.keygen a → (∀ pk, Law.Calls Sum.isRight (F.read pk) b) → (∀ s v, Law.Calls (fun _ => true) (Γ.simulate s v) ns) →
  (∀ s π, Law.Calls (fun _ => true) (T.audit s π) na) → (∀ k, Law.Calls (below Sum.isRight) (A k) u) → (∀ k, Law.Calls Sum.isRight (A k) n) →
  Law.Calls (onOracle Sum.isRight) (listed F m Γ' Γ J rc once T y₀ μ A pk) (u + 2 * m * b + n * (ns + na)) ∧
  Law.Calls (onOracle Sum.isRight) (told F m Γ' Γ J rc once y₀ μ A pk) (u + m * b + n * ns)

variable {In Z Z' P P' : Type} {V : Z → Type} {V' : Z' → Type} {X : Keys.Expand T V'} {e : (z : Z') → Prog Z V (V' z)} {he h₁ h₂} {m : ℕ}
  {rel rel' : St In → Bits Wit → Prop} (Γ' : Nizk.System rel' V P' (Bits (Fin 128))) (Γ : Nizk.System rel V P (Bits (Fin 128)))
  (J : Subjects V (St In)) (rc : P → P') (W : Watch V (St In) P) (once : Prop)
variable (X e he h₁ h₂ m) in
/-- A player that also calls a permutation. -/
abbrev Judge := (Fin m → AsconVrf.PK) → Prog _ (Two (Plays (frame X In e he h₁ h₂) m Γ' Cipher.Dg) fun _ : Bool × Block => Block) Prop
variable {Γ'} (A : Judge X e he h₁ h₂ m Γ')
def Judge.real : (users (frame X In e he h₁ h₂) m Γ' Cipher.Dg).Player Prop := fun k => drawn (fun a => .pure (both Ascon.P a)) (A k)
def Judge.held := (passingLayer _ (keeper (frame X In e he h₁ h₂) m Γ' (unif Cipher.Dg))).run A
def Judge.listed : ((keyedOn X In e).crowd m).values.guessing.Player (List (Fin m × Bits (Fin 128))) := let F := frame X In e he h₁ h₂
  fun pk => arranged ((passing _ (Many.lister F m Γ W once (0 : Block))).run ((passing _ (renamer F m Γ Γ' J rc)).run fun k => Prod.snd <$> A.held k) pk)
def Judge.told : ((keyedOn X In e).testedAny m).Player Prop :=
  fun pk => arranged ((passing _ (teller (frame X In e he h₁ h₂) m Γ' Γ J rc once (0 : Block))).run A.held pk)
/-- h calls of P, v hashes to points, q calls of the proof's oracles, n requests and g calls of H′. -/
structure Judge.Spends (h v q n g : ℕ) : Prop where
  (perm : ∀ k, Law.Calls Sum.isRight (A k) h) (points : ∀ k, Law.Calls (onOracle (below (Sum.elim points fun _ => false))) (A k) v)
  (proof : ∀ k, Law.Calls (onOracle (below Sum.isRight)) (A k) q) (request : ∀ k, Law.Calls (onOracle Sum.isRight) (A k) n)
  (outer : ∀ k, Law.Calls (onOracle onOuter) (A k) g)
/-- **The crate.** δ at Ascon's permutation, and the two players at an ideal one. -/
def CrateDelta : Prop := ∀ (In : Type) [Finite In] (m : ℕ) (u : Setting) [Finite u.Lane] (ν : ℕ), u.Crate → u.Wired → 0 < ν →
  let Γ' := aesSystem (params In u) Stmt.name 0; let Γ := Cipher.system₂ (params In u) (2 * ν); let μ := unif Cipher.Dg
  ∀ (A : Judge expand _ _ _ _ m Γ') h v q n g, A.Spends h v q n g →
    let B := A.listed Γ saltSubjects dress (wary _) True; let D := A.told Γ saltSubjects dress True
    let C := keyedOn expand In (shared (params In u)); let E := beside (aesWorld In u) (.fixed (both Ascon.P))
    let I := idealWorld expand In (Cipher.ideal (params In u))
    (simulator (aesFrame In _) m Γ' Γ saltSubjects dress True _ (unif AsconVrf.PK) (unif Block)).delta
      (beside (aesWorld In u) (.random fun _ => μ)) (fun _ => μ) A.real ≤
      Cipher.hideErr₂ (params In u) ν (q + m * 1920) n + C.listingAny m E B + C.tellingAny m E (unif _) (unif _) D + twinErr m ∧
    C.listingAny m I B ≤ idealErrAny h (v + q + 3 * n + 3 * m + 1) (2 * n) m (g + q + m * 640)
      (2 * ν * (q + m * 640 + n * Cipher.nvHide (params In u))) ∧
    C.tellingAny m I (unif _) (unif _) D ≤ idealErrAny h (v + q + 2 * n + 2 * m + 1) n m 0 0
/-- **Hashed trees,** for each bound ε on hiding, with t guesses for a query. -/
def HashedDelta : Prop := ∀ (In : Type) (m : ℕ) (G : Gadget) (c : ℕ) (s : Sizes) co t ε, let a := ((), fun _ _ => ())
  let Γ' := hashSystem (lean In G c s co 0) a Stmt.name; let Γ := leanHiding (lean In G c s co t) a; let μ := unif Cipher.Dg
  Γ.Hides Pt.law ε → ∀ (A : Judge direct _ _ _ _ m Γ') h v q n g, A.Spends h v q n g →
    let B := A.listed Γ hashedSubjects dress .none False; let D := A.told Γ hashedSubjects dress False
    let C := keyedOn direct In (·.elim); let E := beside (hashWorld In G c s) (.fixed (both Ascon.P)); let I := idealWorld direct In (.random Pt.law)
    (simulator (hashFrame In _) m Γ' Γ hashedSubjects dress False _ (unif AsconVrf.PK) (unif Block)).delta
      (beside (hashWorld In G c s) (.random fun _ => μ)) (fun _ => μ) A.real ≤
      ε q n + m / 2 ^ 128 + C.listingAny m E B + C.tellingAny m E (unif _) (unif _) D + twinErr m ∧
    C.listingAny m I B ≤ idealErrAny h (v + q + 3 * n + 3 * m + 1) (2 * n) m g (t * q) ∧
    C.tellingAny m I (unif _) (unif _) D ≤ idealErrAny h (v + q + 2 * n + 2 * m + 1) n m 0 0
end Vrf.Symmetric.Many
