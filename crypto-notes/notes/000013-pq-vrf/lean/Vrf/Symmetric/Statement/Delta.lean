import Vrf.Symmetric.Statement.AsconSecret
/-! # Simulation of the whole VRF against classical queries

A simulator with no key shows a uniform public key and proves outputs that it is given. The advantage δ in telling it from the
owner is bounded by hiding, the listing game and the telling game with no test. There is one user. -/
noncomputable section
namespace Vrf.Symmetric
open Classical Common Vrf.Core Function Vole Fintype
open Quantum (Code Tabled)
open Nizk (World own)
variable {G Z W P P' K Y : Type} {RG : G → Type} {V : Z → Type}
namespace Frame
variable (F : Frame RG V W K) {rel rel' : F.St → W → Prop} (Γ' : Nizk.System rel' V P' K)
/-- **The holder** holds H′ and a table of outputs, and reads the table where H′ is asked at a proved value. It hands in the other
calls of H′ at pk as guesses, and at the end it names the inputs whose outputs were asked for. -/
def holder (μ : PMF Y) : Layer (F.user Γ' Y).Pub (Two (Two (Two RG V) fun _ : (F.PK × F.In) × F.Val => Y) (F.user Γ' Y).Reply) Prop F.PK
    (Two (Two RG V) (F.proving Γ').guessing.Reply) (Prop × List F.In) :=
  let ask (c : (F.proving Γ').guessing.Ask) := left (R' := fun _ : (F.PK × F.In) × F.Val ⊕ F.In => Y) (right (R := Two RG V) (call c))
  { σ := F.PK × List F.In × (F.In → Option F.Val), Z := (F.PK × F.In) × F.Val ⊕ F.In, V := fun _ => Y, ν := fun _ => μ
    first pk := pure (fun _ => pk, pk, [], fun _ => none)
    host
      | .inl (.inl c), s => (·, s) <$> left (left (call c))
      | .inl (.inr z), s => if z.1.1 = s.1 ∧ s.2.2 z.1.2 = some z.2 then (·, s) <$> right (call (R := fun _ => Y) (.inr z.1.2)) else do
        if z.1.1 = s.1 then ask (.act (.inr (z.1.2, z.2)))
        (·, s) <$> right (call (R := fun _ => Y) (.inl z))
      | .inr (.output e), s => (some ·, s.1, e.2 :: s.2.1, s.2.2) <$> right (call (R := fun _ => Y) (.inr e.2))
      | .inr (.act (.prove _ x _)), s =>
        (fun r => ((r.2.map (r.1, ·), ()), s.1, s.2.1, update s.2.2 x (some r.1))) <$> ask (.act (.inl x))
      | .inr (.act (.corrupt _)), s => pure (none, s)
      | .inr (.peek p), _ => p.elim
    last a s := pure (a, s.2.1) }
variable [Nonempty F.D] [Nonempty F.H] [Nonempty F.X] (Γ : Nizk.System rel V P K) (J : Subjects V F.St) (rc : P → P') (once : Prop)
/-- The key, its data, the answers so far and the state of the proof's simulator. -/
abbrev Mimic := F.PK × F.D × F.Memo (P := P) × Γ.σ
/-- An oracle call behind the swap of names, answered with the points that are set. -/
def seen (c : G ⊕ Z) (s : F.Mimic Γ) : World RG V (Two RG V c) :=
  (J.world (F.flips fun _ => pure s.2.1) c).via fun | .inl g => left (call g) | .inr z => own (Γ.patched s.2.2.2 z)
/-- A simulated proof for x, with the value that value gives. -/
def faked {Q : Type} {A : Q → Type} (up : (c : G ⊕ Z) → Prog Q A (Two RG V c)) (value : Prog Q A F.Val) (x : F.In) (s : F.Mimic Γ) :
    Prog Q A ((F.Val × Option P') × F.Mimic Γ) :=
  (fun r => ((r.1.1, r.1.2.map rc), r.2)) <$> ((s.2.2.1 x).filter fun _ => once).elim (do
    let y ← value; let t ← (left (F.claim s.1 s.2.1 x y)).via up; let r ← (own (Γ.simulate t s.2.2.2)).via up
    pure ((y, r.1), s.1, s.2.1, update s.2.2.1 x (some (y, r.1)), r.2)) fun r => pure (r, s)
/-- **The teller** asks for values, simulates the proofs and makes no test. -/
def teller (y₀ : F.Val) : Code F.PK (Two (Two RG V) (F.proving Γ').guessing.Reply) (Prop × List F.In) F.PK
    (Two (Two RG V) F.keyed.tested.Reply) Prop where
  σ := F.Mimic Γ
  first pk := do pure (pk, pk, ← left (F.read pk), fun _ => none, Γ.start)
  host
    | .inl c, s => (·, s) <$> left (F.seen Γ J c s)
    | .inr (.output _), s => pure (none, s)
    | .inr (.act (.inl x)), s => F.faked Γ rc once (fun c => left (call c))
      ((·.getD y₀) <$> right (call (R := F.keyed.tested.Reply) (.output x))) x s
    | .inr (.act (.inr _)), s => pure ((), s)
    | .inr (.peek p), _ => p.elim
  last w _ := pure w.1
/-- **The simulator** shows a public key of law ω and draws values of law η. It answers H′ at a proved value by the output. -/
def simulator (Y : Type) (ω : PMF F.PK) (η : PMF F.Val) : (F.user Γ' Y).Sim :=
  let up (c : G ⊕ Z) : (F.user Γ' Y).Reads (fun _ : F.In => F.Val) _ := left (left (left (call c)))
  let outer (z : (F.PK × F.In) × F.Val) : (F.user Γ' Y).Reads (fun _ : F.In => F.Val) Y := left (left (right (call z)))
  { τ := F.Mimic Γ, Z := F.In, V := fun _ => F.Val, ν := fun _ => η
    start := do let pk ← sample ω; pure (fun _ => pk, pk, ← (F.read pk).via up, fun _ => none, Γ.start)
    oracle
      | .inl c, s => (·, s) <$> (F.seen Γ J c s).via up
      | .inr z, s => (·, s) <$> if z.1.1 = s.1 ∧ (s.2.2.1 z.1.2).map Prod.fst = some z.2 then do
          (← right (call (R := fun _ => Option Y) (0, z.1.2))).elim (outer z) pure else outer z
    defined _ _ := pure true
    agrees | .prove .., s => pure (true, s) | .corrupt _, s => pure (false, s)
    act
      | .prove _ x _, _, s => (fun r => ((r.1.2.map (r.1.1, ·), ()), r.2)) <$> F.faked Γ rc once up (left (right (call x))) x s
      | .corrupt _, _, s => pure (none, s)
    keeps | .prove .., _ => Hop.leaves_map _ fun _ => Bool.or_true _ | .corrupt _, _ => rfl }
variable (T : Watch V F.St P) (y₀ : F.Val) (μ : PMF Y) (A : (F.user Γ' Y).Player Prop)
/-- The players of the two games. -/
def listed : F.keyed.values.guessing.Player (List K) :=
  (F.lister Γ T once y₀).run ((F.renamer Γ' Γ J rc).run fun pk => Prod.snd <$> (F.holder Γ' μ).run A pk)
def told' : F.keyed.tested.Player Prop := (F.teller Γ' Γ J rc once y₀).run ((F.holder Γ' μ).run A)
end Frame

/-- **δ from hiding,** under the premises of Hidden. The player makes u calls of the proof's oracles and n requests. -/
def Simulable : Prop := EachNamed fun {_ _ W P _ _ RG V} F _ _ _ _ _ Γ' Γ J rc => ∀ E m T good (once : Prop) y₀ (ε : ℕ → ℕ → ℝ),
  Tabled E (fun _ => true) → J.Loose m E → F.Renames Γ' Γ J rc → Law.Calls m F.keygen 0 → (∀ pk, Law.Calls m (F.read pk) 0) →
  F.Honest Γ good → F.Quiet Γ T → (∀ z, Γ.set Γ.start z = none) → (∀ s s', Γ.same s s' → s.x = s'.x) →
  (once → ∀ g s w, ∃ π, fixed g (Γ.prove s w) = .pure π) → (¬ once → ∀ z, T.salted z = []) →
  (∀ (B : Nizk.Asker RG V F.St W P Prop) q n, B.Fits q n → Γ.slack E (T.run B) ≤ ε q n) →
  ∀ (Y : Type) (μ : PMF Y) ω η (A : (F.user Γ' Y).Player Prop) u n a b, Law.Calls Sum.isRight F.keygen a →
  (∀ pk, Law.Calls Sum.isRight (F.read pk) b) → (∀ k, Law.Calls (below Sum.isRight) (A k) u) → (∀ k, Law.Calls Sum.isRight (A k) n) →
  (F.simulator Γ' Γ J rc once Y ω η).delta (beside E (.random fun _ => μ)) (fun _ => μ) A ≤
    ε (u + a + 2 * b) n + F.keyed.listing E (F.listed Γ' Γ J rc once T y₀ μ A) + F.keyed.telling E ω η (F.told' Γ' Γ J rc once y₀ μ A) +
      E.Pr ((¬ good ·.2) <$> F.keygen)
/-- The calls of the two players, for u calls of the proof's oracles, n requests and h calls of H′. -/
def DeltaCounts : Prop := EachNamed fun F _ _ _ _ _ Γ' Γ J rc => ∀ T once y₀ (Y : Type) (μ : PMF Y) (A : (F.user Γ' Y).Player Prop) u n h b pk,
  (∀ pk, Law.Calls Sum.isRight (F.read pk) b) → (∀ k, Law.Calls (below Sum.isRight) (A k) u) → (∀ k, Law.Calls Sum.isRight (A k) n) →
  (∀ k, Law.Calls onOuter (A k) h) → let B := F.listed Γ' Γ J rc once T y₀ μ A pk; let C := F.told' Γ' Γ J rc once y₀ μ A pk
  Law.Calls onValue B (2 * n) ∧ (∀ j, (∀ z, (T.salted z).length ≤ j) → Law.Calls onGuess B (h + j * (u + b))) ∧
  (∀ t na, (∀ v z, (Γ.guess v z).length ≤ t) → (∀ s π, Law.Calls (fun _ => true) (T.audit s π) na) → Ends (·.length ≤ t * (u + b + n * na)) B) ∧
  Law.Calls onValue C n ∧ Law.Calls (· matches .inr (.peek _)) C 0 ∧
  ∀ o v a b c d e, F.Costs (Sum.elim o fun _ => false) a b c d e → (∀ k, Law.Calls (below (Sum.elim o fun _ => false)) (A k) v) →
    Law.Calls (onOracle (Sum.elim o fun _ => false)) B (v + 2 * b + (u + n) * (c + d)) ∧
    Law.Calls (onOracle (Sum.elim o fun _ => false)) C (v + b + (u + n) * (c + d))
/-- Their calls of the proof's oracles, where a simulation makes ns and a check na. -/
def DeltaHashes : Prop := EachNamed fun F _ _ _ _ _ Γ' Γ J rc => ∀ T once y₀ (Y : Type) (μ : PMF Y) (A : (F.user Γ' Y).Player Prop) u n a b ns na pk,
  Law.Calls Sum.isRight F.keygen a → (∀ pk, Law.Calls Sum.isRight (F.read pk) b) → (∀ s v, Law.Calls (fun _ => true) (Γ.simulate s v) ns) →
  (∀ s π, Law.Calls (fun _ => true) (T.audit s π) na) → (∀ k, Law.Calls (below Sum.isRight) (A k) u) → (∀ k, Law.Calls Sum.isRight (A k) n) →
  Law.Calls (onOracle Sum.isRight) (F.listed Γ' Γ J rc once T y₀ μ A pk) (u + 2 * b + n * (ns + na)) ∧
  Law.Calls (onOracle Sum.isRight) (F.told' Γ' Γ J rc once y₀ μ A pk) (u + b + n * ns)

namespace AsconVrf
/-- **The VRF of the crate,** at one parameter set, on a finite set of inputs. -/
def CrateDelta : Prop := ∀ (In : Type) [Finite In] (u : Setting) [Finite u.Lane] (ν : ℕ), u.Crate → u.Wired → 0 < ν →
  let F := aesFrame In (params In u); let Γ' := aesSystem (params In u) Stmt.name 0; let Γ := Cipher.system₂ (params In u) (2 * ν)
  let μ := unif Cipher.Dg; F.scheme Γ' _ = crate In u ∧
  ∀ (A : (F.user Γ' _).Player Prop) q n, (∀ k, Law.Calls (below Sum.isRight) (A k) q) → (∀ k, Law.Calls Sum.isRight (A k) n) →
    (F.simulator Γ' Γ saltSubjects dress True _ (unif PK) (unif Block)).delta (beside (aesWorld In u) (.random fun _ => μ)) (fun _ => μ) A ≤
      Cipher.hideErr₂ (params In u) ν (q + 1920) n + F.keyed.listing (aesWorld In u) (F.listed Γ' Γ saltSubjects dress True (wary _) (0 : Block) μ A) +
        F.keyed.telling (aesWorld In u) (unif PK) (unif Block) (F.told' Γ' Γ saltSubjects dress True (0 : Block) μ A)
/-- **With hashed trees,** for each bound ε on hiding, such as that of Theorem 3 for coins from the offset. -/
def HashedDelta : Prop := ∀ (In : Type) (G : Gadget) (c : ℕ) (s : Sizes) co t ε, let a := ((), fun _ _ => ())
  let F := hashFrame In _; let Γ' := hashSystem (lean In G c s co 0) a Stmt.name; let Γ := leanHiding (lean In G c s co t) a
  let μ := unif Cipher.Dg; let E := hashWorld In G c s; F.scheme Γ' _ = hashed In G c s co ∧ (Γ.Hides Pt.law ε →
  ∀ (A : (F.user Γ' _).Player Prop) q n, (∀ k, Law.Calls (below Sum.isRight) (A k) q) → (∀ k, Law.Calls Sum.isRight (A k) n) →
    (F.simulator Γ' Γ hashedSubjects dress False _ (unif PK) (unif Block)).delta (beside E (.random fun _ => μ)) (fun _ => μ) A ≤
      ε q n + 1 / 2 ^ 128 + F.keyed.listing E (F.listed Γ' Γ hashedSubjects dress False .none (0 : Block) μ A) +
        F.keyed.telling E (unif PK) (unif Block) (F.told' Γ' Γ hashedSubjects dress False (0 : Block) μ A))
end AsconVrf
end Vrf.Symmetric
