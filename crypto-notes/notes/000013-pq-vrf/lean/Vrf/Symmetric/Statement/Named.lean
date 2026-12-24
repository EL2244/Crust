import Vrf.Symmetric.Statement.SecrecyCounts
import Vrf.Core.Statement.Reductions
/-! # Hashes that see the name (pk, x, y) of a statement, and pseudorandomness from hiding

The theorems on proofs hash whole statements. A reduction reads the hashes of a named proof at whole statements. -/
noncomputable section
namespace Vrf.Symmetric
open Classical Common Vrf.Core Function Vole
open Quantum (Code Tabled)
open Nizk (World own)
variable {Q G Z St W P P' K : Type} {RQ : Q → Type} {RG : G → Type} {V : Z → Type}

/-- The points that hold a statement, which put replaces. -/
structure Subjects (V : Z → Type) (St : Type) where
  (get : Z → Option St) (put : Z → St → Z) (back : (z : Z) → (s : St) → V (put z s) → V z)
  (get_put : ∀ z s s', get z = some s → get (put z s') = some s') (put_put : ∀ z s s', get z = some s → put (put z s') s = z)
/-- A point with the statement s is read at the statement that σ gives for s. -/
def Subjects.relay (J : Subjects V St) (σ : St → Prog Q RQ St) (u : (z : Z) → Prog Q RQ (V z)) (z : Z) : Prog Q RQ (V z) :=
  (J.get z).elim (u z) fun s => do let s' ← σ s; J.back z s' <$> u (J.put z s')
def Subjects.holds (J : Subjects V St) : G ⊕ Z → Bool := Sum.elim (fun _ => false) fun z => (J.get z).isSome
/-- All oracles, with the statements read through σ. -/
def Subjects.world (J : Subjects V St) (σ : St → Prog G RG St) : (c : G ⊕ Z) → World RG V (Two RG V c)
  | .inl x => call (R := Two RG V) (.inl x)
  | .inr z => J.relay (fun s => left (σ s)) (fun z => call (R := Two RG V) (.inr z)) z
/-- The mark m covers these points. After code that makes no marked call, the statements may be swapped. -/
def Subjects.Loose (J : Subjects V St) (m : G ⊕ Z → Bool) (E : Env (G ⊕ Z) (Two RG V)) : Prop := (∀ c, J.holds c → m c) ∧
  ∀ (α β : Type) (p : World RG V α) (σ : α → St → Prog G RG St) (k : α → World RG V β), Law.Calls m p 0 →
    (∀ a s, NoDraw (σ a s)) → (∀ a g, Involutive fun s => val g (σ a s)) → E.law (p >>= k) = E.law (p >>= fun a => (k a).via (J.world (σ a)))
section
variable {S : Shape} {R : Rel S.K S.Wit S.Pad}
def recast {O : Ops R Z V} {n n' : R.St → R.St} (π : Proof (naming O n)) : Proof (naming O n') :=
  ⟨π.1, π.2, π.3, π.4, π.5, π.6.1, π.6.2, π.6.3, π.6.4, π.6.5, π.6.6, π.6.7⟩
def dress {O : Ops R Z V} {n : R.St → R.St} (π : Proof O) : Proof (naming O n) := recast (n := id) π
def hashedSubjects {X : Space (S := S)} : Subjects (Pt.Ans (R := R) (X := X)) R.St where
  get | .salt s _ | .keyed _ s | .coins (some s) .. | .first (some s) .. => some s | _ => none
  put | .salt _ r, s => .salt s r | .keyed κ _, s => .keyed κ s | .coins (some _) σ δ, s => .coins (some s) σ δ
      | .first (some _) σ f m, s => .first (some s) σ f m | z, _ => z
  back | .salt .., _ | .keyed .., _ | .coins (some _) .., _ | .first (some _) .., _ | .coins none .., _ | .first none .., _
       | .node .., _ | .leaf .., _ | .label .., _ | .second .., _ | .next .., _ | .third .., _ | .one _, _ | .ask .., _ | .chi _, _
       | .grind .., _ | .delta .., _ => id
  get_put z s s' h := by rcases z with _ | ⟨_ | _⟩ | _ | _ | _ | _ | ⟨_ | _⟩ | _ | _ | _ | _ | _ | _ | _ | _ <;> simp_all
  put_put z s s' h := by rcases z with _ | ⟨_ | _⟩ | _ | _ | _ | _ | ⟨_ | _⟩ | _ | _ | _ | _ | _ | _ | _ | _ <;> simp_all
def saltSubjects {P : Cipher.Params} : Subjects (Cipher.V P) P.St where
  get | .inl (.salt s) => some s | _ => none
  put | .inl (.salt _), s => .inl (.salt s) | z, _ => z
  back | .inl (.salt _), _ | .inl (.coins ..), _ | .inl (.lane _), _ | .inl (.first ..), _ | .inl (.second ..), _ | .inl (.third ..), _
       | .inl (.delta ..), _ | .inr _, _ => id
  get_put z s s' h := by rcases z with z | z; (cases z <;> simp_all); simp_all
  put_put z s s' h := by rcases z with z | z; (cases z <;> simp_all); simp_all
end
/-- Random oracles beside tables, and the hashes beside ideal ciphers. -/
def LooseWorlds : Prop := ∀ (G : Type) (RG : G → Type) (E : Env G RG), Tabled E (fun _ => true) →
  (∀ (Z St : Type) (V : Z → Type) (J : Subjects V St) ν, (∀ z s, (ν (J.put z s)).map (J.back z s) = ν z) → J.Loose Sum.isRight (Nizk.rom E ν)) ∧
  (∀ (S : Shape) (R : Rel S.K S.Wit S.Pad) (X : Space) z s, (Pt.law ((hashedSubjects (R := R) (X := X)).put z s)).map (hashedSubjects.back z s) = Pt.law z) ∧
  ∀ P : Cipher.Params, Core.Whole E → saltSubjects.Loose (Sum.elim (fun _ => false) Sum.isLeft) (beside E (Cipher.ideal P))

namespace Frame
variable (F : Frame RG V W K) [Nonempty F.D] [Nonempty F.H] [Nonempty F.X]
/-- The statement of a claim, where all that is read comes from G. -/
def whole (read : F.PK → Prog G RG F.D) (s : F.St) : Prog G RG F.St := do
  pure ⟨s.pk, s.x, s.y, ← read s.pk, ← F.point s.pk s.x, ← F.extra s.pk s.x s.y⟩
/-- The swap of a name with its statement. -/
def flips (read : F.PK → Prog G RG F.D) (s : F.St) : Prog G RG F.St :=
  (fun t => if s.name = s then t else if t = s then s.name else s) <$> F.whole read s
variable {rel rel' : F.St → W → Prop} (Γ' : Nizk.System rel' V P' K) (Γ : Nizk.System rel V P K) (J : Subjects V F.St) (rc : P → P')
/-- The prover of Γ' hashes names where that of Γ hashes statements. -/
def Renames : Prop := ∀ (σ : F.St → F.St) s w, σ s.name = s →
  (Γ'.prove s w).via (J.relay (fun s => pure (σ s)) call) = Option.map rc <$> Γ.prove s w
/-- **The renamer** reads the data of pk once, and swaps names with the statements that have these data. -/
def renamer : Code F.PK (Two (Two RG V) (F.proving Γ').guessing.Reply) (List F.In) F.PK (Two (Two RG V) (F.proving Γ).guessing.Reply) (List F.In) :=
  let ask (c : (F.proving Γ).guessing.Ask) := right (R := Two RG V) (call c)
  { σ := F.D
    first pk := (pk, ·) <$> left (F.read pk)
    host
      | .inl c, d => (·, d) <$> left (J.world (F.flips fun _ => pure d) c)
      | .inr (.output _), d => pure (none, d)
      | .inr (.act (.inl x)), d => (fun r => ((r.1, r.2.map rc), d)) <$> ask (.act (.inl x))
      | .inr (.act (.inr g)), d => (·, d) <$> ask (.act (.inr g))
      | .inr (.peek p), _ => p.elim
    last w _ := pure w }
/-- The whole reduction, from a tester of the VRF with named hashes to the listing game. -/
def reduction (T : Watch V F.St P) (once : Prop) (y₀ : F.Val) {Y : Type} (μ : PMF Y) (A : (F.user Γ' Y).Tester) :
    F.keyed.values.guessing.Player (List K) := (F.lister Γ T once y₀).run ((F.renamer Γ' Γ J rc).run ((F.spy Γ' μ).run A))
end Frame

/-- A claim on each frame with a proof Γ' that hashes names and a proof Γ that hashes statements. -/
def EachNamed (C : ∀ {G Z W P P' K : Type} {RG : G → Type} {V : Z → Type} (F : Frame RG V W K) [Nonempty F.D] [Nonempty F.H] [Nonempty F.X]
    {rel rel' : F.St → W → Prop}, Nizk.System rel' V P' K → Nizk.System rel V P K → Subjects V F.St → (P → P') → Prop) : Prop :=
  ∀ (G Z W P P' K : Type) (RG : G → Type) (V : Z → Type) (F : Frame RG V W K) [Nonempty F.D] [Nonempty F.H] [Nonempty F.X] rel rel'
    (Γ' : Nizk.System rel' V P' K) (Γ : Nizk.System rel V P K) J rc, C F Γ' Γ J rc
/-- **Names cost nothing.** The renamer adds one reading of the key, and c + d calls of G for a call at a statement. -/
def Renamed : Prop := EachNamed fun F _ _ _ _ _ Γ' Γ J rc => ∀ B : (F.proving Γ').guessing.Player (List F.In), let B' := (F.renamer Γ' Γ J rc).run B
  (∀ E m, Math.Steady E → J.Loose m E → F.Renames Γ' Γ J rc → Law.Calls m F.keygen 0 → (∀ pk, Law.Calls m (F.read pk) 0) →
    F.early Γ' E B ≤ F.early Γ E B') ∧
  (∀ n, (∀ k, Law.Calls onAct (B k) n) → ∀ k, Law.Calls onAct (B' k) n) ∧ (∀ n, (∀ k, Law.Calls onGuess (B k) n) → ∀ k, Law.Calls onGuess (B' k) n) ∧
  (∀ l, (∀ k, Ends (·.length ≤ l) (B k)) → ∀ k, Ends (·.length ≤ l) (B' k)) ∧
  (∀ u b, (∀ pk, Law.Calls Sum.isRight (F.read pk) b) → (∀ k, Law.Calls (onOracle Sum.isRight) (B k) u) →
    ∀ k, Law.Calls (onOracle Sum.isRight) (B' k) (u + b)) ∧
  ∀ o r u a b c d e, F.Costs (Sum.elim o fun _ => false) a b c d e → (∀ k, Law.Calls (onOracle (Sum.elim o fun _ => false)) (B k) r) →
    (∀ k, Law.Calls (onOracle J.holds) (B k) u) → ∀ k, Law.Calls (onOracle (Sum.elim o fun _ => false)) (B' k) (r + b + u * (c + d))
/-- **Pseudorandomness from hiding,** where ε q n bounds the slack of Γ with the watch T, for q queries and n proofs. The tester makes
u calls of the proof's oracles and n requests, and the code of the key makes a and b such calls. -/
def Hidden : Prop := EachNamed fun {_ _ W P _ _ RG V} F _ _ _ _ _ Γ' Γ J rc => ∀ E m T good (once : Prop) y₀ (ε : ℕ → ℕ → ℝ),
  Math.Steady E → J.Loose m E → F.Renames Γ' Γ J rc → Law.Calls m F.keygen 0 → (∀ pk, Law.Calls m (F.read pk) 0) →
  F.Honest Γ good → F.Quiet Γ T → (∀ z, Γ.set Γ.start z = none) → (∀ s s', Γ.same s s' → s.x = s'.x) →
  (once → ∀ g s w, ∃ π, fixed g (Γ.prove s w) = .pure π) → (¬ once → ∀ z, T.salted z = []) →
  (∀ (B : Nizk.Asker RG V F.St W P Prop) q n, B.Fits q n → Γ.slack E (T.run B) ≤ ε q n) →
  ∀ (Y : Type) (μ : PMF Y) (A : (F.user Γ' Y).Tester) u n a b, Law.Calls Sum.isRight F.keygen a → (∀ pk, Law.Calls Sum.isRight (F.read pk) b) →
  (∀ k, Law.Calls (below Sum.isRight) (A k) u) → (∀ k, Law.Calls onRequest (A k) n) →
  (F.user Γ' Y).pseudorandom (beside E (.random fun _ => μ)) (fun _ => μ) A ≤
    ε (u + a + 2 * b) n + F.keyed.listing E (F.reduction Γ' Γ J rc T once y₀ μ A) + E.Pr ((¬ good ·.2) <$> F.keygen)
/-- The reduction's calls, for a tester with u calls of the proof's oracles, n requests, l challenges and h calls of H′: requests for
values, early guesses, listed offsets, calls of the proof's oracles, and calls of G that o marks. -/
def ReductionCounts : Prop := EachNamed fun F _ _ _ _ _ Γ' Γ J rc => ∀ T once y₀ (Y : Type) (μ : PMF Y) (A : (F.user Γ' Y).Tester) u n l h b pk,
  (∀ pk, Law.Calls Sum.isRight (F.read pk) b) → (∀ k, Law.Calls (below Sum.isRight) (A k) u) → (∀ k, Law.Calls onRequest (A k) n) →
  (∀ k, Law.Calls onChallenge (A k) l) → (∀ k, Law.Calls onOuter (A k) h) → let B := F.reduction Γ' Γ J rc T once y₀ μ A pk
  Law.Calls onValue B (n + l) ∧ (∀ j, (∀ z, (T.salted z).length ≤ j) → Law.Calls onGuess B (h + j * (u + b))) ∧
  (∀ t na, (∀ v z, (Γ.guess v z).length ≤ t) → (∀ s π, Law.Calls (fun _ => true) (T.audit s π) na) → Ends (·.length ≤ t * (u + b + n * na)) B) ∧
  (∀ a ns na, Law.Calls Sum.isRight F.keygen a → (∀ s v, Law.Calls (fun _ => true) (Γ.simulate s v) ns) →
    (∀ s π, Law.Calls (fun _ => true) (T.audit s π) na) → Law.Calls (onOracle Sum.isRight) B (u + 2 * b + n * (ns + na))) ∧
  ∀ o v a b c d e, F.Costs (Sum.elim o fun _ => false) a b c d e → (∀ k, Law.Calls (below (Sum.elim o fun _ => false)) (A k) v) →
    Law.Calls (onOracle (Sum.elim o fun _ => false)) B (v + 2 * b + (u + n) * (c + d))
end Vrf.Symmetric
