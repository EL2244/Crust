import Vrf.Vole.Statement.EndingsQuantumHide
/-! # Pins for zero knowledge against quantum queries: the worlds, the gap, the finder and the simulator's calls -/
noncomputable section
namespace Vrf.Vole
open Classical Common Gadget Shape Fintype Nizk Qrom Quantum

/-- Both worlds pass side calls and hash calls on. A request runs the prover on the witness, or the simulator on the messages. -/
def WorldPins : Prop := ∀ (S : Shape) (R : Rel S.K S.Wit S.Pad) (Z G : Type) (V : Z → Type) (RG : G → Type) (O : Ops R Z V) (F : Faker O)
  (T : O.Tells F) (once : Prop) (wit : Wits R RG) prove (g : G) (z : Z) (s : R.St) y,
  proving (P := Proof O) wit prove (.other g) = call (R := Two RG V) (.inl g) ∧ proving wit prove (.hash z) = call (R := Two RG V) (.inr z) ∧
  proving (RG := RG) (fun _ => pure (some y)) prove (.prove s ()) = own (prove (s, y.2) y.1) ∧
  proving (RG := RG) (fun _ => pure none) prove (.prove s ()) = pure none ∧
  (T.simulate once (call (.other g))).via wit.answer = call (R := Two RG V) (.inl g) ∧
  (T.simulate once (call (.hash z))).via wit.answer = call (R := Two RG V) (.inr z) ∧
  (T.simulate (RG := RG) once (call (.prove s ()))).via (Wits.answer fun _ => pure (some y)) = own (Option.map (·.proof) <$> O.keep F (s, y.2)) ∧
  (T.simulate (RG := RG) once (call (.prove s ()))).via (Wits.answer fun _ => pure none) = pure none
section Gap
variable {S : Shape} {R : Rel S.K S.Wit S.Pad} {X : Space (S := S)} {T : Trees S (Pt.Ans (R := R) (X := X)) X.Salt} {e C sa co}
  (F : Faker (hashed T e C sa co)) (more : (hashed T e C sa co).Tells F) {G : Type} {RG : G → Type}
/-- The chance that p accepts beside one user's prover, less the chance beside the simulator. -/
def gap (E : Env G RG) (wit : Wits R RG) (p : Asker RG (Pt.Ans (R := R) (X := X)) R.St Unit (Proof (hashed T e C sa co)) Prop) : ℝ :=
  (rom E Pt.law).Pr (do let κ ← sample (unif X.Key); p.via (proving wit (rekeyed κ))) -
    (rom E Pt.law).Pr (((hashedTells F more).simulate co.once p).via wit.answer)
end Gap
/-- QHides bounds that gap for each player with one hash call a slot, and for any number of calls if `one` is not set. -/
def GapPin : Prop := ∀ (S : Shape) (R : Rel S.K S.Wit S.Pad) (X : Space (S := S)) (T : Trees S (Pt.Ans (R := R) (X := X)) X.Salt) e C sa co
  (F : Faker (hashed T e C sa co)) more one ε (G : Type) (RG : G → Type) (E : Env G RG) wit p (j q d h n : ℕ),
  QHides F more one ε → Math.Steady E → wit.Valid → Plays j q d h n p → j ≤ 1 ∨ one = false →
  |gap F more E wit p| ≤ ε (Core.work (j * q) d h) n (Core.work q d (h + n + 1))
/-- The same for the prover of each ending. -/
def EndGapPin : Prop := ∀ (S : Shape) (R : Rel S.K S.Wit S.Pad) (X : Space (S := S)) (T : Trees S (Pt.Ans (R := R) (X := X)) X.Salt) e C sa co
  (μ : Ending X) (F : Faker (hashed T e C sa co)) more one ε (G : Type) (RG : G → Type) (E : Env G RG) (wit : Wits R RG) p (j q d h n : ℕ),
  μ.QHides F more one ε → Math.Steady E → wit.Valid → Plays j q d h n p → j ≤ 1 ∨ one = false →
  |(rom E Pt.law).Pr (do let κ ← sample (unif X.Key); p.via (proving wit (μ.rekeyed κ))) -
    (rom E Pt.law).Pr (((hashedTells F more).simulate co.once p).via wit.answer)| ≤ ε F.stuck (Core.work (j * q) d h) n (Core.work q d (h + n + 1))

/-- The attacker that makes the calls of a list classically, and goes on as t. -/
def script {S : Regs} {Q : Type} {A : Q → Type} (t : Quantum.Tree S Q A Prop) : List Q → Quantum.Tree S Q A Prop
  | [] => t | c :: l => .ask c fun _ => script t l
/-- Some call of the list hashes a true statement with no request for it before. -/
def Early {G Z St : Type} (point : St → Z) (valid : St → Prop) (l : List (Ask G Z St Unit)) : Prop :=
  ∃ a s b, l = a ++ .hash (point s) :: b ∧ valid s ∧ .prove s () ∉ a
/-- The finder wins on such a list and on no other. It reads which statements are true from the side world. A layer whose queries
are all at one point is judged as one call. -/
def FinderPins : Prop := ∀ (S : Shape) (R : Rel S.K S.Wit S.Pad) [Fintype R.St] (G Z P : Type) (RG : G → Type) (V : Z → Type)
  (wit : Wits R RG) (point : R.St → Z) (A : Attacker Unit (Ask G Z R.St Unit) (Ask.Reply RG V P) Prop) l,
  (A.tree () = script (.ret True) l →
    (∀ valid : R.St → Prop, (∀ s, Leaves (·.isSome ↔ valid s) (wit s)) → Leaves (· ↔ Early point valid l) (finder wit point A)) ∧
    ∀ g, (∀ s, NoDraw (wit s)) → fixed g (finder wit point A) = .pure (Early point (fun s => (val (fun x => g (.other x)) (wit s)).isSome) l)) ∧
  ∀ slots c k g, mass A.start = 1 → slots.Nonempty → A.tree () = script (.layer slots (fun _ => .ask c k) (.ret True)) l →
    (∀ s, NoDraw (wit s)) →
    fixed g (finder wit point A) = .pure (Early point (fun s => (val (fun x => g (.other x)) (wit s)).isSome) (l ++ [c]))
/-- The simulator that draws salts answers the salt of a requested statement by its draw, and passes other salts on. -/
def AnewPins : Prop := ∀ (S : Shape) (R : Rel S.K S.Wit S.Pad) (X : Space (S := S)) (G : Type) (RG : G → Type)
  (T : Trees S (Pt.Ans (R := R) (X := X)) X.Salt) e C sa co (F : Faker (hashed T e C sa co)) (A : (hashed T e C sa co).Tells F) r s σ m s' r',
  let l := [(s, σ, m)]
  anewHost (RG := RG) A r (.hash (.salt s r)) l = pure (σ, l) ∧ anewHost (RG := RG) A r (.prove s ()) l = pure (m.map (·.proof), l) ∧
  (s ≠ s' ∨ r' ≠ r → anewHost (RG := RG) A r (.hash (.salt s' r')) l = (·, l) <$> call (R := Probe.Reply R RG Pt.Ans) (.hash (.salt s' r'))) ∧
  ∀ x, (hashed T e C sa co).keep F x =
    (hashed T e C sa co).nonce >>= fun r => (hashed T e C sa co).salt x.1 r >>= (hashed T e C sa co).keepAt F x r
/-- It makes at most nv hash calls for a request, with each ending. -/
def AnewCalls : Prop := ∀ (F : LeanForm) x r σ, Law.Calls Qrom.all (F.ops.keepAt F.faker x r σ) (nv F.S F.R) ∧
  ∀ μ, Law.Calls Qrom.all ((F.opsAt μ).keepAt (F.fakerAt μ) x r σ) (nv F.S F.R)
end Vrf.Vole
