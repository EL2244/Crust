import Games.Dice
import Games.VCVio.Layer
/-! Programs with dice are VCVio's programs over `unifSpec` and an oracle, with the same law and the same query bounds. -/
open OracleComp OracleSpec Sylvanite References.Oracle
namespace Games.VCVio
variable {Q M PK SK S α : Type} {R : Q → Type}

def ofDice : Dice Q R α → OracleComp (unifSpec + hs R) α
  | .pure a => pure a
  | .unif n k => OracleComp.queryBind (spec := unifSpec + hs R) (.inl n) fun i => ofDice (k i)
  | .query q k => OracleComp.queryBind (spec := unifSpec + hs R) (.inr q) fun r => ofDice (k r)

/-- A program of VCVio as a program with dice. -/
noncomputable def toDice (oa : OracleComp (unifSpec + hs R) α) : Dice Q R α :=
  OracleComp.construct (C := fun _ => Dice Q R α) (fun a => .pure a)
    (fun t _ k => match t, k with
      | .inl n, k => .unif n k
      | .inr q, k => .query q k) oa

/-- The same for a program that also asks for signatures. -/
noncomputable def forger (oa : OracleComp (unifSpec + hs R + (M →ₒ S)) α) : Dice (Q ⊕ M) (SumR R fun _ => S) α :=
  OracleComp.construct (C := fun _ => Dice (Q ⊕ M) (SumR R fun _ => S) α) (fun a => .pure a)
    (fun t _ k => match t, k with
      | .inl (.inl n), k => .unif n k
      | .inl (.inr q), k => .query (.inl q) k
      | .inr m, k => .query (.inr m) k) oa

def ofForger : Dice (Q ⊕ M) (SumR R fun _ => S) α → OracleComp (unifSpec + hs R + (M →ₒ S)) α
  | .pure a => pure a
  | .unif n k => OracleComp.queryBind (spec := unifSpec + hs R + (M →ₒ S)) (.inl (.inl n)) fun i => ofForger (k i)
  | .query (.inl q) k => OracleComp.queryBind (spec := unifSpec + hs R + (M →ₒ S)) (.inl (.inr q)) fun r => ofForger (k r)
  | .query (.inr m) k => OracleComp.queryBind (spec := unifSpec + hs R + (M →ₒ S)) (.inr m) fun r => ofForger (k r)

theorem toDice_ofDice (p : Dice Q R α) : toDice (ofDice p) = p := by
  induction p with
  | pure a => rfl
  | unif n k ih => exact congrArg (Faest.Prog.unif n) (funext ih)
  | query q k ih => exact congrArg (Faest.Prog.query q) (funext ih)

theorem forger_ofForger (p : Dice (Q ⊕ M) (SumR R fun _ => S) α) : forger (ofForger p) = p := by
  induction p with
  | pure a => rfl
  | unif n k ih => exact congrArg (Faest.Prog.unif n) (funext ih)
  | query q k ih => rcases q with q | m <;> exact congrArg (Faest.Prog.query _) (funext ih)

/-- The translation is one to one and onto. -/
theorem toDice_bijective : Function.Bijective (toDice : OracleComp (unifSpec + hs R) α → _) :=
  Function.bijective_iff_has_inverse.2 ⟨ofDice, fun oa => by
    induction oa using OracleComp.recOn with
    | pure a => rfl
    | queryBind t k ih => rcases t with n | q <;> exact congrArg (OracleComp.queryBind _) (funext ih), toDice_ofDice⟩

/-- So is the translation of forgers. -/
theorem forger_bijective : Function.Bijective (forger : OracleComp (unifSpec + hs R + (M →ₒ S)) α → _) :=
  Function.bijective_iff_has_inverse.2 ⟨ofForger, fun oa => by
    induction oa using OracleComp.recOn with
    | pure a => rfl
    | queryBind t k ih => rcases t with (n | q) | m <;> exact congrArg (OracleComp.queryBind _) (funext ih), forger_ofForger⟩

/-- It commutes with the translation to the programs of note 000005. -/
theorem dice_toDice (oa : OracleComp (unifSpec + hs R) α) : dice (toDice oa) = comp fair oa := by
  induction oa using OracleComp.recOn with
  | pure a => rfl
  | queryBind t k ih =>
    rcases t with n | q
    · exact congrArg (Comp.sample _) (funext ih)
    · exact congrArg (Comp.query _) (funext ih)

theorem dice_forger (oa : OracleComp (unifSpec + hs R + (M →ₒ S)) α) : dice (forger oa) = caller fair oa := by
  induction oa using OracleComp.recOn with
  | pure a => rfl
  | queryBind t k ih =>
    rcases t with (n | q) | m
    · exact congrArg (Comp.sample _) (funext ih)
    · exact congrArg (Comp.query _) (funext ih)
    · exact congrArg (Comp.query _) (funext ih)

theorem atMost_iff (w : Q ⊕ M → Bool) (p : (ℕ ⊕ Q) ⊕ M → Prop) [DecidablePred p] (h0 : ∀ n, ¬p (.inl (.inl n)))
    (h1 : ∀ q, p (.inl (.inr q)) ↔ w (.inl q)) (h2 : ∀ m, p (.inr m) ↔ w (.inr m))
    (oa : OracleComp (unifSpec + hs R + (M →ₒ S)) α) (n : ℕ) : oa.IsQueryBoundP p n ↔ (forger oa).AtMost w n := by
  induction oa using OracleComp.inductionOn generalizing n with
  | pure a => exact Iff.rfl
  | query_bind t k ih =>
    rw [isQueryBoundP_query_bind_iff]
    rcases t with (i | q) | m
    · simp only [h0, ih]; exact ⟨(·.2), fun h => ⟨by simp, h⟩⟩
    · refine .trans ?_ (Iff.rfl : (if w (.inl q) then 1 ≤ n ∧ ∀ r, (forger (k r)).AtMost w (n - 1) else ∀ r, (forger (k r)).AtMost w n) ↔ _)
      cases h : w (.inl q) <;> simp [h1, h, ih, Nat.succ_le_iff]
    · refine .trans ?_ (Iff.rfl : (if w (.inr m) then 1 ≤ n ∧ ∀ r, (forger (k r)).AtMost w (n - 1) else ∀ r, (forger (k r)).AtMost w n) ↔ _)
      cases h : w (.inr m) <;> simp [h2, h, ih, Nat.succ_le_iff]

/-- The weights `signs` and `hashes` give the two bounds of VCVio's `signHashQueryBound`. -/
theorem budgets_iff (oa : OracleComp (unifSpec + hs R + (M →ₒ S)) α) (qs qh : ℕ) :
    (oa.IsQueryBoundP (· matches .inr _) qs ∧ oa.IsQueryBoundP (· matches .inl (.inr _)) qh) ↔
      (dice (forger oa)).Cost signs qs ∧ (dice (forger oa)).Cost hashes qh := by
  rw [atMost_iff Sum.isRight _ (by simp) (by simp) (by simp), atMost_iff Sum.isLeft _ (by simp) (by simp) (by simp), dice_cost, dice_cost]
  congr! <;> rename_i q <;> cases q <;> rfl

section
variable [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)] [∀ t : (hs R).Domain, SampleableType ((hs R).Range t)]

/-- In the random oracle model, VCVio's advantage against `X` is the chance of `euf` for any scheme that acts as `X` does. -/
theorem euf_rom {X : SignatureAlg (OracleComp (unifSpec + hs R)) M PK SK S} {Y : Scheme Q R M PK SK S} (h : (scheme fair X).Same Y)
    (A : X.unforgeableAdv) :
    A.advantage (stateful (hs R).randomOracle ∅) = rom (unif R) (Y.euf fun pk => dice (forger (A.main pk))) true := by
  simp only [euf_eq fair runs_rom, dice_forger]
  exact congrArg (· true) ((h.forge _ fun _ => .refl _).rom _)

/-- The same for strong forgery. -/
theorem suf_rom {X : SignatureAlg (OracleComp (unifSpec + hs R)) M PK SK S} {Y : Scheme Q R M PK SK S} (h : (scheme fair X).Same Y)
    (A : X.strongUnforgeableAdv) :
    A.advantage (stateful (hs R).randomOracle ∅) = rom (unif R) (Y.suf fun pk => dice (forger (A.main pk))) true := by
  simp only [suf_eq fair runs_rom, dice_forger]
  exact congrArg (· true) ((h.forge _ fun _ => .refl _).rom _)

/-- The same for forgery from the key alone. -/
theorem nma_rom {X : SignatureAlg (OracleComp (unifSpec + hs R)) M PK SK S} {Y : Scheme Q R M PK SK S} (h : (scheme fair X).Same Y)
    (A : X.eufNmaAdv) :
    A.advantage (stateful (hs R).randomOracle ∅) = rom (unif R) (Y.nma fun pk => dice (toDice (A.main pk))) true := by
  simp only [nma_eq fair runs_rom, dice_toDice]
  exact congrArg (· true) ((h.nma fun _ => .refl _).rom _)
end

end Games.VCVio
