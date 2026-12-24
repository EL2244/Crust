import EarlyWarning.Correctness.Messages
import EarlyWarning.Correctness.ReedSolomon
import Shared.Probability.Part

/-!
# An attempt as a function of its coins

Whether the recipient recovers the secret depends only on the coins of the two parties, and not on the hash functions. In an
*ideal* attempt the recipient accepts exactly in that case. A real attempt differs from the ideal one only if a wrong
polynomial has the right tag.
-/

noncomputable section
namespace EarlyWarning
open Matrix
open scoped Classical

/-- The random choices of both parties in one attempt. -/
structure AttemptCoins where
  seed : Seed
  e : Fin J → ErrorVector
  secret : Secret
  f : Fin J → ErrorVector

/-- Their distribution in `KEM_v`. -/
def attemptCoins (v : ℕ) : Law AttemptCoins :=
  (unif Seed).bind fun seed => ((χ v).iid (Fin J)).bind fun e => (unif Secret).bind fun P =>
    ((χ v).iid (Fin J)).map fun f => ⟨seed, e, P, f⟩

namespace AttemptCoins

variable (c : AttemptCoins) (O : Hashes)

/-- `(pk, ct₀, P)`, when the matrix is `A`. -/
def pointAt (A : Square) : HashInput := ((c.seed, syndromes A c.e), bodyOf A (syndromes A c.e) c.secret c.f, c.secret)

/-- The point `(pk, ct₀, P)` at which the sender evaluates `F`. -/
def point : HashInput := c.pointAt (O.G c.seed)

/-- The attempt with these coins. -/
def real : Attempt :=
  let keys := keyGen O c.seed c.e
  let sent := encapsulate O keys.1 c.secret c.f
  ⟨keys.1, sent.1, c.secret, recover keys.2 sent.1.1, sent.2, decapsulate O keys.1 keys.2 sent.1⟩

/-- The noise is small enough for the recipient to recover the secret. -/
def Decodable : Prop := Fits c.secret (noisyEntries c.e c.secret c.f)

/-- The attempt in which the recipient accepts if and only if it recovers the secret. -/
def ideal : Attempt :=
  let p := c.point O
  ⟨p.1, (p.2.1, (O.F p).1), c.secret, recover (fun i => c.e i ∘ .inl) p.2.1, (O.F p).2,
    if c.Decodable then some (O.F p).2 else none⟩

@[simp] theorem ideal_succeeded : (c.ideal O).succeeded ↔ c.Decodable := by
  show (if c.Decodable then some _ else none).isSome ↔ _
  by_cases h : c.Decodable <;> simp [h]

/-- **Equation (8.1).** The terms `wᵀ A s` cancel, so the recipient sees the secret's values with some noise. -/
theorem recovered_iff : (c.real O).recovered = some c.secret ↔ c.Decodable := by
  refine recover_eq_some_iff.trans (iff_of_eq (congrArg (Fits c.secret) (funext₂ fun i j => ?_)))
  simp only [keyGen, encapsulate, noisyEntries]
  rw [dotProduct_add, dotProduct_add, mulVec_transpose, dotProduct_mulVec, dotProduct_comm (_ ᵥ* _)]
  ring

/-- The recipient accepts a polynomial other than the secret. -/
def Fooled : Prop := (c.real O).succeeded ∧ (c.real O).recovered ≠ some c.secret

theorem recipientKey_real : (c.real O).recipientKey = (c.real O).recovered.bind fun P =>
    if (O.F ((c.point O).1, (c.point O).2.1, P)).1 = (O.F (c.point O)).1 then some (O.F ((c.point O).1, (c.point O).2.1, P)).2
    else none := rfl

theorem real_eq_ideal (h : ¬c.Fooled O) : c.real O = c.ideal O := by
  suffices key : (c.real O).recipientKey = if c.Decodable then some (O.F (c.point O)).2 else none from
    congrArg (fun key => { c.real O with recipientKey := key }) key
  split_ifs with decodable
  · rw [recipientKey_real, (c.recovered_iff O).2 decodable]
    exact ite_eq_left rfl
  · exact Option.not_isSome_iff_eq_none.1 fun accepted => h ⟨accepted, mt (c.recovered_iff O).1 decodable⟩

end AttemptCoins

theorem attempt_eq (O : Hashes) : attempt O = (attemptCoins t).map (·.real O) := rfl

/-! ## A wrong polynomial has an independent tag -/

/-- Change the value of `F` at one point. -/
def Hashes.withHash (O : Hashes) (p : HashInput) (hash : Tag × Key) : Hashes := (O.1, Function.update O.2 p hash)

theorem Hashes.withHash_self (O : Hashes) (p hash) : (O.withHash p hash).F p = hash := by
  simp only [withHash, F, Function.update_self]

theorem Hashes.withHash_of_ne (O : Hashes) {p p'} (ne : p' ≠ p) (hash) : (O.withHash p hash).F p' = O.F p' :=
  Function.update_of_ne ne ..

/-- The value of `F` at a point that depends only on `G` can be drawn last. -/
theorem unif_hashes_eq_withHash (p : Hashes → HashInput) (same : ∀ O p' hash, p (Hashes.withHash O p' hash) = p O) :
    unif Hashes = (unif Hashes).bind fun O => law (O.withHash (p O)) := by
  refine IsPart.law_eq (get := fun O : Hashes => O.F (p O)) (set := fun O => O.withHash (p O))
    ⟨fun O hash => ?_, fun O => ?_, fun O hash hash' => ?_⟩ id
  · rw [same, Hashes.withHash_self]
  · exact congrArg (O.1, ·) (Function.update_eq_self (p O) O.2)
  · rw [same]
    simp only [Hashes.withHash, Function.update_idem]

theorem AttemptCoins.pr_fooled_le (c : AttemptCoins) : (unif Hashes).pr c.Fooled ≤ 1 / Nat.card Tag := by
  let other (O : Hashes) : HashInput := ((c.point O).1, (c.point O).2.1, (c.real O).recovered.getD c.secret)
  rw [unif_hashes_eq_withHash other fun _ _ _ => rfl, Law.pr_bind]
  refine Law.ex_le_const _ fun O => ?_
  rw [← mass_unif' (O.F (c.point O)).1, Law.mass_def, ← pr_unif_fst (Ξ := Key), pr_law]
  refine Law.pr_mono _ fun hash ⟨accepted, wrong⟩ => ?_
  have recovered : (c.real (O.withHash (other O) hash)).recovered = (c.real O).recovered := rfl
  have point : c.point (O.withHash (other O) hash) = c.point O := rfl
  rw [Attempt.succeeded, recipientKey_real, point, recovered] at accepted
  rw [recovered] at wrong
  cases h : (c.real O).recovered with
  | none => simp [h] at accepted
  | some P =>
    have at_other : ((c.point O).1, (c.point O).2.1, P) = other O := by simp only [other, h, Option.getD_some]
    have ne : c.point O ≠ other O := fun e => wrong (h.trans (congrArg (some ·.2.2) (at_other.trans e.symm)))
    rw [h, Option.bind_some, at_other, Hashes.withHash_self, Hashes.withHash_of_ne _ ne] at accepted
    by_contra different
    simp [different] at accepted

end EarlyWarning
