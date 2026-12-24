import Vrf.Ring.Statement.Beside
import Vrf.Ring.Statement.Counts
/-! # Theorem 1, parts 3 and 4: the calls of each reduction, and the bounds that follow -/
noncomputable section
namespace Vrf.Ring
open Common Classical Function Vrf.Ideal Vrf.Nizk
namespace Scheme
variable {W : Ideal.World} {K X M V Y α : Type} {S : Scheme W K X M V} {U : ℕ}
/-- Checking a path makes at most `p` marked calls. -/
def PathCost (S : Scheme W K X M V) (o : W.Z → Bool) (p : ℕ) : Prop := ∀ r π v, (S.T.opens r π v).prog.Calls o p
/-- The four kinds of call: marked public oracles, the proof system's hashes, values and proofs. -/
def Ask.onWorld (o : W.Z → Bool) : S.Ask U → Bool | .world z => o z | _ => false
def Ask.onHash : S.Ask U → Bool | .hash _ => true | _ => false
def Ask.onValue : S.Ask U → Bool | .value .. => true | _ => false
def Ask.onProve : S.Ask U → Bool | .prove .. => true | _ => false
/-- At most `a` marked calls to the public oracles, `h` to the proof system's hashes, `v` requests for values and `n` for proofs. -/
structure Attacker.Fits (A : S.Attacker U α) (o : W.Z → Bool) (a h v n : ℕ) : Prop where
  world : ∀ pk, (A pk).Calls (Ask.onWorld o) a
  hash : ∀ pk, (A pk).Calls Ask.onHash h
  value : ∀ pk, (A pk).Calls Ask.onValue v
  prove : ∀ pk, (A pk).Calls Ask.onProve n
/-- The same for a forger, with `q` calls of `H′`. -/
structure Forger.Fits (A : S.Forger U Y) (o : W.Z → Bool) (a h v n q : ℕ) : Prop where
  world : ∀ pk, (A pk).Calls (Sum.elim (Ask.onWorld o) fun _ => false) a
  hash : ∀ pk, (A pk).Calls (Sum.elim Ask.onHash fun _ => false) h
  value : ∀ pk, (A pk).Calls (Sum.elim Ask.onValue fun _ => false) v
  prove : ∀ pk, (A pk).Calls (Sum.elim Ask.onProve fun _ => false) n
  out : ∀ pk, (A pk).Calls second q
/-- The same for an attacker who hands in at most `m` proofs. -/
structure Crowd.Fits (A : S.Crowd U Y) (o : W.Z → Bool) (a h v n m : ℕ) : Prop where
  world : ∀ pk, (A pk).Calls (Sum.elim (Ask.onWorld o) fun _ => false) a
  hash : ∀ pk, (A pk).Calls (Sum.elim Ask.onHash fun _ => false) h
  value : ∀ pk, (A pk).Calls (Sum.elim Ask.onValue fun _ => false) v
  prove : ∀ pk, (A pk).Calls (Sum.elim Ask.onProve fun _ => false) n
  short : ∀ pk, Leaves (·.length ≤ m) (A pk)
end Scheme

/-- **Part 3.** The reduction to hiding makes the attacker's hash queries and one request a proof, and plays the members. The
distinguisher asks for each public key and value, and evaluates each of the at most t·h guesses. Its count holds marked calls
and values together. -/
def SecretCounts : Prop := ∀ (W : Ideal.World) (K X M V : Type) [Fintype K] [Nonempty K] (S : Scheme W K X M V) (U : ℕ)
    (A : S.Attacker U Prop) (o : W.Z → Bool) (f i w r p t np nv ns a h v n : ℕ),
  S.Costs o f i w r → S.PathCost o p → S.Γ.Lawful t np nv ns → A.Fits o a h v n →
  (S.zkR A).Fits h n ∧ (S.zkR A).Calls (fun | .other z => o z | _ => false) (a + (U + v) * f + n * (p + f + i + w)) ∧
  (S.prfR A).Calls (Sum.elim o fun _ => true) (a + U + v + n * (p + 1 + i) + t * h * f) ∧ (S.flip A).Fits o a h v n
/-- **Part 4.** The judge adds a root, a value and one verification. The other reductions add one check. -/
def ForgeCounts : Prop := ∀ (W : Ideal.World) (K X M V Y : Type) [Fintype K] [Nonempty K] [Fintype Y] [Nonempty Y]
    (S : Scheme W K X M V) (U : ℕ) (A : S.Forger U Y) (o : W.Z → Bool) (f i w r p t np nv ns a h v n q : ℕ),
  S.Costs o f i w r → S.PathCost o p → S.Γ.Lawful t np nv ns → A.Fits o a h v n q →
  let N := a + r + i + f + (U + v + 1) * f + n * (p + f + i)
  (S.judged A).Fits o (a + r + i) (h + nv) (v + 1) n ∧
  (S.forgeExt A).Fits h n 1 ∧ (S.forgeExt A).Calls (fun | .other z => o z | _ => false) N ∧
  (S.forgeStray A).Calls o N ∧ (S.forgeColl A).Calls o N ∧
  (S.forgePrf A).Calls (Sum.elim o fun _ => true) (a + r + i + f + U + (v + 1) + n * (p + 1 + i) + t * (h + nv) * f)
/-- **After part 4.** Each proof handed in adds a root and one verification or check. -/
def CrowdCounts : Prop := ∀ (W : Ideal.World) (K X M V Y : Type) [Fintype K] [Nonempty K] [Fintype Y] [Nonempty Y]
    (S : Scheme W K X M V) (U : ℕ) (A : S.Crowd U Y) (o : W.Z → Bool) (f i w r p t np nv ns a h v n m : ℕ),
  S.Costs o f i w r → S.PathCost o p → S.Γ.Lawful t np nv ns → A.Fits o a h v n m →
  let N := a + m * (r + i + f) + (U + v) * f + n * (p + f + i)
  (S.crowded A).Fits o (a + m * (r + i)) (h + m * nv) v n ∧
  (S.crowdExt A).Fits h n m ∧ (S.crowdExt A).Calls (fun | .other z => o z | _ => false) N ∧
  (S.crowdStray A).Calls o N ∧ (S.crowdColl A).Calls o N ∧
  (S.crowdPrf A).Calls (Sum.elim o fun _ => true) (a + m * (r + i + f) + U + v + n * (p + 1 + i) + t * (h + nv * m) * f)
/-- **Correctness.** The reduction runs the prover once a request. So the error is ε(h + np·n) for a complete proof system. -/
def GapCounts : Prop := ∀ (W : Ideal.World) (K X M V : Type) [Fintype K] [Nonempty K] (S : Scheme W K X M V) (U : ℕ)
    (A : S.Attacker U (S.Request U)) (o : W.Z → Bool) (f i w r p t np nv ns a h v n : ℕ), S.Γ.Lawful t np nv ns → A.Fits o a h v n →
  (S.Costs o f i w r → S.PathCost o p →
    (S.gapR A).Calls (Sum.elim o fun _ => false) (a + (U + v + 1) * f + n * (p + f + i + w) + i + w)) ∧
  Law.Calls Sum.isRight (S.gapR A) (h + np * n) ∧ ∀ ε, S.Γ.Complete S.ν ε → S.real (S.gapped A) ≤ ε (h + np * n)
/-- Part 3 for a proof system that hides with error `ε`. -/
def SecretBound : Prop := ∀ (W : Ideal.World) (K X M V : Type) [Fintype K] [Nonempty K] [Fintype X] [Fintype V] [Nonempty V]
    (S : Scheme W K X M V) (U : ℕ) (A : S.Attacker U Prop) (o : W.Z → Bool) (a h v n : ℕ) (ε : ℕ → ℕ → ℝ),
  A.Fits o a h v n → S.Γ.Hides S.ν ε → |S.real A - S.ideal A| ≤
    ε h n + max (prf S.F (S.prfR A)) (prf S.F (S.prfR (S.flip A))) + U * Fintype.card K / Fintype.card V
/-- Part 4 for a proof system that hides with error `ε` and extracts with error `ε'`. -/
def ForgeBound : Prop := ∀ (W : Ideal.World) (K X M V Y : Type) [Fintype K] [Nonempty K] [Fintype X] [Fintype V] [Nonempty V]
    [Fintype Y] [Nonempty Y] (S : Scheme W K X M V) (U : ℕ) (A : S.Forger U Y) (o : W.Z → Bool) (t np nv ns a h v n q : ℕ)
    (ε : ℕ → ℕ → ℝ) (ε' : ℕ → ℕ → ℕ → ℝ), S.Γ.Lawful t np nv ns → A.Fits o a h v n q → S.Γ.Hides S.ν ε → S.Γ.Extracts S.ν ε' →
  S.real (S.judged A) ≤ ε (h + nv) n + ε' h n 1 + stray S.T (S.forgeStray A) + coll S.F (S.forgeColl A)
    + prf S.F (S.forgePrf A) + (q + 2) ^ 2 / (2 * Fintype.card Y) + U * Fintype.card K / Fintype.card V

end Vrf.Ring
