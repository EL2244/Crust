import Vrf.Lattice.Exec.Tables
import Vrf.Lattice.Exec.Shake
import Fips204.Statement.Keccak
/-! # The executable forms compute the model: statements

The model's programs run on a table `g` of the hash. The executable forms ask a function `H` for as many bytes as they need, and
return `none` if these run out or are more than the model's streams hold. -/
namespace Vrf.Lattice.Exec
open Common

/-- What `H` returns begins the answer of `g`. -/
def Serves (P : Params) (H : Hash) (g : Bytes → P.Stream) : Prop :=
  ∀ x n (i : Fin P.stream) (h : i.val < (H x n).size), (H x n)[i.val].toFin = g x i
/-- The stored key holds the model's key, but for the list of repeated draws. -/
def Key.Holds {P : Params} (k : Key P) (k' : SecretKey P) : Prop :=
  k.seed = k'.seed ∧ k.S = k'.S ∧ k.K.view = k'.K ∧ k.K7.K = k'.K7 ∧ k.pk = k'.pk

def Keygen : Prop := ∀ P H g, Serves P H g → ∀ seed k, expandSeed P H seed = some k →
  ∃ k', fixed g (Lattice.expandSeed P seed) = .pure k' ∧ k.Holds k'
def Evaluate : Prop := ∀ P H g, Serves P H g → ∀ (k : Key P) k', k.Holds k' → ∀ x o, evaluate H k x = some o →
  fixed g (Lattice.evaluate P k' x) = .pure o.get
def Verify : Prop := ∀ P H g, Serves P H g → ∀ pk x proof o, verify P H P.tables pk x proof = some o →
  fixed g (Lattice.verify P pk x proof) = .pure (o.map Vector.get)
/-- The proof, the claim and all verdicts agree, for any rule of the walk. -/
def Prove : Prop := ∀ P H g, Serves P H g → ∀ T : Lits, T.Ok P → ∀ (k : Key P) k', k.Holds k' → ∀ rule x rnd r,
  prove H T rule k x rnd = some r → fixed g (Lattice.prove rule k' x rnd) = .pure (r.1, k'.repeats, r.2)
/-- The rule on integers meets the precision of SPEC.md. -/
def RulePrecise : Prop := ∀ P : Params, 0 < P.coin → Precise P (rule P)
/-- SHAKE on byte arrays serves the streams of SHAKE128 and SHAKE256, and returns as many bytes as are asked. -/
def ShakeServes : Prop := ∀ P : Params,
  (Serves P Shake.shake128 (fun x i => Fips204.Keccak.shake128 x i) ∧ ∀ x n, (Shake.shake128 x n).size = n) ∧
  Serves P Shake.shake256 (fun x i => Fips204.Keccak.shake256 x i) ∧ ∀ x n, (Shake.shake256 x n).size = n
/-- The lists of Exec/Tables are the tables of SPEC.md. -/
def Listed : Prop := lits1.Ok cat1 ∧ lits3.Ok cat3 ∧ lits5.Ok cat5 ∧ litsTight.Ok tight
/-- What the executable forms compute on `H` and the lists `T` is what the model computes on the hash `shake`. -/
def Runs (P : Params) (H : Hash) (shake : Bytes → ℕ → Fin 256) (T : Lits) : Prop :=
  let g : Bytes → P.Stream := fun x i => shake x i
  Precise P (rule P) ∧ (∀ pk x proof o, verify P H T.F pk x proof = some o →
    fixed g (Lattice.verify P pk x proof) = .pure (o.map Vector.get)) ∧
  ∀ seed k, expandSeed P H seed = some k → ∃ k', fixed g (Lattice.expandSeed P seed) = .pure k' ∧ k'.pk = k.pk ∧
    (∀ x o, evaluate H k x = some o → fixed g (Lattice.evaluate P k' x) = .pure o.get) ∧
    ∀ x rnd r, prove H T (rule P) k x rnd = some r → fixed g (Lattice.prove (rule P) k' x rnd) = .pure (r.1, k'.repeats, r.2)
open Fips204.Keccak in
def Replay : Prop := Runs cat1 Shake.shake128 shake128 lits1 ∧ Runs cat3 Shake.shake256 shake256 lits3 ∧
  Runs cat5 Shake.shake256 shake256 lits5 ∧ Runs tight Shake.shake128 shake128 litsTight
end Vrf.Lattice.Exec
