import Standards.Fips204.Fast
import MlDsaRelation
/-! A test: the verifier of FIPS 204 and the relation R on the signatures of vectors.txt, whose verdicts come from another
implementation. -/
open Standards Standards.Fips204 HiddenSigRelation Words.Ball

def unhex : List Char → Bytes
  | a :: b :: r =>
    let d (c : Char) := if c.isDigit then c.toNat - 48 else c.toNat - 87
    .ofNat 8 (16 * d a + d b) :: unhex r
  | _ => []

def verify (P : ParameterSet) (pk ctx m s : Bytes) : Bool :=
  LengthChecked (fun pk σ => ML_DSA.Verify pk (bitsOfBytesLsb m) σ ctx) pk s == some true

recompile HiddenSigRelation.expand

/-- Decides R, where r is computed only once. -/
def holds {P : ParameterSet} (hγ : P.γ₂ = (q - 1) / 32) (n : Nat) (x : Expanded) (M' : Bits) (z) (E : Vector Fips204.R k) (r)
    (e : x.r z = r) : Bool :=
  @decide (HiddenSigRelation.R hγ n x M' z E) (by
    unfold HiddenSigRelation.R; rw [e]
    repeat' first
      | refine @instDecidableAnd _ _ ?_ ?_
      | refine @Nat.decidableForallFin _ _ fun _ => ?_
      | refine @Option.decidableExistsMem _ _ (fun _ => ?_) _
      | infer_instance)

/-- R on the decoded response and the integers of the decoded hint. -/
def relation (P : ParameterSet) (hγ : P.γ₂ = (q - 1) / 32) (n : Nat) (pk ctx m s : Bytes) : Bool :=
  LengthChecked (fun pk σ => do
    let (ct, z, some h) := sigDecode σ | false
    let x ← expand pk
    let M' := bitsOfBytesLsb ([0, .ofNat 8 ctx.length] ++ ctx ++ m)
    let E := integers h (x.r z (← SampleInBall ct))
    let c := (capped n (challenge hγ x M' E)).getD 0
    let r := x.r z c
    return holds hγ n x M' z E (fun d => if d = c then r else x.r z d) (funext fun d => by split <;> simp [*, r])) pk s == some true

/-- A line "sig set pk ctx m signature" is followed by lines "xor offset:value,.. verdict" that alter or extend the signature. -/
def main : IO UInt32 := do
  let mut cur : Bytes → List Bool := fun _ => []
  let mut sig : Bytes := []
  let mut n := 0
  let mut acc := 0
  let mut bad := 0
  for line in (← (← IO.getStdin).lines) do
    match line.splitOn " " with
    | ["sig", set, pk, ctx, m, s] =>
      let (pk, ctx, m) := (unhex pk.toList, unhex ctx.toList, unhex m.toList)
      cur := fun s => if set = "65" then [verify ML_DSA_65 pk ctx m s, relation ML_DSA_65 rfl 248 pk ctx m s]
        else [verify ML_DSA_87 pk ctx m s, relation ML_DSA_87 rfl 248 pk ctx m s]
      sig := unhex s.toList
    | ["xor", xs, v] =>
      let s := (xs.splitOn ",").foldl (fun s x => match x.splitOn ":" with
        | [o, d] => if o.toNat! < s.length then s.modify o.toNat! (· ^^^ .ofNat 8 d.toNat!) else s ++ [.ofNat 8 d.toNat!]
        | _ => s) sig
      let r := cur s
      n := n + 1
      if r.all id then acc := acc + 1
      if r.any (· != (v = "1")) then bad := bad + 1
    | _ => pure ()
  IO.println s!"{n} signatures, {acc} accepted, {bad} verdicts differ"
  return if bad = 0 then 0 else 1
