import Run.Rfc9382Second
import Standards.Rfc9383Second

/-! Values are given as in Run/Rfc9382Second.lean. A context that is left out is `-1`. -/
namespace Run.Rfc9383Second
open Standards Standards.Rfc9383Second Run.Rfc9382Second
open Standards.Rfc9382Second (Group SHA MAC table1)

def shared (g : Group) : List Value → Option (Shared g.setting × List Value)
  | M :: N :: context :: .bytes idProver :: .bytes idVerifier :: w0 :: rest => do
    let context ← match context with | .int (-1) => some none | .bytes c => some (some c) | _ => none
    some (⟨context, pair idProver idVerifier, pair (← element g Prover M) (← element g Verifier N), ← fin _ w0⟩, rest)
  | _ => none

def protocol (name : String) : Group × SHA × MAC → List Op
  | (g, f, m) => [
    ("values-" ++ name, fun args => do
      let (s, [w1, x, y]) ← shared g args | none
      let (w1, x, y) := (← fin _ w1, ← fin _ x, ← fin _ y)
      let (L, X, Y) := (L g.setting w1, s.share Prover x, s.share Verifier y)
      let ((Z, V), (Z', V')) := (s.proverValues w1 x Y, s.verifierValues L y X)
      let TT ← s.TT X Y (Z, V)
      let (K_confirm, K_shared) ← keys (suite f m) TT
      let (confirmP, confirmV, _) ← s.secrets (suite f m) X Y (Z, V)
      some (([L, X, Y, Z, V, Z', V'].map g.setting.encode ++ [TT, ← (suite f m).Hash TT, K_confirm Prover,
        K_confirm Verifier, confirmP, confirmV, K_shared]).map .bytes)),
    ("prover-" ++ name, fun args => do
      let (s, w1 :: x :: arriving) ← shared g args | none
      some (shown ((s.prover (suite f m) (← fin _ w1) (← fin _ x)).run (← strings arriving)))),
    ("verifier-" ++ name, fun args => do
      let (s, .bytes L :: y :: arriving) ← shared g args | none
      some (shown ((s.verifier (suite f m) (← g.setting.decode L) (← fin _ y)).run (← strings arriving))))]

/-- `register` runs with a PBKDF that has the one given value. -/
def registration (name : String) (g : Group) : List Op := [
  ("register-" ++ name, fun
    | [.bytes pw, .bytes idProver, .bytes idVerifier, .bytes input, .bytes output] =>
      if h : _ then
        match register g.setting (fun X => if X = input then some (Sec1.whole output) else none) pw
          (pair idProver idVerifier) h with
        | some (w0, w1) => some [.int w0.val, .int w1.val]
        | none => none
      else some [.fail]
    | _ => none),
  ("least-" ++ name, fun | [.int (.ofNat k)] => some [.int (leastOutput g.setting.p k)] | _ => none),
  ("accept-" ++ name, fun | [.bytes X] => some (result ((accept g.setting X).map g.setting.encode)) | _ => none)]

def ops : List Op :=
  suites.flatMap protocol.uncurry ++ groups.flatMap registration.uncurry ++ groups.flatMap group.uncurry ++ [
  ("scrypt", fun | [] => some [.int scrypt.1, .int scrypt.2.1, .int scrypt.2.2] | _ => none),
  ("table", fun | [] => some (table1.map row) | _ => none)]

end Run.Rfc9383Second
