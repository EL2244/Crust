import Hiding.Code.MaskedProver
import Hiding.Code.PlainCoins
import Hiding.Code.HidingLoadTest
import Hiding.Code.Fill
import Hiding.GroupProver
import Authority.ApprovalTables.Plain
/-! Prover, simulator and their tests, on files as bytes. -/
namespace ByteValidator.Mk
def tbOf (f : List ByteArray) (br s : Nat) : Tables := (((Raws.of f).load.kit br).at s).tb
def body (T : Tables) (x : Stmt) (b : Bits) : (Nat → Str) × (List Str → Str) := let s := shown T x b
  (s.1, fun cs => if cs.length < 7 then s.2 (T.coS cs) cs.length else [])
/-- The words that mask and start put, bound once. -/
def close (T : Tables) (τ : Tp) : F := let Q := QW T (on (free T) τ); grid T fun r s t => psi T (v0 T Q r s t) r s t
def aim (T : Tables) (x : Stmt) (po : Nat) (n : Cn) : F := let A := T.aw T.pre n x; let z : Bits := fun _ _ _ => false
  A.y0 + dot A.la (kws (le 1808 po) 113) 113 + grid T (Ph T x z (QW T z) n.c)
def coreB (c : Cfg) (f : List ByteArray) (y : Grp) : Body' := fun τ => let T := tbOf f y.x.br y.x.step; let X := fill2 T.K c y.x y.po y.w y.s y.z
  let s := close T (τ 0); body T y.x (xr (xr (T.bits X) (on (spare T) (τ 1))) (xr (on (free T) (τ 0)) (put 4 s)))
def simB (f : List ByteArray) (x : Stmt) (po : Nat) (cs : List Str) : Body' := fun τ => let T := tbOf f x.br x.step
  let n := T.cn ((T.coS cs).take T.n6); let y := aim T x po n; let z := n.r0.pow 3 * y; let s := close T (τ 0)
  body T x (xr (xr (put 4 y) (put 1 z)) (xr (on (free T) (τ 0)) (put 4 s)))
theorem coreB_eq (c f y τ) : let T := tbOf f y.x.br y.x.step; coreB c f y τ = body T y.x (real T (T.bits (fill2 T.K c y.x y.po y.w y.s y.z)) (τ 0, τ 1)) := rfl
theorem simB_eq (f x po cs τ) : let T := tbOf f x.br x.step; simB f x po cs τ = body T x (sim T x po ((T.coS cs).take T.n6) (τ 0, τ 1)) := rfl
def okB (f : List ByteArray) : List Nat → Bool
  | [br, s, k] => let T := tbOf f br s; (T.ok && T.nO ≤ 160 && T.NPW = 113 && T.K = k) && T.full (Raws.of f).b0.k.hm && T.blind
  | _ => let h := (Raws.of f).b0.k.hm; (ApTab.can h).test h
def plainB (f : List ByteArray) (x : Stmt) : List Str → Bool := (tbOf f x.br x.step).plain
end ByteValidator.Mk
