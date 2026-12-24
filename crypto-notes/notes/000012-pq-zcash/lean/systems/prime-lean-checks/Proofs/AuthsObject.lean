import Proofs.StepEquations
import Proofs.TreeGrowth
import LedgerSpec.Derivations
/-! What an Auths object means. -/
namespace PrimeDesign
variable (c : Cfg) (E : Env) (C : Ev → Prop)
/-- All but left of the t signatures on H_msg(m, cl, avk) are logged, at rising places below next. -/
def Counted (avk m cl : W) (next left : Nat) : Prop := ∃ (alg t : Nat) (kr hv M : W) (ps : List (Nat × Str × W)),
  Hs E C .pol [num alg, num t, kr, hv] avk ∧ alg < 256 ∧ t ≤ 16 ∧ Hs E C .msg [m, cl, avk] M ∧ ps.length + left = t ∧ ps.Pairwise (·.1 < ·.1) ∧
  ∀ p ∈ ps, p.1 < next ∧ p.1 < 16 ∧ C (.sig alg p.2.1 M) ∧ ∃ lf sibs, Ok E C (leaf p.2) lf ∧ sibs.length = 4 ∧ Ok E C (path .kn lf p.1 sibs) kr
def Opn (avk : W) (w : Link) : Prop := ∃ beta au x, Hs E C .ak [avk, beta] au ∧ Hs E C (if w.1 then .fcw else .rk) [x, au] w.2
/-- The links l above cur are walked: signed in full, each opened on avk. -/
def Part' (avk m cur : W) (l : List Link) : Prop := ∃ cl n, Ok E C (links cur l) cl ∧ Counted E C avk m cl n 0 ∧ ∀ w ∈ l, Opn E C avk w
/-- A whole chain. -/
def Wk (m avk : W) (l : List Link) : Prop := l ≠ [] ∧ ∃ z, Hs E C .c0 [] z ∧ Part' E C avk m z l
def flat (cs : List (W × W × List Link)) : List (W × Link) := cs.flatMap fun x => x.2.2.map (x.1, ·)
/-- as are the roots of whole chains, at most one chain per account and message, account words at most last. -/
def Done (last : W) (as : List W) : Prop := ∃ cs rs, (∀ x ∈ cs, Wk E C x.1 x.2.1 x.2.2 ∧ ∃ o, Hs E C .on [x.2.1, x.1] o ∧ swap o ≤ swap last) ∧
  cs.Pairwise (fun x y => x.1 = y.1 → x.2.1 ≠ y.2.1) ∧ All2 (fun p r => Ok E C (aRoot p.1 p.2) r) (flat cs) rs ∧ rs.Perm as
/-- The links ls are a disjoint union of whole chains under m. -/
def Covered (m : W) (ls : List Link) : Prop := ∃ cs : List (W × List Link), (∀ x ∈ cs, Wk E C m x.1 x.2) ∧ (cs.map (·.1)).Nodup ∧ (cs.flatMap (·.2)).Perm ls
def AState (avk m s : W) (l : List Link) : Prop := (s = 0 ∧ Wk E C m avk l) ∨
  (∃ cl next left, next ≤ 16 ∧ left < 2 ^ 64 ∧ Hs E C .sg [avk, m, cl, num next, num left] s ∧ Counted E C avk m cl next left ∧ l = []) ∨
  ∃ cur, Hs E C .wk [avk, m, cur] s ∧ Part' E C avk m cur l
/-- O says what the object's set holds. -/
def AuthsO (s o : W) (O : List W → Prop) : Prop := ∃ avk m l rs, Hs E C .on [avk, m] o ∧ O rs ∧
  All2 (fun w r => Ok E C (aRoot m w) r) l rs ∧ AState E C avk m s l
end PrimeDesign
