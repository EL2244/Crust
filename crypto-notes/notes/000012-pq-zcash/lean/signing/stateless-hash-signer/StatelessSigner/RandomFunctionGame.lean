import HashSignerSecurity.Base
/-! The forgery game with random functions (classical queries only), over the abstract signer.
The adversary is given more than the game on the scheme gives: all public values at once, the digest of each
signature, and a whole slice of B for one evaluation. So free evaluations need not be made. -/
open Finset BigOperators
namespace HashSigs.RandomFunctionGame
/-- The carrier types: keys, seeds, subkeys, parameters, coins, messages, randomisers, inputs. -/
structure Ty where
  (U Seed K P O M R Msg Ad Sec Val Out : Type)

variable (t : Ty)
inductive Qry
  | pub (u : t.U) | sign (u : t.U) (o : t.O) (m : t.M) | corrupt (u : t.U)
  | evH (x : t.P × t.Ad × t.Msg) | ev8 (x : t.P × t.R × t.Out × t.M)
  | b11 (s : t.Seed) | b9 (k : t.K) | b12 (k : t.K)
abbrev View := (t.Ad → Option t.Out) × (t.Sec → Option t.Val)
inductive Ans
  | pub (p : t.P) (w : View t) | sig (p : t.P) (w : View t) (r : t.R) (D : t.Out) | seed (s : t.Seed)
  | out (o : t.Out) | keys (k : t.K × t.K × t.P) | secs (S : t.Sec → t.Val) | rs (f : t.O × t.M → t.R)
/-- Seeds, B at types 11, 9-10, 12, H at types 1-7, H at type 8. -/
abbrev World := (t.U → t.Seed) × (t.Seed → t.K × t.K × t.P) × (t.K → t.Sec → t.Val) ×
  (t.K → t.O × t.M → t.R) × (t.P × t.Ad × t.Msg → t.Out) × (t.P × t.R × t.Out × t.M → t.Out)
variable {t}
def Qry.isEval : Qry t → Bool
  | .pub _ | .sign .. | .corrupt _ => false
  | _ => true
namespace World
variable (w : World t)
def seed := w.1
def B11 := w.2.1
def B9 := w.2.2.1
def B12 := w.2.2.2.1
def H := w.2.2.2.2.1
def H8 := w.2.2.2.2.2
def P (u : t.U) : t.P := (w.B11 (w.seed u)).2.2
def S (u : t.U) : t.Sec → t.Val := w.B9 (w.B11 (w.seed u)).1
def R (u : t.U) : t.O × t.M → t.R := w.B12 (w.B11 (w.seed u)).2.1
end World
variable (A : Abs t.Ad t.Sec t.Val t.Out) (mk : List t.Val → t.Msg)
def tabW (w : World t) (u : t.U) : t.Ad → t.Out :=
  A.tab (fun T M => w.H (w.P u, T, mk M)) (w.S u)
/-- The real oracles. -/
noncomputable def real (w : World t) : Qry t → Ans t
  | .pub u => .pub (w.P u) (A.view (tabW A mk w u) (w.S u) ∅)
  | .sign u o m =>
      let D := w.H8 (w.P u, w.R u (o, m), tabW A mk w u A.top, m)
      .sig (w.P u) (A.view (tabW A mk w u) (w.S u) (A.sel D)) (w.R u (o, m)) D
  | .corrupt u => .seed (w.seed u)
  | .evH x => .out (w.H x)
  | .ev8 x => .out (w.H8 x)
  | .b11 s => .keys (w.B11 s)
  | .b9 k => .secs (w.B9 k)
  | .b12 k => .rs (w.B12 k)
/-- What the trace property gives from a forgery whose verification is among the evaluations made. -/
def Win {α : Type} (w : World t) (θ : List (Qry t × α)) : Prop :=
  ∃ u m, ¬ asked θ (.corrupt u) ∧ (∀ o, ¬ asked θ (.sign u o m)) ∧
    ((∃ p M, p ≠ w.P u ∧ asked θ (.evH (p, A.top, M)) ∧ w.H (p, A.top, M) = tabW A mk w u A.top) ∨
     ∃ r, asked θ (.ev8 (w.P u, r, tabW A mk w u A.top, m)) ∧
       A.Desc (tabW A mk w u) (w.S u)
         (fun T M o => asked θ (.evH (w.P u, T, mk M)) ∧ w.H (w.P u, T, mk M) = o)
         (w.H8 (w.P u, r, tabW A mk w u A.top, m)))

end HashSigs.RandomFunctionGame
