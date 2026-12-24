import SignerRow.StatelessSecrets
/-! An interface for the ideal-cipher model. For the proof's sake the attacker gets more than a cipher query gives: it may read all chaining values of one (counter, block). -/
open Finset Classical Function
attribute [-instance] instDecidableEqProd Fintype.decidablePiFintype instDecidableEqSum FinEnum.decEq Leaf.instDecidableEqD
set_option linter.unusedSectionVars false
namespace TowerProofs.SqueezeOracle
open TowerProofs.CosetLeafHiding Leaf TowerField
attribute [local irreducible] fK fD
inductive GmC (Rq Rl α : Type) : Type
  | ret (a : α)
  | ask (z : In) (k : Ent → GmC Rq Rl α)
  | peek (t : K) (b : Out) (k : (Leaf.Dg → Out) → GmC Rq Rl α)
  | sign (r : Rq) (k : Rl → GmC Rq Rl α)
variable {Key Tk Rq Rl Sd α : Type} {IM J : Rq → Type}
inductive GmC.Bd : GmC Rq Rl α → ℕ → ℕ → Prop
  | ret {a q n} : Bd (.ret a) q n
  | ask {z k q n} : (∀ e, Bd (k e) q n) → Bd (.ask z k) (q + 1) n
  | peek {t b k q n} : (∀ e, Bd (k e) q n) → Bd (.peek t b k) (q + 1) n
  | sign {r k q n} : (∀ l, Bd (k l) q n) → Bd (.sign r k) q (n + 1)
theorem GmC.Bd.le {A : GmC Rq Rl α} {q n} (h : A.Bd q n) : ∀ {q' n'}, q ≤ q' → n ≤ n' → A.Bd q' n' := by
  induction h with
  | ret => exact fun _ _ => .ret
  | ask _ ih => rintro (_ | _) _ a b; omega; exact .ask fun e => ih e (by omega) b
  | peek _ ih => rintro (_ | _) _ a b; omega; exact .peek fun e => ih e (by omega) b
  | sign _ ih => rintro _ (_ | _) a b; omega; exact .sign fun e => ih e a (by omega)
/-- the counters in N from f, the rest from f0 -/
noncomputable def mixC (N : List K) (f0 f : ro.Ω) (z : In) : Out := if z.1 ∈ N then f z else f0 z
variable [∀ r, DecidableEq (IM r)] [∀ r, DecidableEq (J r)] [∀ r, Fintype (IM r)] [∀ r, Fintype (J r)] [Fintype Sd] [Fintype Key] [Fintype Tk] [Fintype Rq] (S : Sgn Key Rq Rl IM J Sd)
/-- resF; a peek is not recorded -/
noncomputable def Sgn.resC (ω : ro.Ω) (a : Key × (Rq → Sd)) : GmC Rq Rl α → Finset Ent → α × Finset Ent
  | .ret y, D => (y, D)
  | .ask z k, D => resC ω a (k (ro.ans ω z)) (insert (ro.ans ω z) D)
  | .peek t b k, D => resC ω a (k fun v => ω (t, v, b)) D
  | .sign r k, D => let v := S.vr ω a.1 r (a.2 r); resC ω a (k v.1) (D ∪ v.2)
/-- the key stays hidden from G guesses, for ANY function f0 off the counters N -/
def Sgn.Hid (F : Key → Tk) (N : List K) (p : ℝ) (l : ℕ) : Prop := ∀ (gs : Finset Ent × Finset Ent → List Key) (G : ℕ) (A : Tk → GmC Rq Rl (Finset Ent)) (q n : ℕ) f0, (∀ y, (gs y).length ≤ G) → (∀ e, (A e).Bd q n) →
  pr (fun x : (Key × (Rq → Sd)) × ro.Ω => x.1.1 ∈ gs (S.resC (mixC N f0 x.2) x.1 (A (F x.1.1)) ∅)) ≤ n * (2 * q + n * l) * p + Fintype.card Tk * G / Fintype.card Key
end TowerProofs.SqueezeOracle
