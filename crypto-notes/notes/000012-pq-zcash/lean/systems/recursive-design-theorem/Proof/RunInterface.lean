import Statement.KeyedStatement
import Validator.Validator
/-! What a run gives. -/
namespace ReadStatement
open LedgerRules.ChainCircuits LedgerRules.Safe LedgerRules.Safe.Fam LedgerRules.RecursiveRows LedgerRules.RecursiveRows.RecursiveSoundness LedgerRules.ChainCircuits.CachedHistory CompiledCircuits CompiledCircuits.Cfg List
variable (c : Cfg) (κ : W) (F : Fl)
def item (q : Stamp) : Item := root c κ q ++ limbs q.2.2.tail
structure Ran (bs : List (List Str)) (s : Led c) : Prop where
  node : NodeO (opsR c) (dial c).P (hsR c) (schC fun _ => dial c) (lane0 (dial c).P) s.ch s.st.1
  all : ∀ l r, l :: r <:+ s.ch → ∀ p ∈ l.1, ∃ e, (r.length, p, e) ∈ s.Q
  each : ∀ q ∈ s.Q, (∃ l r, l :: r <:+ s.ch ∧ q.1 = r.length ∧ q.2.1 ∈ l.1) ∧ nodeR (opsR c) (dial c).P (gyR κ) true q.2.2.tail (fun _ _ _ _ => true) q.2.1 = true
  proofs : s.Q.map (·.2.2) = bs.flatMap (·.drop 3)
def RunOk : Prop := ∀ pk c fl ad bs, ∀ r ∈ runR pk c fl ad bs, let F := dec fl; let κ := keyOf fl; cutB fl = true ∧ ∃ A ∈ adv F ad, ldB pk c κ F A = true ∧ ∃ s, Ran c κ bs s ∧ s.Ok c bs (msgs c s) ∧
  (∀ q ∈ s.Q, rootOk F κ (item c κ q) = true ∧ callsN F κ (item c κ q) ⊆ r.2.1 ∧ rootH c κ q ⊆ r.2.1) ∧ zipWith (· ++ limbs ·.tail) r.1 (bs.flatMap (·.drop 3)) = s.Q.map (item c κ) ∧ (spell c (msgs c s)).1 ⊆ r.2.1 ∧ r.2.2 = lanes0 pk ++ (spell c (msgs c s)).2
/-- the model's lists of a chain -/
def clr (h : ∀ t : ℕ, (dial c).next (dial c) = true) (s : Led c) : List (LedgerRules.Safe.Call W4) := let o := opsR c; let P := (dial c).P; let G := fam (cs := fun _ => dial c) h QuadByteHash.p12; let vs := viewsM o P (s.ch.map (mb o)); let f := setOf P false vs
  ((1043, [zero o]) :: (range 8).map fun j => ca (emp o j) (emp o j)) ++ clear1 G s.ch ++ (filesCQuad o false f (P.x vs.length) ++ CompiledCircuits.Cfg.rowsN o 13 8 f (P.x vs.length + 1)) ++
    s.Q.flatMap fun q => (evH o P q.2.1 [] []).own o P 4094 q.2.1
def UsedOk : Prop := ∀ c κ h bs s, Ran c κ bs s → clr c h s ⊆ msgs c s
end ReadStatement
