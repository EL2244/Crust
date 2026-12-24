import Proofs.MetTests
import Proofs.ProductCommutes
import HostPrograms.ArchiveHost
/-! The kernel does not run mergeSort, and products are slow: definitions are copied onto equal ones that it runs. -/
namespace PrimeDesign.KernelDemo
variable {α : Type}
def mrg (le : α → α → Bool) : List α → List α → List α
  | [] => id
  | x :: xs => List.rec (x :: xs) fun y ys r => if le x y then x :: mrg le xs (y :: ys) else y :: r
theorem mrg_eq (le : α → α → Bool) : ∀ l m, mrg le l m = l.merge m le
  | [], m => by simp [mrg]
  | x :: xs, m => by
    induction m with
    | nil => simp [mrg]
    | cons y ys ih => rw [List.cons_merge_cons, ← ih, ← mrg_eq le xs]; rfl
def ms (le : α → α → Bool) : Nat → List α → List α
  | n + 1, a :: b :: l => mrg le (ms le n ((a :: b :: l).take ((l.length + 3) / 2))) (ms le n ((a :: b :: l).drop ((l.length + 3) / 2)))
  | _, l => l
theorem ms_eq (le : α → α → Bool) : ∀ n (l : List α), l.length ≤ n → ms le n l = l.mergeSort le
  | n, [], _ => by cases n <;> simp [ms]
  | n, [_], _ => by cases n <;> simp [ms]
  | n + 1, a :: b :: l, h => by
    simp only [List.length_cons] at h
    rw [ms, ms_eq le n _ (by simp; omega), ms_eq le n _ (by simp; omega), mrg_eq, List.mergeSort.eq_3]
    simp only [List.MergeSort.Internal.splitInTwo_fst, List.MergeSort.Internal.splitInTwo_snd, List.length_cons]
def msort {α : Type} (l : List α) (le : α → α → Bool) : List α := ms le l.length l
theorem msort.eq : @List.mergeSort = @msort := by funext α l le; exact (ms_eq le _ l (Nat.le_refl _)).symm
def same' (c : Cfg) (ctx : W) (L R : List Part) : Pg Unit := if c.X then do
  let _ ← (L ++ R).mapM (·.key c); need ((L.flatMap (·.mem)).Perm (R.flatMap (·.mem))) else do
  let a ← h .zeta (ctx :: num L.length :: (← (L ++ R).mapM (·.key c)).flatten); let b ← h .z2 [a]
  let l := L.flatMap (·.mem); let r := R.flatMap (·.mem)
  need (l.length ≤ 2 * c.room ∧ r.length ≤ 2 * c.room ∧ (l.Perm r ∨ prod a b l = prod a b r))
  .say l r (pure ())
theorem same'.eq : same = same' := by
  funext c ctx L R
  have e : ∀ a b l r, (List.Perm l r ∨ prod a b l = prod a b r) = (prod a b l = prod a b r) := fun a b l r => propext ⟨fun h => h.elim (comm a b l r) id, .inr⟩
  simp only [same, same', need, e]
open Lean Meta in
/-- n.k is n with the two swapped in; n.k.eq : n = n.k where the types allow it. The kernel checks both. -/
def clone : Nat → Name → StateT (NameMap (Option Name)) MetaM (Option Name)
  | 0, _ => throwError "deep"
  | f + 1, n => do
    if let some r := (← getThe (NameMap (Option Name))).find? n then return r
    let .defnInfo d ← getConstInfo n | return none
    unless (`PrimeDesign).isPrefixOf n do return none
    let mut m : List (Name × Name) := []
    for g in (mkApp d.value d.type).getUsedConstants do if let some g' ← clone f g then m := (g, g') :: m
    let k := n ++ `k
    modify (·.insert n (if m.isEmpty then none else some k))
    if m.isEmpty then return none
    if (← getEnv).contains k then return k
    let sub (m : List (Name × Name)) (e : Expr) := e.replace fun | .const g u => (m.lookup g).map (mkConst · (if g == ``List.mergeSort then [] else u)) | _ => none
    addDecl (.defnDecl { d with name := k, value := sub m d.value, type := sub m d.type, all := [k] })
    if sub m d.type == d.type && d.levelParams.isEmpty && (← m.allM fun g => return (← getEnv).contains (g.2 ++ `eq)) then
      let mut v := d.value; let mut p ← mkEqRefl v
      for g in m do
        let mo ← withLocalDeclD `x (← inferType (mkConst g.2)) fun x => mkLambdaFVars #[x] (v.replace fun e => if e.isConstOf g.1 then some x else none)
        p ← mkEqTrans p (← mkCongrArg mo (mkConst (g.2 ++ `eq))); v := sub [g] v
      addDecl (.thmDecl { name := k ++ `eq, levelParams := [], type := ← mkEq (mkConst n) (mkConst k), value := p })
    return k
open Lean Elab Command in
elab "kclone" n:ident : command => liftTermElabM do
  let _ ← (clone 99 (← realizeGlobalConstNoOverload n)).run ((({} : NameMap _).insert ``List.mergeSort (some ``msort)).insert ``same (some ``same'))
kclone test
kclone hostFile
theorem met_k {c : Cfg} {hist hist' : Cfg → Hist} (e : hist = hist') (K : HHost (hist' c)) (h1 : test.k c K) : Met c hist := e ▸ met_by K (test.k.eq ▸ h1)
end PrimeDesign.KernelDemo
