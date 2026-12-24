import Ledger.TermKeyDiscipline
/-! The discipline read on plays through Fix (proof device), and the record of past moves -/
namespace PrunedLedger
open Hide KeyedHops Classical
abbrev Nx := List T → List (T × T) → Prop
def NeqD (V : List T) (x y : T) (k : Nx) : Nx := fun W C =>
  (Unif x ∧ x ∉ V ∧ x ≠ y ∧ (y.IsW ∨ Unif y)) ∧ Good V (x :: y :: W) C ∧ k (x :: y :: W) ((x, y) :: C)
def CmpD (V : List T) (u u' : T) (k : Nx) : Nx :=
  if ¬ u.IsW then NeqD V u u' k else if ¬ u'.IsW then NeqD V u' u k else k
def TiesD (V : List T) (x : T) (D : List T) (k : List T → Nx) : Nx := match watch x with
  | some u => if u ∈ D then k D else D.foldr (CmpD V u) (k (u :: D))
  | none => k D
noncomputable def repn (L : List (T × Nat)) (n : T → T) (x : T) : T := if (n x).IsW then n x else can L x
def DB (ω : K Tag Nat → Nat) : Play Tag → List (T × Nat) → List Nat → (T → T) → List T → List T → Nx
  | .ret _, _, _, _, _, _ => fun _ _ => True
  | .ask _ _ k, L, ans, n, D, V => fun W C => ∀ v, Fix ω L (v :: ans) n → DB ω (k v) L (v :: ans) n D V W C
  | .test x y k, L, ans, n, D, V => fun W C => DB ω (k (decide (n x = n y))) L ans n D V W C ∧ (n x ≠ n y →
      TiesD V (repn L n x) D (fun D => TiesD V (repn L n y) D fun D =>
        CmpD V (repn L n x) (repn L n y) (DB ω (k false) L ans n D V)) W C)
  | .shw x k, L, ans, n, D, V | .dec x k, L, ans, n, D, V => fun W C =>
      (∀ v, n x = .w v → DB ω (k v) L ans n D V W C) ∧ (¬ (n x).IsW → TiesD V (can L x) D (fun D W C =>
        Unif (can L x) ∧ can L x ∉ V ∧ Good (can L x :: V) W C ∧ ∀ v n', Fix ω ((x, v) :: L) ans n' →
          DB ω (k v) ((x, v) :: L) ans n' D (can L x :: V) W C) W C)

variable {U : Nat}
/-- plans (request, number of z), addresses shown, notes opened, and whether the last move but
openings was a plan -/
structure Past (U : Nat) where
  (plans : List (Ask U × Nat)) (pks : List (Payee U)) (opened : List (Nat × Option Nat)) (just : Bool)
def NoteName.at : NoteName → Option (Nat × Option Nat)
  | .out p i => some (p, some i) | .change p _ => some (p, none) | .plain _ => none
def Past.payee (g : Past U) : NoteName → Option (Payee U)
  | .out p i => g.plans[p]?.bind fun x => x.1.outs[i]?.map (·.1) | .change p _ => g.plans[p]?.map (·.1.pks)
  | .plain _ => none
/-- the rule on the moves address, release, list and open; Past.Admitted adds credit and plan -/
def Past.Ok (g : Past U) : Move U → Prop
  | .address .. | .release .. => True
  | .list _ _ N _ => (g.payee N).isSome ∨ N.at = none
  | .opn N => (g.payee N).isSome ∧ ∀ x ∈ N.at, x ∈ g.opened ∨ g.just ∧ x.1 + 1 = g.plans.length
  | _ => False
def Past.after (g : Past U) : Move U → Reply → Past U
  | .address a k, _ => { g with pks := .addr a k :: g.pks, just := false }
  | .opn N, _ => { g with pks := (g.payee N).toList ++ g.pks, opened := N.at.toList ++ g.opened }
  | .plan _ q (.fresh i), .words _ => { g with plans := g.plans ++ [(q, i)], just := true }
  | _, _ => { g with just := false }
end PrunedLedger
