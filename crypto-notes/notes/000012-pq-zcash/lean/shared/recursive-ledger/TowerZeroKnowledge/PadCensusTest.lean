import TowerProofs.DeferredTables
/-! The census of pads of a masked top, as a test on the program. adv, role, prod are advice: free words; 1, 2 = ra, rb, j + 3 = pad number j of the run; factors of a product word. -/
namespace TowerProofs.PadCensus
open SlotProgramsModel
def tF (ni k : Nat) : List Nat := List.range' k (2 * (ni + 13)) ++ (List.range' (k + 2 * (ni + 13)) 3 ++ [])
def tL (ns : Nat → Nat) (ni : Nat) (kl : Nat → Nat) : Nat → List Nat
  | 0 => tF ni (kl 0) ++ (List.range' (kl 0 + 2 * ni + 29) (2 * ns 0) ++ [])
  | l + 1 => let k := kl (l + 1) + 2 * ni + 29
    tF ni (kl (l + 1)) ++ (List.range' k 1 ++ (List.range' (k + 1) (2 * 13) ++ (List.range' (k + 27) 1 ++ (List.range' (k + 28) (2 * ns (l + 1)) ++ (tL ns ni kl l ++ [])))))
def tT (kt kp : Nat → Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | k + 1, j => List.range' (kt k) (2 * j) ++ (List.range' (kp k) 2 ++ tT kt kp k (j + 1))
def iL (k1 la lN : Nat) (kt kp : Nat → Nat) : List Nat := List.range' k1 1 ++ (List.range' (k1 + 1) (2 * la) ++ (List.range' (k1 + 1 + 2 * la) 1 ++ (tT kt kp 4 lN ++ [])))
variable (P : Prog) (C H : Nat) (adv : Nat → Bool) (role : Nat → Nat) (prod : Nat → Option (Nat × Nat))
def fw (n : Nat) : Bool := adv n && decide (20 ≤ n % 4096 ∧ n % 4096 < 52 ∧ C ≤ n / 4096 / 512 ∧ 2 * (n / 4096 / 512) + (n % 4096 - 20) / 16 < 2 * C + H)
def fm (k s : Nat) : List (Nat × Nat × Q) := P.form.getD (([P.sa, P.sb, P.sc, P.sx].getD k #[]).getD s 0) []
def rd (k s : Nat) : Option Nat := ((fm P k s).find? fun t => fw C H adv t.1).map (·.1)
/-- slot s; s0 = the slot of ra rb = rc; x-slots below nx hold indices and bits -/
def slot (s0 nx s : Nat) : Bool := let r := fun k => rd P C H adv k s
  ((List.range 4).all fun k => (r k).all fun n => match fm P k s with
    | [t] => decide (t.1 = n ∧ t.2.2 = 1) && (List.range 128).all fun i => decide ((P.view.getD t.2.1 #[]).getD i 0 = Q.of (2 ^ i))
    | _ => false) &&
  (match r 0, r 1, r 2 with
    | none, none, none => s ≠ s0
    | some a, some b, some c => prod a = none ∧ prod b = none ∧ prod c = some (a, b) ∧ P.cls.getD 0 0 ≤ s ∧ s < P.ns ∧ if s = s0 then role a = 1 ∧ role b = 2 else role a ≠ 1 ∧ role a ≠ 2 ∧ role b ≠ 1 ∧ role b ≠ 2
    | _, _, _ => false) && (s < nx → r 3 = none)
/-- sl = the x-slots of the pads of the run, in order -/
def cenB (sp s0 nx : Nat) (sl : List Nat) : Bool := (P.form.getD 0 []).isEmpty && (List.range (2 ^ sp)).all (slot P C H adv role prod s0 nx) &&
  sl.zipIdx.all fun x => x.1 < 2 ^ sp && (rd P C H adv 3 x.1).any fun n => prod n = none ∧ role n = x.2 + 3
end TowerProofs.PadCensus
