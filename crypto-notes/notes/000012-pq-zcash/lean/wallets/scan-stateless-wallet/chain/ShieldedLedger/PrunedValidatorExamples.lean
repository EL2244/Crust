import ShieldedLedger.PrunedValidator
/-! Sanity instance and negative examples for the pruned validator (small parameters; all by kernel evaluation). -/
namespace ShieldedLedgerModel.PrunedSetExamples
open Tm (z H)

/-- Atom k read as 4 octal digits; other terms read as 0. -/
def dg : Dig := fun x i => match x with
  | .a k => Fin.ofNat 8 (k / 8 ^ (3 - i))
  | _ => 0
def P0 : Params := { dig := dg, c := 1, g := 2, G := 4, K := 4, fin := 1, finMid := 2, big := 4, small := 2 }
example : P0.ok := by simp [Params.ok, P0]
example : ({ dig := dg } : Params).ok := by simp [Params.ok]   -- the parameter constants

def sibOf (i : Nat) (d : Fin 8) (c : Fin 8 → Tm) : Sib :=
  let A := H (.qp 0 i) (c 0 ∥ c 1 ∥ c 2)
  let B := H (.qp 1 i) (c 3 ∥ c 4 ∥ c 5)
  let C := H (.qp 2 i) (c 6 ∥ c 7 ∥ z)
  match d.val with
  | 0 => ⟨c 1, c 2, B, C⟩ | 1 => ⟨c 0, c 2, B, C⟩ | 2 => ⟨c 0, c 1, B, C⟩
  | 3 => ⟨c 4, c 5, A, C⟩ | 4 => ⟨c 3, c 5, A, C⟩ | 5 => ⟨c 3, c 4, A, C⟩
  | 6 => ⟨c 7, z, A, B⟩ | _ => ⟨c 6, z, A, B⟩
/-- The honest path of nf under R(L). -/
def mk : Nat → Nat → List Tm → Tm → Path
  | 0, _, L, _ => ⟨[], L.getD 0 z, L.getD 1 z, L.getD 2 z⟩
  | f+1, i, L, nf =>
    if L.length ≤ 3 then ⟨[], L.getD 0 z, L.getD 1 z, L.getD 2 z⟩ else
    let p := mk f (i+1) (sub dg i (dg nf i) L) nf
    { p with sibs := sibOf i (dg nf i) (fun j => build dg f (i+1) (sub dg i j L)) :: p.sibs }
def R (L : List Tm) : Tm := build dg 3 1 L
def ws (L : List Tm) : List Tm → List (Path × Nat)
  | [] => []
  | k :: ks => (mk 3 1 L k, 3) :: ws (L ++ [k]) ks
def item (L ks : List Tm) : Item := ⟨[0], ks.length, R (L ++ ks), ks, ws L ks⟩
def fz (k : Tm) (h : Nat := 0) : Op := .file k ⟨h, Zr, .isZ⟩
def fr (L : List Tm) (k : Tm) (h : Nat) : Op := .file k ⟨h, R L, .raw (mk 3 1 L k)⟩
def fn (L : List Tm) (k : Tm) (h : Nat) : Op := .file k ⟨h, R L, .node (R L) (mk 3 1 L k)⟩
def skip : Op := .fin []
-- shard 0; k1..k4 share digit 1 (a split over two levels); k7 is in shard 1
def k1 := Tm.a 0o0110
def k2 := Tm.a 0o0121
def k3 := Tm.a 0o0172
def k4 := Tm.a 0o0113
def k5 := Tm.a 0o0114
def k6 := Tm.a 0o0600
def k7 := Tm.a 0o1110
def k8 := Tm.a 0o0115
def L4 := [k1, k2, k3, k4]
def acc (P : Params) (ops : List Op) : Bool := (qtRun P QS.init ops).isSome
/-- A double filing is accepted. -/
def Dup (P : Params) (ops : List Op) : Prop := acc P ops = true ∧ ¬ (filedBy ops).Nodup
instance : Decidable (Dup P ops) := inferInstanceAs (Decidable (_ ∧ _))

def four : List Op := [skip, fz k1, fz k2, fz k3, fz k4]                 -- filed in block 1, anchor 0
def pre : List Op := four ++ [fz k7, skip, .fin [item [] L4]]            -- item in block 2, now t = 3
def old : List Op := pre ++ [skip, skip]                                 -- t = 5: anchor 0 dead, window pruned
def good : List Op := pre ++ [fz k5, skip, skip, fr L4 k6 2, fn L4 k8 4, fr L4 (.a 0o0700) 4, skip, skip,
  .fin [item L4 [k5, k6]], fn L4 (.a 0o0117) 6, skip, fn (L4 ++ [k5, k6]) (.a 0o0116) 8]
theorem sane : acc P0 good = true := by decide +kernel
theorem sane_split : (mk 3 1 L4 k5).sibs.length = 2 := by decide +kernel
theorem sane_pruned : (qtRun P0 QS.init old).map (fun q => ((q.sh [0]).win.length, (q.sh [0]).base, (q.sh [1]).win.length))
    = some (0, 4, 1) := by decide +kernel
theorem sane_refuse : [pre ++ [fz k1], pre ++ [skip, fz k1], old ++ [fz k1], old ++ [fz k1 2], old ++ [fr L4 k1 2],
    old ++ [fz k5], old ++ [fz k7 2], old ++ [fr L4 k5 3], four ++ [.fin [item [] L4]],
    four ++ [skip, .fin [item [] [k1, k2]]]].all (fun o => !acc P0 o) = true := by decide +kernel
theorem sane_items_off : acc { P0 with on := false } pre = false := by decide +kernel

/-- K = G - 1 (window cut one block too early): the bound G ≤ K is sharp. -/
theorem neg_K : Dup { P0 with K := 3 } (pre ++ [skip, fz k1]) := by decide +kernel
theorem neg_fresh : Dup { P0 with rFresh := false } [skip, fz k1, fz k1] := by decide +kernel
/-- Zero key: X(Z, 0) fails, so the shard stalls for ever; -/
theorem neg_zero_stall (w : List (Path × Nat)) (ks) : uRun true dg 1 Zr (z :: ks) w = none := by
  match w with
  | [] => rfl
  | w :: _ =>
    have : xCheck dg 1 Zr z w.1 = false := by
      obtain ⟨⟨s, a, b, c⟩, _⟩ := w
      cases s <;> simp [xCheck, xCheckD, climb, up, Zr, leafOf, leaf3, leafD] <;> grind
    simp [uRun, uStep, this]
theorem neg_zero_filed : acc { P0 with rNz := false } [skip, fz z] = true := by decide +kernel
/-- and R itself does not bind the list. -/
theorem neg_zero_root : Canon dg 1 [z] Zr ∧ Canon dg 1 [] Zr := ⟨.leaf 1 [z] (by decide), .leaf 1 [] (by decide)⟩
/-- An update without the X check: the second insertion starts from an empty leaf and forgets k1. -/
theorem neg_uncheckedX : Dup { P0 with rUx := false }
    (four ++ [skip, skip, .fin [⟨[0], 2, R [k2], [k1, k2], [(mk 3 1 [] k1, 0), (mk 3 1 [] k2, 0)]⟩], skip, skip, skip,
     fr [k2] k1 4]) := by decide +kernel
/-- kd not recomputed from the window: other keys are inserted. -/
theorem neg_kd : Dup { P0 with rKd := false }
    (four ++ [skip, skip, .fin [item [] [k5, k6]], skip, skip, skip, fr [k5, k6] k1 4]) := by decide +kernel
/-- The cleared-leaf clause without e_j = 1, or with another root in d'. -/
theorem neg_cl0 : Dup { P0 with rCl := false } (old ++ [.file k1 ⟨2, R L4, .node z ⟨[], z, z, z⟩⟩]) := by decide +kernel
theorem neg_clZ : Dup { P0 with rCl := false } (old ++ [.file k1 ⟨2, R L4, .node Zr ⟨[], z, z, z⟩⟩]) := by decide +kernel
/-- Leaf tag equal to the top-node tag: a node poses as a leaf and X holds for every member. -/
theorem neg_tag (dig i c nf) (h : ∀ d x, nf ≠ H (.qp d i) x) :
    ∃ p, xCheckD (.qp 3 i) dig i (node i c) nf p = true :=
  ⟨⟨[], _, _, _⟩, decide_eq_true ⟨rfl, (h _ _).symm, (h _ _).symm, (h _ _).symm⟩⟩
/-- Without separation R does not exist within the budget (4 keys with equal digits). -/
theorem neg_sep : fits dg 3 1 [.n 1, .n 2, .n 3, .n 4] = false := by decide +kernel

end ShieldedLedgerModel.PrunedSetExamples
