import TowerProofs.MaskedVerifierSpec
import TowerProofs.SideConditions
/-! Decidable side conditions of the masked format: the pads are read off the reference's first pass. -/
set_option synthInstance.maxSize 4000
namespace TowerProofs.ReferenceVerifier.MaskedSides
abbrev PS := List (List Nat × Bool) × Nat × Nat × List (Nat × Nat × Nat)
section
variable (lw : Nat → Nat) (lp : Nat → Nat → Nat) (ui : List Nat → Nat) (po k2 nf N tot : Nat)
def simI (pre : List Nat) : List Nat → Nat → PS → Option PS
  | [], _, s => some s
  | x :: l, u, s => match s.1.lookup (pre ++ [x]) with
    | some b => if b ∧ l ≠ [] then simI (pre ++ [x]) l (ui (pre ++ [x])) s else none
    | none => if lp (k2 + u) (k2 + x) = po + s.2.1 ∧ x < nf ∧ s.2.1 < N then (if l = [] then some ((pre ++ [x], false) :: s.1, s.2.1 + 1, s.2.2) else
      if ui (pre ++ [x]) = s.2.2.1 ∧ lw (k2 + s.2.2.1) = po + (s.2.1 + 1) ∧ s.2.1 + 1 < N ∧ s.2.2.1 < tot ∧ s.2.2.2.head? = some (s.2.2.1, u, x) then
        simI (pre ++ [x]) l s.2.2.1 ((pre ++ [x], true) :: s.1, s.2.1 + 2, s.2.2.1 + 1, s.2.2.2.tail) else none) else none
def simG : List (List Nat) → PS → Option PS
  | [], s => some s
  | (x :: l) :: r, s => if x < nf then (simI lw lp ui po k2 nf N tot [x] l x s).bind (simG r) else none
  | _, _ => none
/-- ok i j for each product of the chain; inner products are re-padded by a listed triple -/
def walk (ok : Nat → Nat → Bool) (rl : List (Nat × Nat × Nat)) (pre : List Nat) : Nat → List Nat → Bool
  | _, [] => true
  | i, x :: l => ok i x && (l = [] || (ui (pre ++ [x]), i, x) ∈ rl) && walk ok rl (pre ++ [x]) (ui (pre ++ [x])) l
end
def ks (t : List (Option Nat)) : List Nat := [0, 2, 5, 1, 3, 4, 6, 7].filterMap (t.getD · none)
def vs (l : LV) : List Nat := l.map fun | .var i => i | _ => 0
def isV (l : LV) : Bool := l.all fun | .var _ => true | _ => false
variable (f : Fmt) (P : SlotProgramsModel.Prog) (po : Nat) (lw : Nat → Nat) (lp : Nat → Nat → Nat) (ui : List Nat → Nat) (rl : List (Nat × Nat × Nat)) (row : Nat → Nat → Nat)
def leaf (i j : Nat) : Bool := let F := fun (a : Array Nat) s => P.form.getD (a.getD s 0) []; let q := row i j
  lw i < 2 ^ f.sp ∧ lw j < 2 ^ f.sp ∧ lp i j < 2 ^ f.sp ∧ P.cls.getD 0 0 ≤ q ∧ q < P.ns ∧ F P.sc q = F P.sx (lp i j) ∧ (F P.sa q = F P.sx (lw i) ∧ F P.sb q = F P.sx (lw j) ∨ F P.sa q = F P.sx (lw j) ∧ F P.sb q = F P.sx (lw i))
def kl (l : Nat) : Nat := (3 - l) * (2 * (9 + (lg f.neu + f.gg)) + 57) + if l < 3 then 4 else 0
def bl (l : Nat) : Nat := (if l = 0 then 0 else 28) + 2 * if l % 3 = 0 then 2 else 0
def sides : List Bool := let a := (Mk.run ⟨f, true, po, #[], #[]⟩ (#[], 0, []) 0).1
  let b := (Mk.run ⟨f, true, po, (eqt (a.1.1.drop (f.sp - 11)) a.2.1.size).toArray, (eql (sl a.1.2 7 8) a.2.2.1).toArray⟩ (#[], 0, []) 0).1.1
  let N := a.2.1.size; let w := 2 * (9 + lg f.neu + 13); let sb := fun l => kl f l + (3 - l); let o := ([2, 1, 0, 5, 4, 3, 7, 6].map f.gb).sum; let nf := f.fac.length; let k1 := kl f 0 + 2 * (9 + (lg f.neu + f.gg)) + 33
  [isV a.1.1 && isV a.1.2 && isV b.1 && isV b.2 && vs b.1 = vs a.1.1 && vs b.2 = vs a.1.2,
  decide (a.1.1.length = f.sp ∧ a.1.2.length = f.LN + 16 ∧ N ≤ 2048 ∧ a.2.2.1 ≤ 256 ∧ 68 + 3 * f.sp + 2 * lg f.nu ≤ a.2.2.1 ∧ f.nm ≤ f.ns),
  (List.range 4).all fun l => decide ((∀ i < w + 3, lw (kl f l + i) = po + (sb l + i)) ∧ lp (kl f l + w + 0) (kl f l + w + 1) = po + (sb l + w + 3) ∧
    (∀ i < bl l, lw (kl f l + w + 3 + i) = po + (sb l + w + 4 + i)) ∧ sb l + w + 4 + bl l ≤ N ∧ (l ≠ 0 → sb (l - 1) = sb l + w + 4 + bl l)),
  decide ((∀ i < 1 + 2 * o + (nf + 2), lw (k1 + i) = po + (sb 0 + w + 8 + i)) ∧ sb 0 + w + 8 + (1 + 2 * o + (nf + 2)) ≤ N),
  ((simG lw lp ui po (k1 + 1 + 2 * o) nf N (nf + 2 + rl.length) (((f.clm.map (·.2)).eraseDups.mergeSort fun a b => Fmt.key a ≤ Fmt.key b).map ks) ([], sb 0 + w + 8 + (1 + 2 * o + (nf + 2)), nf + 2, rl)).map (·.2.2)) = some (nf + 2 + rl.length, []),
  decide (f.gg = 0 ∧ f.pl = true ∧ 4 * f.C + f.H + 4 ≤ f.nU ∧ f.nU ≤ 2 ^ (f.LN + 1) ∧ po % 2048 = 0 ∧ po + 2048 ≤ 2 ^ f.sp ∧ lg (rl.length + 12) ≤ 8 ∧ 0 < nf),
  (List.range 4).all fun l => leaf f P lw lp row (kl f l + w) (kl f l + w + 1),
  f.clm.all fun q => walk ui (fun i j => leaf f P lw lp row (k1 + 1 + 2 * o + i) (k1 + 1 + 2 * o + j)) rl ((ks q.2).take 1) ((ks q.2).headD 0) (ks q.2).tail]
end TowerProofs.ReferenceVerifier.MaskedSides
