import TowerProofs.MaskedSideConditions
set_option synthInstance.maxSize 4000
namespace TowerProofs.ReferenceVerifier.MaskedSides
variable (f : Fmt) (P : SlotProgramsModel.Prog) (po : Nat) (lw : Nat → Nat) (lp : Nat → Nat → Nat) (ui : List Nat → Nat) (rl : List (Nat × Nat × Nat)) (row : Nat → Nat → Nat)
/-- as sides, without seal -/
def sides0 : List Bool := let a := (Mk.run ⟨f, false, po, #[], #[]⟩ (#[], 0, []) 0).1
  let b := (Mk.run ⟨f, false, po, (eqt (a.1.1.drop (f.sp - 11)) a.2.1.size).toArray, (eql (sl a.1.2 7 8) a.2.2.1).toArray⟩ (#[], 0, []) 0).1.1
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
