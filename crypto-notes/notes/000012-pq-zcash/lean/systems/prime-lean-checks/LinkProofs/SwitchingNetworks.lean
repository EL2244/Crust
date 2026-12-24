import LinkProofs.FramesHeaders
import Proofs.TreeGrowth
/-! Switching networks permute. -/
namespace PrimeDesign.CircuitLink
variable {X : Ctx} {y : Tab} {lim : Nat}
def vs (y : Tab) (l : List (Dv × Nat)) : List W := l.map (·.1.val y)
theorem vs_cons (a l) : vs y (a :: l) = a.1.val y :: vs y l := rfl
theorem nf_val (o : X.Ok y) (x : Dv) (b) : (x.nf X b).val y = x.val y := val_nf o x b
theorem switch_ok (o : X.Ok y) {a b : Dv} : Sp (gate X (a.add b)) fun g => [(a.add g.2).val y, (b.add g.2).val y].Perm [a.val y, b.val y] := (gate_ok o).mono fun g h => by
  rw [val_add, val_add]
  rcases h with ⟨_, e⟩ | ⟨_, e⟩ <;> rw [e]
  · rw [xz, xz]
  · rw [val_add, ← BitVec.xor_assoc, xs, zx, BitVec.xor_comm (a.val y), ← BitVec.xor_assoc, xs, zx]; exact .swap ..
theorem layer_ok (o : X.Ok y) : ∀ {m l f}, Sp (layer X lim f m l) fun r => (vs y r.1 ++ vs y r.2).Perm (vs y l) := fun {m l f} => by
  fun_induction layer X lim f m l with
  | case1 f m a b l ih =>
    refine (switch_ok o).bind fun g h => ih.bind fun r hr => Sp.pure ?_
    have k : ∀ p q : W, [p, q].Perm [a.1.val y, b.1.val y] → (p :: vs y r.1 ++ q :: vs y r.2).Perm (a.1.val y :: b.1.val y :: vs y l) := fun p q e =>
      (List.perm_middle.cons p).trans (e.append hr)
    simp only [vs_cons, nf_val o]
    split
    · exact k _ _ h
    · exact k _ _ ((List.Perm.swap ..).trans h)
  | case2 => exact Sp.pure (by rw [vs, vs, ← List.map_append, List.take_append_drop]; rfl)
theorem waks_ok (o : X.Ok y) : ∀ {k a b}, Sp (waks X lim k a b) fun _ => (vs y a).Perm (vs y b) := fun {k a b} => by
  fun_induction waks X lim k a b with
  | case1 => exact Sp.pure .nil
  | case2 => exact (eqd_ok o).mono fun _ e => by rw [vs_cons, vs_cons, e]
  | case3 => exact (switch_ok o).bind fun g h => (eqd_ok o).bind fun _ e1 => (eqd_ok o).mono fun _ e2 => by rw [e1, e2] at h; exact h.symm
  | case4 k a b _ _ _ ih1 ih2 =>
    exact (layer_ok o).bind fun s hs => (layer_ok o).bind fun t ht => (ih1 s t).once.bind fun _ e1 => (ih2 s t).once.mono fun _ e2 => hs.symm.trans ((e1.append e2).trans ht)
  | case5 => exact Sp.chk.mono fun _ h => by cases h
theorem vs_pad (a : List Dv) (n : Nat) : nz ((vs y (a.map (·, 1) ++ .replicate n (d0, 0))).map swap) = nz (a.map (·.w y)) := by
  rw [vs, List.map_append, List.map_append, nz_append, List.map_replicate, List.map_replicate, val_d0, swap_zero, List.map_map, List.map_map]
  exact (congrArg _ (by simp [nz])).trans (List.append_nil _)
theorem netG_ok (o : X.Ok y) {a b} : Sp (netG X a b) fun _ => (nz (a.map (·.w y))).Perm (nz (b.map (·.w y))) := (waks_ok o).mono fun _ h => by
  rw [← vs_pad, ← vs_pad b]; exact (h.map swap).filter _
theorem waksK_ok (o : X.Ok y) : ∀ {k a b}, Sp (waksK X lim k a b) fun _ => (vs y a).Perm (vs y b)
  | 0, _, _ => waks_ok o
  | _ + 1, _, _ => (layer_ok o).bind fun _ hs => (layer_ok o).bind fun _ ht => (waksK_ok o).bind fun _ e1 => (waksK_ok o).mono fun _ e2 => hs.symm.trans ((e1.append e2).trans ht)
theorem netK_ok (o : X.Ok y) {lv a b} : Sp (netK X lv a b) fun _ => (nz (a.map (·.w y))).Perm (nz (b.map (·.w y))) := (waksK_ok o).mono fun _ h => by
  have e : ∀ (a : List Dv) n, vs y ((a ++ List.replicate n d0).map (·, 1)) = vs y (a.map (·, 1) ++ .replicate n (d0, 0)) := fun a n => by simp [vs]
  rw [e, e] at h; rw [← vs_pad, ← vs_pad b]; exact (h.map swap).filter _
end PrimeDesign.CircuitLink
