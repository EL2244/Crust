import RecursiveNode.WordTruth
/-! The converse on values: members at clear, distinct places pass the head, in any order and over any number of steps. -/
set_option linter.unusedSectionVars false
namespace LedgerRules.RecursiveRows.RecursiveSoundness
open LedgerRules.ChainCircuits LedgerRules.Safe List
variable {W : Type} [DecidableEq W] {o : Ops W} {v : CompiledCircuits.Vars W U Bool} {d g : Nat} {k : W4}
variable (v d) in
def plc (a : Nat) : Nat := ofBits ((pth v (a + 3) d).map (·.1))
variable (o v d) in
def Climbs (a : Nat) : Prop := (val o).climb DomainTagNumber.kn (o.H DomainTagNumber.kl [v.w (a + 2), v.w a]) (pth v (a + 3) d) = v.w 1
theorem link_full {j a n m} (l : m.length = 2 ^ d) (h : v.b a → Climbs o v d a ∧ 1 ≤ n.toNat ∧ m.getD (plc v d a) false = false) : let y := linkU (val o) v d j a n m
    (∀ c ∈ y.1, c.2.ok = true) ∧ y.2.2.length = 2 ^ d ∧ y.2.1.toNat + (v.b a).toNat = n.toNat ∧ ∀ i, y.2.2.getD i false = true → m.getD i false = true ∨ v.b a ∧ i = plc v d a := by
  simp only [linkU, forall_mem_cons, forall_mem_map, Chk.ok, plc] at h ⊢
  have e : ((pth v (a + 3) d).map (·.1)).length = d := by simp [pth]
  have gz : ∀ j, ((hot (val o) (v.b a) ((pth v (a + 3) d).map (·.1))).zip m)[j]? = if j < 2 ^ d then some (v.b a && j == ofBits ((pth v (a + 3) d).map (·.1)), m.getD j false) else none := fun j => by
    rw [List.zip, List.getElem?_zipWith]; cases v.b a <;> simp only [hot_no, hot_get, e] <;> by_cases c : j < 2 ^ d <;> simp [c, l]
  generalize (hot ..).zip m = y at gz; generalize ofBits _ = i at h gz
  have p := Nat.two_pow_pos d
  refine ⟨⟨?_, ?_, fun x u => ?_⟩, ?_, ?_, fun j u => ?_⟩
  · cases b : v.b a; rfl; exact beq_iff_eq.2 (h b).1
  · cases b : v.b a; rfl; have := (h b).2.1; simp [val, Alg.le, ← UInt64.toNat_inj]; omega
  · obtain ⟨j, u⟩ := getElem?_of_mem u; rw [gz] at u; split at u <;> cases u
    cases b : v.b a; rfl; by_cases c : j = i <;> simp [c, val]; simpa using (h b).2.2
  · rw [length_map]; exact Nat.le_antisymm (List.getElem?_eq_none_iff.1 ((gz _).trans (ite_eq_right (Nat.lt_irrefl _)))) (by have := (List.getElem?_eq_some_iff.1 ((gz (2 ^ d - 1)).trans (ite_eq_left (by omega)))).1; omega)
  · cases b : v.b a; · simp [val, ofBits]
    show (n - 1).toNat + 1 = _; have := (h b).2.1; rw [UInt64.toNat_sub_of_le n 1 (UInt64.le_iff_toNat_le.2 this)]; simp; omega
  · rw [getD, getElem?_map, gz] at u; split at u <;> simpa [val] using u
/-- r = links still to come -/
theorem pay_full {r} : ∀ l n m, m.length = 2 ^ d → (((l ++ r).filter v.b).map (plc v d)).Nodup → ((l ++ r).filter v.b).length ≤ n.toNat → (∀ a ∈ l ++ r, v.b a → Climbs o v d a ∧ m.getD (plc v d a) false = false) →
    let y := payU (val o) v d l n m; (∀ c ∈ y.1, c.2.ok = true) ∧ y.2.2.length = 2 ^ d ∧ y.2.1.toNat + (l.filter v.b).length = n.toNat ∧ (∀ a ∈ r, v.b a → y.2.2.getD (plc v d a) false = false) ∧
      ∀ i, y.2.2.getD i false = true → m.getD i false = true ∨ i ∈ (l.filter v.b).map (plc v d)
  | [], _, _, l, _, _, h => ⟨nofun, l, rfl, fun a m b => (h a m b).2, fun _ => .inl⟩
  | a :: l, n, m, e, u, c, h => by
    have ⟨h0, h⟩ := forall_mem_cons.1 h; rw [cons_append, filter_cons] at u c
    obtain ⟨x1, x2, x3, x4⟩ := link_full (o := o) (j := 22) (n := n) e fun b => ⟨(h0 b).1, by simp only [b, ite_true, length_cons] at c; omega, (h0 b).2⟩
    obtain ⟨y1, y2, y3, y4, y5⟩ := pay_full l (linkU (val o) v d 22 a n m).2.1 _ x2 (by split at u; exact (nodup_cons.1 u).2; exact u) (by revert x3 c; cases v.b a <;> simp <;> omega) fun z q b => ⟨(h z q b).1, Bool.eq_false_iff.2 fun w => (x4 _ w).elim
      (Bool.eq_false_iff.1 (h z q b).2) fun w => by rw [ite_eq_left w.1] at u; exact (nodup_cons.1 u).1 (w.2 ▸ mem_map_of_mem (mem_filter.2 ⟨q, b⟩))⟩
    exact ⟨forall_mem_append.2 ⟨x1, y1⟩, y2, by rw [filter_cons]; revert x3 y3; simp only [payU]; cases v.b a <;> simp <;> omega, y4,
      fun i w => (y5 i w).elim (fun w => (x4 _ w).imp_right fun ⟨b, w⟩ => w ▸ mem_map_of_mem (mem_filter.2 ⟨.head _, b⟩)) fun w => .inr (map_subset _ (filter_subset _ (subset_cons_self ..)) w)⟩
/-- FULL. n = the need at the start of the step, s = the active links; what is left after the paid links goes into the next ok word -/
theorem head_full {x} : let n := if v.b 0 then (v.n 0).toNat else max (v.n 2).toNat 1; let s := (psU d (g + 1)).filter v.b
    (v.b 0 → x = okU (val o) v d (v.n 0) (v.n 1)) → (val o).bits (mkU v d) = (if v.b 0 then v.n 1 else 0) → v.w 3 = chU (val o) v (zero o) (psU d g) → (v.b (lkU d g) → v.w 4 = uU (val o) v (lkU d g)) → (v.b 2 → x = finU (val o) v d k) →
    (s.map (plc v d)).Nodup → s.length ≤ n → (v.b 3 → s.length = n) → (∀ a ∈ s, Climbs o v d a ∧ (mkU v d).getD (plc v d a) false = false) →
    (∀ c ∈ headU (val o) v d g k x, c.2.ok = true) ∧ let y := (runU (val o) v d g).2; y.1.toNat + ((psU d g).filter v.b).length = n ∧ y.2.length = 2 ^ d ∧
      ∀ i, y.2.getD i false = true → (mkU v d).getD i false = true ∨ i ∈ ((psU d g).filter v.b).map (plc v d) := by
  intro n s a1 a2 a3 a4 a5 u l c h
  have e : ((val o).selN (v.b 0) (v.n 0) ((val o).selN ((val o).lt (v.n 2) ((val o).cN 1)) ((val o).cN 1) (v.n 2))).toNat = n := by
    simp only [n, val, decide_eq_true_eq, UInt64.lt_iff_toNat_lt]; split; rfl; split <;> simp at * <;> omega
  have p : psU d (g + 1) = psU d g ++ [lkU d g] := by simp [psU, range_succ]
  simp only [s, p, mem_filter, and_imp] at u l c h
  obtain ⟨y1, y2, y3, y4, y5⟩ := pay_full (o := o) _ _ _ (by simp [mkU]) u (e ▸ l) h
  rw [e] at y3; rw [filter_append, length_append, filter_singleton] at l c
  obtain ⟨x1, -, x3, -⟩ := link_full (o := o) (j := 30) (n := (runU (val o) v d g).2.1) y2 fun b => ⟨(h _ (by simp) b).1, by simp only [b, cond_true, length_singleton] at l; unfold runU; omega, y4 _ (.head _) b⟩
  refine ⟨?_, y3, y2, y5⟩
  simp only [headU, forall_mem_cons, forall_mem_append, Chk.ok, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq, ← Bool.not_eq_true, ← Decidable.imp_iff_not_or]
  exact ⟨a1, fun _ => a2.symm, fun _ => a3, a4, fun b => UInt64.toNat_inj.1 (by have := c b; revert x3 this; unfold runU; cases v.b (lkU d g) <;> simp [val] at y3 ⊢ <;> omega), a5, y1, x1⟩
end LedgerRules.RecursiveRows.RecursiveSoundness
#print axioms LedgerRules.RecursiveRows.RecursiveSoundness.head_full
