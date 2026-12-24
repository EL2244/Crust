import LinkProofs.BasicGadgets
/-! Adders, paths. -/
namespace PrimeDesign.CircuitLink
variable {X : Ctx} {y : Tab} {E : Env} {C : Ev → Prop}
theorem adder_ok (o : X.Ok y) {a b} : Sp (adder X a b) fun i => Adds y i ∧ y (i + 188) = ev y a ∧ y (i + 189) = ev y b :=
  Sp.any.mono fun i ⟨q, _, h⟩ => by
    split at h
    · rename_i e; cases h
      exact ⟨(o.blk q e.1.1 e.1.2.1).2 e.1.2.2, by rw [← ev_col (y := y), ← o.m, e.2.1, o.m], by rw [← ev_col (y := y), ← o.m, e.2.2, o.m]⟩
    · cases h
theorem band_ok (o : X.Ok y) {a b} : Sp (band X a b) fun r => ev y r = ev y a &&& ev y b :=
  (adder_ok o).bind fun i h => Sp.pure (by rw [ev_col, h.1.2.2, h.2.1, h.2.2])
theorem alu_ok (o : X.Ok y) {a b c} (hc : Bit (ev y c)) : Sp (alu X a b c) fun r => Bit (ev y r.2) ∧
    (ev y r.1).toNat + 2 ^ 64 * (ev y r.2).toNat = (ev y a).toNat + (ev y b).toNat + (ev y c).toNat :=
  (adder_ok o).bind fun i h => Sp.chk.bind fun _ hb => Sp.pure (by
    have b1 := bit_ok o hb
    refine ⟨b1, ?_⟩
    have e := h.1.2.1
    rw [h.2.1, h.2.2] at e
    simp only [ev_add, ev_scl, ev_col] at b1 ⊢
    rw [← BitVec.xor_assoc]
    generalize y (i + 191) = t at *
    have k : t = (t ^^^ kmul 2 (ev y c)) ^^^ kmul 2 (ev y c) := by rw [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]
    have k0 : kmul 2 0 = 0 := by decide +kernel
    have k1 : kmul 2 1 = 2 := by decide +kernel
    rcases b1 with b1 | b1 <;> rw [b1] at k ⊢ <;> rcases hc with hc | hc <;> rw [hc] at k ⊢ <;> simp only [k0, k1] at k <;> subst k <;> exact e)
theorem bit0 : Bit (ev y []) := .inl rfl
theorem plus_ok (o : X.Ok y) {a b} : Sp (plus X a b) fun r => ev y r = ev y a + ev y b :=
  (alu_ok o bit0).bind fun r h => Sp.pure (BitVec.eq_of_toNat_eq (by
    have := h.2; have := (ev y r.1).isLt; rw [BitVec.toNat_add]; simp only [ev_nil] at *
    have e : (0 : K).toNat = 0 := rfl
    omega))
theorem not_nat (b : K) : (b ^^^ (-1)).toNat = 2 ^ 64 - 1 - b.toNat := by
  rw [show (-1 : K) = BitVec.allOnes 64 from rfl, BitVec.xor_allOnes, BitVec.toNat_not]
theorem minus_ok (o : X.Ok y) {a b} : Sp (minus X a b) fun r => ev y r = ev y a - ev y b :=
  (alu_ok o (.inr (ev_k o 1))).bind fun r h => Sp.pure (BitVec.eq_of_toNat_eq (by
    have := h.2; have := (ev y r.1).isLt; have := (ev y b).isLt; rw [BitVec.toNat_sub]; simp only [ev_add, ev_k o, not_nat] at *
    have e : (1 : K).toNat = 1 := rfl
    omega))
theorem le_ok (o : X.Ok y) {a b} : Sp (le X a b) fun _ => (ev y a).toNat ≤ (ev y b).toNat :=
  (alu_ok o (.inr (ev_k o 1))).bind fun r h => (eq1_ok o).mono fun _ e => by
    have := h.2; have := (ev y a).isLt; rw [e] at *; simp only [ev_add, ev_k o, not_nat] at *
    have e : (1 : K).toNat = 1 := rfl
    omega
/-- The top of a climb. -/
def topOf (y : Tab) (x : W) (l : List (Form × Dv × Dv × Dv)) : W := l.foldl (fun _ p => p.2.2.2.val y) x
/-- A climb extends a path whose place has the side bits. -/
theorem path_of (w : Wd X y E C) {t : Tag} (ht : ∀ a b, frame (t, [a, b]) = some [swap a, swap b]) {x0 : W} {i : Nat} : ∀ {l x r}, Path X y t x l →
    Ok E C (path t x0 i r) (swap x) → (∀ j p, l[j]? = some p → (i.testBit (r.length + j) = true ↔ ev y p.1 = 1)) →
    ∃ s, s.length = r.length + l.length ∧ Ok E C (path t x0 i s) (swap (topOf y x l))
  | [], _, r, _, h, _ => ⟨r, rfl, h⟩
  | p :: l, x, r, ⟨h1, h2, h3⟩, h, hb => by
    have c := h2.hs (m := [swap (p.2.1.val y), swap (p.2.2.1.val y)]) w (by rw [ht, swap_swap, swap_swap])
    have b0 : i.testBit r.length = true ↔ _ := hb 0 p rfl
    have : ∃ s, Ok E C (path t x0 i (s :: r)) (swap (p.2.2.2.val y)) := by
      rcases h1 with ⟨e, rfl⟩ | ⟨e, rfl⟩
      · refine ⟨swap (p.2.2.1.val y), ok_bind.mpr ⟨_, h, ?_⟩⟩
        rw [if_neg fun k => by rw [e] at b0; exact absurd (b0.mp k) (by decide)]; exact ok_h.mpr c
      · refine ⟨swap (p.2.1.val y), ok_bind.mpr ⟨_, h, ?_⟩⟩
        rw [if_pos (b0.mpr e)]; exact ok_h.mpr c
    obtain ⟨s, hs⟩ := this
    obtain ⟨s', e, k⟩ := path_of w ht h3 hs fun j q hq => by
      rw [List.length_cons, show r.length + 1 + j = r.length + (j + 1) by omega]; exact hb (j + 1) q hq
    exact ⟨s', by rw [e]; simp; omega, k⟩
theorem Path.bit {t} : ∀ {l x}, Path X y t x l → ∀ p ∈ l, Bit (ev y p.1)
  | _ :: _, _, ⟨h1, _, h3⟩, q, hq => by
    rcases List.mem_cons.mp hq with rfl | hq
    · exact h1.imp (·.1) (·.1)
    · exact h3.bit q hq
theorem Path.take {t} : ∀ {l x} (n : Nat), Path X y t x l → Path X y t x (l.take n)
  | [], _, _, _ => by rw [List.take_nil]; trivial
  | _ :: _, _, 0, _ => trivial
  | _ :: _, _, n + 1, ⟨h1, h2, h3⟩ => ⟨h1, h2, h3.take n⟩
/-- Some place has the given bits. -/
theorem place_ex (P : Nat → Prop) : ∀ n, ∃ i : Nat, ∀ j < n, (i.testBit j = true ↔ P j)
  | 0 => ⟨0, nofun⟩
  | n + 1 => by
    obtain ⟨i, h⟩ := place_ex (fun j => P (j + 1)) n
    by_cases p : P 0
    · refine ⟨2 * i + 1, fun j hj => ?_⟩
      cases j with
      | zero => simp [p, Nat.testBit_zero]
      | succ j => rw [Nat.testBit_succ, show (2 * i + 1) / 2 = i by omega]; exact h j (by omega)
    · refine ⟨2 * i, fun j hj => ?_⟩
      cases j with
      | zero => simp [p, Nat.testBit_zero]
      | succ j => rw [Nat.testBit_succ, show 2 * i / 2 = i by omega]; exact h j (by omega)
/-- A climb is a path at some place. -/
theorem path_any (w : Wd X y E C) {t : Tag} (ht : ∀ a b, frame (t, [a, b]) = some [swap a, swap b]) {l x} (h : Path X y t x l) :
    ∃ i s, s.length = l.length ∧ Ok E C (path t (swap x) i s) (swap (topOf y x l)) := by
  obtain ⟨i, hi⟩ := place_ex (fun j => ∃ p, l[j]? = some p ∧ ev y p.1 = 1) l.length
  obtain ⟨s, e, k⟩ := path_of w ht (x0 := swap x) (i := i) (r := []) h (ok_pure.mpr rfl) fun j p hp => by
    rw [List.length_nil, Nat.zero_add, hi j (List.getElem?_eq_some_iff.mp hp).1]
    exact ⟨fun ⟨q, h1, h2⟩ => by cases hp.symm.trans h1; exact h2, fun h => ⟨p, hp, h⟩⟩
  exact ⟨i, s, by simpa using e, k⟩
theorem val_intA (a : Form) : (int a).val y = num (ev y a).toNat := val_int a
end PrimeDesign.CircuitLink
