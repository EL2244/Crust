import Verifier.ProofLayers.RandomOracleChain
/-! The entry point check runs fin, and fin under one function for G is fin H under G_0 when that function is H off part 0 and G_0 on it. -/
set_option linter.deprecated false
namespace TerminalVerifier
/-- the part that a point's tag names -/
def In.part (z : In) : ℕ := z.tag.toNat / 2 ^ 30 % 4
theorem part_tg (y k h j g i cv m) : In.part ⟨tgNode y k h j g i, cv, m⟩ = y % 4 := by
  simp only [In.part, tgNode, Nat.toUInt64_eq, UInt64.toNat_ofNat']; omega
variable {α : Type} {G G' : In → Cell} {top : Bool} (h : ∀ z, (z.part = 0 ↔ top = true) → G z = G' z)
include h
theorem steps_congr (t) {k : St → OP α} : ∀ l (s : St), (s.gl % 4 = 0 ↔ top = true) → (∀ d n, (k { s with st := d, nc := n }).run G = (k { s with st := d, nc := n }).run G') →
    (St.steps t k l s).run G = (St.steps t k l s).run G'
  | [], s, _, e => e s.st s.nc
  | m :: l, s, a, e => by
    rw [St.steps, OP.run, OP.run, h _ (by rwa [part_tg])]; exact steps_congr t l _ a e
theorem scan_congr (s : St) (thr) {k : Option Cell → OP α} (a : s.gl % 4 = 0 ↔ top = true) (e : ∀ o, (k o).run G = (k o).run G') :
    ∀ f n, (St.scan s thr k f n).run G = (St.scan s thr k f n).run G'
  | 0, _ => e _
  | f + 1, n => by
    rw [St.scan, OP.run, OP.run, h _ (by rwa [St.pt, part_tg])]; split
    exacts [e _, scan_congr s thr a e f _]
/-- a program asks only on its side of part 0 -/
theorem op_congr (p : Pg α) : ∀ s : St, s.top = top → (s.gl % 4 = 0 ↔ top = true) → (p.op s).run G = (p.op s).run G' := by
  induction p with (intro s t a; rw [Pg.op])
  | ret => rfl
  | fail => rfl
  | read n k ih => split; exacts [ih _ _ t a, rfl]
  | pre k ih => exact ih _ _ t a
  | part y k ih => split; exacts [ih _ _ t (by rename_i e; rw [← t, ← e]), rfl]
  | start cv m k ih => split; exacts [by rw [OP.run, OP.run, h _ (by rwa [part_tg])]; exact ih _ _ t a, rfl]
  | nam m k ih => exact steps_congr h _ _ _ a fun _ _ => ih _ _ t a
  | abs p k ih => split; exacts [steps_congr h _ _ _ a fun _ _ => ih _ _ t a, rfl]
  | draw _ thr lo n k ih => exact scan_congr h _ _ a (fun | none => rfl | some c => by dsimp only; exact ih c.co _ t a) _ _
  | ask => rename_i ih; rw [OP.run, OP.run, h _ (by rwa [part_tg])]; exact ih _ _ t a
omit h
/-- G_0 on part 0, H elsewhere -/
def join (H G : In → Cell) (z : In) : Cell := if z.part = 0 then G z else H z
theorem hid_join (H G img list table pf) : hid (join H G) img list table pf = hid H img list table pf :=
  op_congr (top := false) (fun z e => if_neg (by simpa using e)) _ _ rfl (by simp)
/-- **One function for all parts.** The run that check makes, with join H G for BLAKE2b, is the run of fin_rom's event. -/
theorem fin_join (H G img list table pf) : (fin (join H G) img list table pf).run (join H G) = (fin H img list table pf).run G := by
  rw [fin, fin, hid_join]; split; · rfl
  split
  exacts [op_congr (top := true) (fun z e => if_pos (by simpa using e)) _ _ rfl (by simp), rfl]
/-- what check accepts, fin accepts -/
theorem check_fin {img pin list table pf} (h : (check img pin list table pf).1 = none) : ∃ x s, (fin real img list table pf).run real = (.ok x, s) := by
  unfold check at h; split at h
  · split at h; · cases h
    split at h
    exacts [⟨_, _, ‹_›⟩, by cases h]
  · cases h
/-! Cells and blocks. A cell collects many outputs of BLAKE2b, and the output's number is written into the tag. -/
/-- the block that gives output j of the point z -/
def In.blk (z : In) (j : ℕ) : W64 := ⟨z.tag ||| ((j % 256) <<< 16 + (j / 256 % 256) <<< 8 + (j / 65536) <<< 4).toUInt64, z.cv.a, z.cv.b, z.cv.c, z.cv.d,
  z.dat.l.a, z.dat.l.b, z.dat.l.c, z.dat.l.d, z.dat.r.a, z.dat.r.b, z.dat.r.c, z.dat.r.d, z.dat.x, z.dat.y, z.dat.z⟩
theorem out_blk (z : In) (j) : z.out j = g2 (z.blk j) := rfl
/-- outputs below 2^20 of a draw (kind 2, height and number 0), and output 0 of a point whose kind is not 2 modulo 16 -/
def In.Reads (z : In) (j : ℕ) : Prop := if z.tag.toNat % 16 = 2 then z.tag.toNat % 2 ^ 24 = 2 ∧ j < 2 ^ 20 else j = 0
theorem blk_tag {z : In} {j} (h : z.Reads j) : (z.blk j).a0.toNat = z.tag.toNat + (j % 256 * 2 ^ 16 + j / 256 % 256 * 2 ^ 8 + j / 65536 * 2 ^ 4) := by
  have := z.tag.toNat_lt
  simp only [In.blk, UInt64.toNat_or, Nat.toUInt64_eq, UInt64.toNat_ofNat', Nat.shiftLeft_eq]
  unfold In.Reads at h; split at h
  · generalize z.tag.toNat = t at *
    have a : ∀ x y, y < 2 ^ 20 → (2 ^ 24 * x + 2) ||| (2 ^ 4 * y) = 2 ^ 24 * x + 2 + 2 ^ 4 * y := fun x y u => by
      rw [Nat.two_pow_add_eq_or_of_lt (by omega) x, Nat.or_assoc, Nat.or_comm 2, ← Nat.two_pow_add_eq_or_of_lt (by omega) y, ← Nat.two_pow_add_eq_or_of_lt (by omega) x,
        ← Nat.two_pow_add_eq_or_of_lt (by omega) x]; omega
    have := a (t / 2 ^ 24) (j % 256 * 2 ^ 12 + j / 256 % 256 * 2 ^ 4 + j / 65536) (by omega)
    rw [Nat.mod_eq_of_lt (by omega), show t = 2 ^ 24 * (t / 2 ^ 24) + 2 by omega]
    convert this using 2 <;> omega
  · simp [h]
/-- These outputs come from distinct blocks. -/
theorem blk_inj {z z' : In} {j j'} (h : z.Reads j) (h' : z'.Reads j') (e : z.blk j = z'.blk j') : z = z' ∧ j = j' := by
  have t := (blk_tag h).symm.trans ((congrArg (·.a0.toNat) e).trans (blk_tag h'))
  have d : ∀ t j, t % 2 ^ 24 = 2 → j < 2 ^ 20 → let w := t + (j % 256 * 2 ^ 16 + j / 256 % 256 * 2 ^ 8 + j / 65536 * 2 ^ 4)
      w % 16 = 2 ∧ t = w / 2 ^ 24 * 2 ^ 24 + 2 ∧ j % 256 = w / 2 ^ 16 % 256 ∧ j / 256 % 256 = w / 2 ^ 8 % 256 ∧ j / 65536 = w / 2 ^ 4 % 16 := fun t j a b => by
    have : j / 65536 < 16 := by omega
    have : j % 256 < 256 := by omega
    have : j / 256 % 256 < 256 := by omega
    generalize j / 65536 = x, j / 256 % 256 = y, j % 256 = z at *
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> omega
  have k : z.tag.toNat = z'.tag.toNat ∧ j = j' := by
    unfold In.Reads at h h'; split at h <;> split at h'
    · have a := d _ _ h.1 h.2; have b := d _ _ h'.1 h'.2
      dsimp only at a b; rw [t] at a
      refine ⟨a.2.1.trans b.2.1.symm, ?_⟩
      have := a.2.2.1.trans b.2.2.1.symm; have := a.2.2.2.1.trans b.2.2.2.1.symm; have := a.2.2.2.2.trans b.2.2.2.2.symm
      clear a b t; omega
    · have a := (d _ _ h.1 h.2).1; subst h'; rw [t] at a; omega
    · have a := (d _ _ h'.1 h'.2).1; subst h; rw [← t] at a; omega
    · subst h h'; exact ⟨by simpa using t, rfl⟩
  obtain ⟨_, ⟨⟩, ⟨⟩, ⟨⟩⟩ := z; obtain ⟨_, ⟨⟩, ⟨⟩, ⟨⟩⟩ := z'
  simp only [In.blk, W64.mk.injEq] at e
  simp only [UInt64.toNat_inj] at k
  simp [e, k]
/-- Every block gives one of them. -/
theorem blk_onto (m : W64) : ∃ z j, In.Reads z j ∧ In.blk z j = m := by
  have k : ∀ t j, let z : In := ⟨t, ⟨m.a1, m.a2, m.a3, m.a4⟩, ⟨m.a5, m.a6, m.a7, m.a8⟩, ⟨m.a9, m.a10, m.a11, m.a12⟩, m.a13, m.a14, m.a15⟩
      z.Reads j → t.toNat + (j % 256 * 2 ^ 16 + j / 256 % 256 * 2 ^ 8 + j / 65536 * 2 ^ 4) = m.a0.toNat → ∃ z j, In.Reads z j ∧ In.blk z j = m :=
    fun t j h e => ⟨_, j, h, by have := UInt64.toNat_inj.1 ((blk_tag h).trans e); rw [In.blk] at this ⊢; dsimp only at this ⊢; rw [this]⟩
  have l := m.a0.toNat_lt
  by_cases c : m.a0.toNat % 16 = 2
  · have e : (m.a0.toNat / 2 ^ 24 * 2 ^ 24 + 2).toUInt64.toNat = m.a0.toNat / 2 ^ 24 * 2 ^ 24 + 2 := by
      rw [Nat.toUInt64_eq, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    refine k (m.a0.toNat / 2 ^ 24 * 2 ^ 24 + 2).toUInt64 (m.a0.toNat / 2 ^ 16 % 256 + 256 * (m.a0.toNat / 2 ^ 8 % 256) + 65536 * (m.a0.toNat / 2 ^ 4 % 16)) ?_ ?_
    · rw [In.Reads, e, if_pos (by omega)]; omega
    · have : ∀ a < 256, ∀ b < 256, ∀ d, (a + 256 * b + 65536 * d) % 256 = a ∧ (a + 256 * b + 65536 * d) / 256 % 256 = b ∧ (a + 256 * b + 65536 * d) / 65536 = d :=
        fun a _ b _ d => ⟨by omega, by omega, by omega⟩
      obtain ⟨x, y, w⟩ := this (m.a0.toNat / 2 ^ 16 % 256) (by omega) (m.a0.toNat / 2 ^ 8 % 256) (by omega) (m.a0.toNat / 2 ^ 4 % 16)
      rw [e, x, y, w]; clear x y w e k this
      generalize m.a0.toNat = t at *
      have : t / 2 ^ 24 = t / 16 / 16 / 256 / 256 := by omega
      have : t / 2 ^ 16 = t / 16 / 16 / 256 := by omega
      have : t / 2 ^ 8 = t / 16 / 16 := by omega
      omega
  · exact k m.a0 0 (by rw [In.Reads, if_neg c]) (by simp)
/-- A draw is such a point, for every output that a cell holds; so is a call of any other kind of the last layer, for output 0. -/
theorem reads_tg (y g i cv m) : (∀ j ≤ 8 * 131070, In.Reads ⟨tgNode y 2 0 0 g i, cv, m⟩ j) ∧ ∀ k h n, k % 16 ≠ 2 → In.Reads ⟨tgNode y k h n g i, cv, m⟩ 0 := by
  simp only [In.Reads, tgNode, Nat.toUInt64_eq, UInt64.toNat_ofNat']
  generalize g % 64 + 64 * _ = x
  refine ⟨fun j _ => by split <;> omega, fun k h n _ => ?_⟩
  generalize h % 256 + 256 * _ = w
  rw [if_neg (by omega)]; trivial
/-- Off these points cells overlap: output 1 of a draw is output 0 of the point whose number is 1. -/
theorem cells_overlap (cv m) : In.blk ⟨tgNode 0 2 0 0 0 0, cv, m⟩ 1 = In.blk ⟨tgNode 0 2 0 1 0 0, cv, m⟩ 0 := by
  rw [In.blk, In.blk]; congr 1; dsimp only; decide +kernel
end TerminalVerifier
#print axioms TerminalVerifier.fin_join
#print axioms TerminalVerifier.check_fin
#print axioms TerminalVerifier.blk_inj
#print axioms TerminalVerifier.blk_onto
#print axioms TerminalVerifier.reads_tg
