import CircuitFiles.Inputs
import CircuitFiles.Hiding
import LedgerRules.CompletenessEnd
/-! Values that meet the op lists extend to a table that meets the rows and the bit constraints. -/
set_option linter.deprecated false
namespace StepInputs
open TowerField CompiledCircuits RowChecker Leaf
theorem twins_ok {w} (E : Array Rq) {σ} (h : SgOk w σ) (k : ∀ q ∈ E, Holds w q) : SgOk w (E.foldl twin (σ, {})).1 :=
  (Array.foldl_induction (fun _ (s : Sg × Std.HashMap _ _) => SgOk w s.1 ∧ ∀ p c, s.2[p]? = some c → Holds w (p, c)) ⟨h, by simp⟩ fun i s x => by
    have r := (holds_map (f := red s.1 s.1.size) _ (fun _ _ => ⟨ev_red x.1 _ _, ev_red x.1 _ _⟩) (ev_red x.1 _ _)).2 (k _ (Array.getElem_mem i.2))
    unfold twin; dsimp only; split
    · next e => exact ⟨elim_ok x.1 ((CompiledCircuits.holds_eq _ _).2 ((x.2 _ _ e).symm.trans r)), x.2⟩
    refine ⟨x.1, fun p c e => ?_⟩
    rw [Std.HashMap.getElem?_insert] at e; split at e; swap; · exact x.2 p c e
    next b => cases e; exact beq_iff_eq.1 b ▸ r).1
theorem follows_sound {T X n l a c off E px} (h : follows T X n l a = true) (hc : ∀ k, (E k).c = c) (one : px 168 = 1#64) (top : ∀ x ∈ l.zipIdx, x.1.1.Top (E x.2) px)
    (lk : ∀ y ∈ links (fun x : (Stm × CompiledCircuits.Prog) × Nat => x.1.1.port.map (·.v (E x.2))) l.zipIdx, y.1 = y.2) :
    let w := wOf c off a E (a.tm (a.parts l).toArray) px
    w 168 = 1#64 ∧ (∀ b, Good c off (blk w b)) ∧ ∀ u, Io u w → (∀ r ∈ T, r.Holds u) ∧
      X.map (CompiledCircuits.ev u) = ((l.take 1).flatMap fun x => x.1.port.map (·.v (E 0))).drop n := by
  simp only [follows, Bool.and_eq_true, decide_eq_true_eq, Array.all_eq_true_iff_forall_mem (xs := T), List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h0⟩, h6⟩, h7⟩, h8⟩ := h
  generalize hw : w0 c off a E (a.tm (a.parts l).toArray) px = w
  have P : ∀ x ∈ a.parts l, (∀ q ∈ x.z.s, Holds w q) ∧ x.ports.map (CompiledCircuits.ev w) = x.s.port.map (·.v (E x.k)) := fun x m => by
    have k := h1 x m; clear h6 h8
    obtain ⟨⟨⟨s, p⟩, i⟩, m', rfl⟩ := List.mem_map.1 m
    simp only [Part.ok, Bool.and_eq_true, decide_eq_true_eq, same_eq] at k
    obtain ⟨⟨⟨⟨k1, k2⟩, k3, k6⟩, k4⟩, k5⟩ := k
    have g := List.mem_zipIdx_iff_getElem?.1 m'; have t := top _ m'; cases Stm.tm_inj k5; subst hw
    refine (fun this : OkInv (w0 c off a E (a.tm (a.parts l).toArray) px) (E i) (a.run i p) => ?_) (run_full (off := off) (k := i) ((w0_px (by omega) (by omega)).trans one)
      (w0_v ((List.getElem?_eq_some_iff.1 g).1.trans_le h2)) (by rw [hc]; exact w0_good) p k2 rfl k1 (fun r x => ⟨by rw [getElem!_pos _ r x]; exact Array.all_eq_true.1 k6 r x, fun j y => ?_⟩)
      ⟨t.1, fun i z u => (w0_px (by omega) (by have := (List.getElem?_eq_some_iff.1 u).1; simp only [Prog.stm, List.length_map] at this; omega)).trans (t.2 i z u)⟩)
    · exact ⟨this.2, by simp only [Part.ports, Prog.stm, List.map_map]; exact List.map_congr_left fun e _ => this.1.v _⟩
    · have n : (a.S * i + r) / a.S = i ∧ (a.S * i + r) % a.S = r := by
        have := x.trans_le k3; rw [Nat.mul_add_div (by omega), Nat.mul_add_mod, Nat.div_eq_of_lt this, Nat.mod_eq_of_lt this]; exact ⟨rfl, rfl⟩
      rw [show a.nv + a.S * i + 1 + r = a.nv + 1 + (a.S * i + r) by omega, w0_op _ y, Adv.tm, n.1, n.2, hc]
      simp only [Adv.parts, List.getElem?_toArray, List.getElem?_map, List.getElem?_zipIdx, g, Option.map_some, Nat.zero_add]
  have R : ∀ q ∈ ((a.parts l).flatMap (·.z.s.toList) ++ (links Part.ports (a.parts l)).map fun x => CompiledCircuits.eqR x.1 x.2).toArray, Holds w q := by
    simp only [List.mem_toArray, List.forall_mem_append, List.forall_mem_flatMap, List.forall_mem_map, CompiledCircuits.holds_eq, Array.mem_toList_iff]
    refine ⟨fun x m => (P x m).1, fun y m => lk (Prod.map (CompiledCircuits.ev w) (CompiledCircuits.ev w) y) ?_⟩
    have := links_map (u := fun x : Part => ((x.s, x.p), x.k)) (g := fun x => x.1.1.port.map (·.v (E x.2))) fun x m => (P x m).2
    rw [show (a.parts l).map _ = l.zipIdx by rw [Adv.parts, List.map_map]; exact List.map_id _] at this
    exact this ▸ List.mem_map_of_mem m
  have S := twins_ok _ (elims_ok _ (elims_ok (σ := {}) (Array.filter (fun q => q.1 = [] ∧ q.2.length < 2) _) (fun c f e => by simp at e) fun q m => R q (Array.mem_filter.1 m).1) R) R
  subst hw
  refine ⟨(w_px h0 le_rfl (by omega)).trans one, w_good h0, fun u i => ⟨fun r m => row_ok h0 S (fun x m => ?_) (h6 r m) i, ?_⟩⟩
  · obtain ⟨q, m', rfl⟩ := Array.mem_map.1 m
    exact (holds_toRow _).2 ((holds_map q (fun _ _ => ⟨ev_red S _ _, ev_red S _ _⟩) (ev_red S _ _)).2 (R q (Array.mem_filter.1 m').1))
  have := congrArg (List.map (CompiledCircuits.ev (w0 c off a E (a.tm (a.parts l).toArray) px))) h8
  simp only [List.map_map, Function.comp_def, ev_red S, ev_sub] at this
  rw [List.map_congr_left fun x m => ev_congr (w := u) x fun e n => ?_, this, List.map_drop]
  · rcases l with _ | ⟨y, l⟩; · rfl
    exact congrArg _ ((List.map_append.trans (congrArg (· ++ []) (P _ (.head _)).2)))
  have f := List.all_eq_true.mp (h7 x m) _ (List.mem_map_of_mem n)
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at f
  exact (i _ f.2).trans (w_u h0 f.1.2)

open LayoutChecks Bits in
theorem good_full {z} (h : Good realC off0 z) : Cell.Full (filS z) ∧ ∀ j, 166 ≤ j → filS z j = z j := by
  have k : BK RealLg z := graph_real ▸ h.1
  have l : (z 167).getLsbD 56 = true ∨ z 167 = 0#64 := by cases on : (z 167).getLsbD 56; exacts [.inr (h.2 on).1, .inl rfl]
  refine ⟨full_fill z k l, fun j a => ?_⟩
  by_cases c : 184 ≤ j ∧ j < 188; swap; · exact fill_io z k l a fun x y => (c ⟨x, y⟩).elim
  cases on : (z 167).getLsbD 56; swap; · exact fill_io z k l a fun _ _ => on
  have e : ∀ j, 166 ≤ j → j < 180 → filS z j = z j := fun j p q => fill_eq z p (.inl q)
  have b : Block.HashRel z := by
    show flat (d4 z 184).l = BlakeCompression.compressIV (Block.iv z) _ _ _ ((z 167).extractLsb' 0 32 &&& _) ((z 167).extractLsb' 32 32 &&& _)
    unfold Block.iv Block.oneBit
    rw [on, (h.2 on).2, (h.2 on).1, oOf, off0, flat_c]; congr 1
  have d := hash_fill z
  unfold Block.HashRel at b d
  rw [halves_congr (a := 176) (n := 4) fun j p q => e j (by omega) q, halves_congr (a := 168) (n := 8) fun j p q => e j (by omega) (by omega)] at d
  simp only [Block.iv, Block.oneBit, half, e 166 (by omega) (by omega), e 167 (by omega) (by omega)] at b d
  have := d.trans b.symm
  simp only [halves, List.range', List.map, List.cons.injEq, half] at this
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, -⟩ := this
  rw [← join (filS z j), ← join (z j)]
  obtain rfl | rfl | rfl | rfl : j = 184 ∨ j = 185 ∨ j = 186 ∨ j = 187 := by omega
  exacts [congrArg₂ _ a1 a0, congrArg₂ _ a3 a2, congrArg₂ _ a5 a4, congrArg₂ _ a7 a6]
open LedgerRules.BackendDecider Bits in
attribute [local irreducible] Dump.A Dump.B Dump.C UpperBlocks.A UpperBlocks.B UpperBlocks.C kl Bits.row ko in
theorem full_rows {k z} (e : blkEq k = true) (h : Cell.Full z) : SatK k z := fun r m => by
  simp only [blkEq, eq1, Bool.and_eq_true, List.all_eq_true, List.mem_range] at e
  have a : r % 256 < 256 := by omega
  have b : r / 256 < 64 := by omega
  have x := e.1.1 _ a _ b; have y := e.1.2 _ a _ b; have u := e.2 _ a _ b
  rw [Nat.div_add_mod] at x y u
  split_ifs at x y u <;> simp only [decide_eq_true_eq] at x y u
  · rw [ev_perm x.2, ev_perm y.2, ev_perm u.2]; exact h.2 _ (by omega) _ b
  · rw [x, y, u]; exact h.1 _ a _ b

open NodeHiding.Files in
theorem con_iff {v : ℕ → K} {k : Con} : k.Holds (iK ∘ v) ↔ Row.Holds v ⟨k.ps, k.c⟩ := by
  rw [Con.Holds, Row.Holds, ← iF_inj.eq_iff, RecursiveVerifier.iF_dotv, ← ev_words]
  simp only [Con.lhs, ev_words]
open NodeHiding.Files in
theorem limbs_iff {v : ℕ → K} {l} : (∀ r ∈ limbs l, r.Holds v) ↔ ∀ k ∈ l, k.Holds (iK ∘ v) := by
  simp only [limbs, List.mem_toArray, List.forall_mem_cons, List.forall_mem_flatMap, CompiledCircuits.parts_iff, con_iff]
  exact and_iff_right rfl
end StepInputs
