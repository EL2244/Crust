import LayoutCheckers.FlatSealWitness
/-! The flat seal: the witness given by the extracted words witS is completed (inner words traced, idle outputs computed) to one that meets every dumped bit row of the narrow block. -/
set_option linter.deprecated false
set_option maxRecDepth 100000
namespace LayoutChecks
open TowerField RowChecker CompiledCircuits Leaf Bits GeneratorSemantics BlakeCompression
theorem stepV_len (m s t) : (stepV m s t).length = s.length := by simp [stepV]
theorem fold_len (m) : ∀ (l : List GeneratorSemantics.St) s, (l.foldl (stepV m) s).length = s.length
  | [], _ => rfl
  | t :: l, s => (fold_len m l _).trans (stepV_len m s t)
theorem runT_app (m) : ∀ (a b : List GeneratorSemantics.St) s, runT m (a ++ b) s = runT m a s ++ runT m b (a.foldl (stepV m) s)
  | [], _, _ => rfl
  | t :: a, b, s => by rw [List.cons_append, runT, runT, runT_app m a, List.append_assoc]; rfl
theorem rd_app (a b : List W) (n k) (h : a.length = n) : rd (a ++ b) (n + k) = rd b k := by
  subst h; simp [rd, List.getD_eq_getElem?_getD, List.getElem?_append_right]
def Last (V T : List W) (o : Nat) : Prop := ∀ i < 4, rd V i = rd T (o + (4 + 6 * i)) ∧ rd V ((i + 2) % 4 + 8) = rd T (o + (5 + 6 * i))
theorem last8 (m) : ∀ s : List W, s.length = 16 → Last ((GeneratorSemantics.tab.drop 8).foldl (stepV m) s) (runT m (GeneratorSemantics.tab.drop 8) s) 0
  | [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _], _ => fun i h => by
    match i, h with
    | 0, _ | 1, _ | 2, _ | 3, _ => simp only [GeneratorSemantics.tab, List.drop, List.foldl, runT, stepV, stepT, rd, List.set, List.getD_cons_succ, List.getD_cons_zero, List.cons_append, List.nil_append, Nat.reduceAdd, Nat.reduceMul, Nat.reduceMod, and_self]
theorem lastN : ∀ n (s m : List W), s.length = 16 → Last (rounds (n + 1) s m) (allT (n + 1) s m) (48 * n + 24)
  | 0, s, m, h => fun i e => by
    have := last8 m ((GeneratorSemantics.tab.take 8).foldl (stepV m) s) (by rw [fold_len, h]) i e
    rw [rounds, rounds, allT, allT, List.append_nil, round_eq, ← List.take_append_drop 8 GeneratorSemantics.tab, List.foldl_append, runT_app,
      rd_app _ _ (48 * 0 + 24) _ (runT_len ..), rd_app _ _ (48 * 0 + 24) _ (runT_len ..)]
    simpa only [Nat.zero_add] using this
  | n + 1, s, m, h => fun i e => by
    have := lastN n (BlakeCompression.round s m) (permute m) (by rw [round_eq, fold_len, h]) i e
    rw [rounds, allT, show ∀ k, 48 * (n + 1) + 24 + k = 48 + (48 * n + 24 + k) by omega, show ∀ k, 48 * (n + 1) + 24 + k = 48 + (48 * n + 24 + k) by omega,
      rd_app _ _ 48 _ (runT_len ..), rd_app _ _ 48 _ (runT_len ..)]
    exact this
theorem allT_len : ∀ n s m, (allT n s m).length = 48 * n
  | 0, _, _ => rfl
  | n + 1, s, m => by rw [allT, List.length_append, runT_len, allT_len n]; show 48 + _ = _; omega
variable (z : Nat → K)
def trc := allT 7 (GeneratorSemantics.s0.map (val z)) (GeneratorSemantics.m0.map (val z))
def finS := rounds 7 (GeneratorSemantics.s0.map (val z)) (GeneratorSemantics.m0.map (val z))
def hfS (h : Nat) : W := if h < 332 then rd (trc z) (if h < 312 then h else 312 + (h - 312) / 5 * 6 + (h - 312) % 5) else
  if 368 ≤ h ∧ h < 376 then rd (finS z) (h - 368) ^^^ rd (finS z) (h - 368 + 8) else
  if 360 ≤ h ∧ h < 368 ∧ (z 167).getLsbD 63 then rd (finS z) (h - 360 + 8) ^^^ half z (352 + (h - 360)) else half z h
def filS (j : Nat) : K := hfS z (2 * j + 1) ++ hfS z (2 * j)
theorem half_fill (h) : half (filS z) h = hfS z h := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [half, filS, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  rcases Nat.mod_two_eq_zero_or_one h with e | e <;> rw [e]
  · rw [if_pos (by omega), show 2 * (h / 2) = h by omega]; simp [hi]
  · rw [if_neg (by omega), show 2 * (h / 2) + 1 = h by omega]; simp [hi]
theorem fill_eq {j} (a : 166 ≤ j) (b : j < 180 ∨ 188 ≤ j ∨ j < 184 ∧ (z 167).getLsbD 63 = false) : filS z j = z j := by
  have : ∀ h, h / 2 = j → hfS z h = half z h := fun h e => by
    rw [hfS, if_neg (by omega), if_neg (by omega), if_neg]
    rintro ⟨p, q, r⟩; rcases b with b | b | b; omega; omega; exact nomatch b.2.symm.trans r
  rw [filS, this _ (by omega), this _ (by omega), half, half, show (2 * j + 1) / 2 = j by omega, show 2 * j / 2 = j by omega, show (2 * j + 1) % 2 = 1 by omega, show 2 * j % 2 = 0 by omega]
  exact join _
theorem in_fill : GeneratorSemantics.s0.map (val (filS z)) = GeneratorSemantics.s0.map (val z) ∧ GeneratorSemantics.m0.map (val (filS z)) = GeneratorSemantics.m0.map (val z) := by
  have e : ∀ j, 166 ≤ j → j < 180 → filS z j = z j := fun j p q => fill_eq z p (.inl q)
  rw [Block.s0_val, Block.s0_val, Block.m0_val, Block.m0_val, halves_congr (a := 176) (n := 4) fun j p q => e j (by omega) q, halves_congr (a := 168) (n := 8) fun j p q => e j (by omega) (by omega)]
  simp only [Block.iv, Block.oneBit, half, e 166 (by omega) (by omega), e 167 (by omega) (by omega)]
  exact ⟨rfl, trivial⟩
theorem trace_fill : Block.TraceRel (filS z) := by
  rw [Block.TraceRel, (in_fill z).1, (in_fill z).2]
  have k := lastN 6 (GeneratorSemantics.s0.map (val z)) (GeneratorSemantics.m0.map (val z)) rfl
  have v : ∀ h < 512, val (filS z) (.var h) = hfS z h := fun h e => (Block.hv_half _ h e).trans (half_fill z h)
  refine List.ext_getElem (by rw [pv_len, allT_len]) fun q a b => ?_
  rw [pv_len] at a
  have r : (allT 7 (GeneratorSemantics.s0.map (val z)) (GeneratorSemantics.m0.map (val z)))[q] = rd (trc z) q := (List.getD_eq_getElem _ _ b).symm
  simp only [r, pv, List.getElem_map, List.getElem_range', Nat.zero_add, Nat.one_mul, GeneratorSemantics.P]
  split
  · next p => rw [v _ (by omega), hfS, if_pos (by omega), if_pos p]
  split
  · generalize hg : (q - 312) / 6 = g
    rw [val, v _ (by omega), v _ (by omega), hfS, hfS, if_neg (by omega), if_pos (by omega), if_pos (by omega), if_neg (by omega), Nat.add_sub_cancel_left,
      finS, (k g (by omega)).2, (k ((g + 2) % 4) (by omega)).1, show 48 * 6 + 24 + (5 + 6 * g) = q by omega,
      show 312 + (316 + 5 * ((g + 2) % 4) - 312) / 5 * 6 + (316 + 5 * ((g + 2) % 4) - 312) % 5 = 48 * 6 + 24 + (4 + 6 * ((g + 2) % 4)) by omega, trc,
      BitVec.xor_comm, ← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]
  · rw [v _ (by omega), hfS, if_pos (by omega), if_neg (by omega)]; congr 1; omega
theorem fin_fill : finS (filS z) = finS z := by rw [finS, finS, (in_fill z).1, (in_fill z).2]
theorem hash_fill : Block.HashRel (filS z) := by
  have : halves (filS z) 368 8 = (List.range 8).map fun i => rd (finS (filS z)) i ^^^ rd (finS (filS z)) (i + 8) := by
    rw [fin_fill, halves, show List.range' 368 8 = (List.range 8).map (368 + ·) from rfl, List.map_map]
    refine List.map_congr_left fun i m => ?_
    have := List.mem_range.1 m
    rw [Function.comp, half_fill, hfS, if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left]
  rw [finS, Block.s0_val, Block.m0_val] at this; exact this
theorem hi_fill : Cell.SatHi (filS z) := fun j a i b => by
  have c := List.all_eq_true.1 Cell.cHi (2 * j + i / 32) (List.mem_range.2 (by omega))
  simp only [Cell.okH, List.all_eq_true, List.mem_range, Bool.and_eq_true] at c
  have hi : i % 32 < 32 := by omega
  obtain ⟨⟨p, q⟩, d⟩ := c _ hi
  rw [show (2 * j + i / 32) / 2 = j by omega, show 32 * ((2 * j + i / 32) % 2) + i % 32 = i by omega] at p q d
  rw [ok_ev _ p, ok_ev _ q, ok_ev _ d, sym_val _ _ _ hi, sym_val _ _ _ hi, sym_val _ _ _ hi, ← BitVec.getLsbD_and]
  congr 1
  have f : (allS 7 0 GeneratorSemantics.s0).map (val (filS z)) = finS z := ((all_iff _ 7 0 GeneratorSemantics.s0 GeneratorSemantics.m0).2 (trace_fill z)).trans (fin_fill z)
  have l : col (filS z) ((63 * 256 + 167) % 16384) = (z 167).getLsbD 63 := congrArg (·.getLsbD 63) (fill_eq z (j := 167) (by omega) (by omega))
  have u : 2 * j + i / 32 < 8 := by omega
  generalize 2 * j + i / 32 = t at *
  simp only [Cell.hiR, val, val_rd, f, l, Block.ones_and]
  split
  · next o =>
    rw [Block.hv_half _ _ (by omega), Block.hv_half _ _ (by omega), half_fill, half_fill, hfS, hfS, if_neg (by omega), if_neg (by omega), if_pos ⟨by omega, by omega, o⟩,
      if_neg (by omega), if_neg (by omega), if_neg (by omega), Nat.add_sub_cancel_left, BitVec.xor_assoc (rd _ _), BitVec.xor_self, BitVec.xor_zero, BitVec.xor_self]
  · rfl
open Cell in
theorem rel_gate {z} (k1 : Block.HashRel z) (k4 : Cell.HiRel z) : Gate RealLg z := by
  refine fun on => ⟨_, ⟨?_, rfl⟩, fun x => ?_⟩
  · have a : flat [z 184, z 185, z 186, z 187] = BlakeCompression.compress (flat [z 176, z 177, z 178, z 179]) (flat [z 168, z 169, z 170, z 171, z 172, z 173, z 174, z 175]) (z 166)
        ((z 167).extractLsb' 0 32 &&& 0xff#32) ((z 167).extractLsb' 32 32 &&& 0xff#32) := by
      have : Bits.halves z 368 8 = BlakeCompression.compress (Bits.halves z 352 8) (Bits.halves z 336 16) (z 166) (Bits.half z 334 &&& 0xff#32) (Bits.half z 335 &&& 0xff#32) := by
        have := k1; unfold Block.HashRel Block.iv Block.oneBit at this; simpa [on, BlakeCompression.compress] using this
      exact this
    rw [(lf_lo _).1, (lf_lo _).2] at a
    unfold Leaf.cmp; refine Eq.trans ?_ (congrArg (fun x => ofL (unflat x)) a)
    simp [d4, flat, unflat, join, ofL, -BitVec.extractLsb'_zero]
  · have a : flat [z 180, z 181, z 182, z 183] = (List.range 8).map fun i => BlakeCompression.rd (BlakeCompression.rounds 7 (flat [z 176, z 177, z 178, z 179] ++ BlakeCompression.IV.take 4 ++
        [(z 166).extractLsb' 0 32, (z 166).extractLsb' 32 32, (z 167).extractLsb' 0 32 &&& 0xff#32, (z 167).extractLsb' 32 32 &&& 0xff#32])
        (flat [z 168, z 169, z 170, z 171, z 172, z 173, z 174, z 175])) (i + 8) ^^^ BlakeCompression.rd (flat [z 176, z 177, z 178, z 179]) i := k4 on x
    rw [(lf_lo _).1, (lf_lo _).2] at a
    unfold cmpHi; refine Eq.trans ?_ (congrArg (fun x => ofL (unflat x)) a)
    simp [d4, flat, unflat, join, ofL, -BitVec.extractLsb'_zero]
theorem hirel_fill : Cell.HiRel (filS z) := by
  have ht := trace_fill z
  have hs := hi_fill z
  generalize filS z = z at *
  intro h1 h2
  have f := (all_iff z 7 0 GeneratorSemantics.s0 GeneratorSemantics.m0).2 ht
  rw [Block.m0_val, Block.s0_val] at f
  have iv : Block.iv z = IV := by unfold Block.iv Block.oneBit; simp [h1]
  rw [iv] at f
  replace f : (allS 7 0 GeneratorSemantics.s0).map (val z) = rounds 7 (halves z 352 8 ++ IV.take 4 ++ [(z 166).extractLsb' 0 32, (z 166).extractLsb' 32 32, half z 334 &&& 0xff#32, half z 335 &&& 0xff#32]) (halves z 336 16) := f
  rw [← f, show halves z 360 8 = (List.range 8).map (fun i => hv z (360+i)) from rfl, List.map_inj_left]
  intro q hq; have hq := List.mem_range.1 hq
  have k := Cell.hi_hold z hs q hq
  have c : col z ((63*256+167) % 16384) = true := h2
  simp only [Cell.hiR, Hold, val, val_rd, c, Block.ones_and, if_true] at k
  have e : ∀ q < 8, rd (halves z 352 8) q = hv z (352+q) := by
    intro q hq; match q, hq with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl
  rw [e q hq, ← BitVec.xor_eq_zero_iff.1 k, BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]
theorem fill_io (k : BK RealLg z) (l : (z 167).getLsbD 56 = true ∨ z 167 = 0#64) {j} (a : 166 ≤ j) (b : 184 ≤ j → j < 188 → (z 167).getLsbD 56 = true) : filS z j = z j := by
  have e : ∀ j, 166 ≤ j → j < 180 → filS z j = z j := fun j p q => fill_eq z p (.inl q)
  by_cases c : j < 180 ∨ 188 ≤ j ∨ j < 184 ∧ (z 167).getLsbD 63 = false
  · exact fill_eq z a c
  have on : (z 167).getLsbD 56 = true := l.elim id fun o => b (by by_contra n; exact c (.inr (.inr ⟨by omega, by simp [o]⟩))) (by omega)
  obtain ⟨h1, ⟨p1, q1⟩, r1⟩ := k.1 on
  obtain ⟨h2, ⟨p2, q2⟩, r2⟩ := rel_gate (hash_fill z) (hirel_fill z) (by rw [e _ (by omega) (by omega)]; exact on)
  have d : ∀ o, 166 ≤ o → o + 3 < 180 → d4 (filS z) o = d4 z o := fun o p q => by rw [d4, d4, e, e, e, e] <;> omega
  rw [e 166 (by omega) (by omega), e 167 (by omega) (by omega), d 176 (by omega) (by omega), d 168 (by omega) (by omega), d 172 (by omega) (by omega)] at p2 q2
  rw [e 167 (by omega) (by omega)] at r2
  have x : ∀ o, d4 (filS z) o = d4 z o → o ≤ j → j < o + 4 → filS z j = z j := fun o y p q => by
    obtain rfl | rfl | rfl | rfl : j = o ∨ j = o + 1 ∨ j = o + 2 ∨ j = o + 3 := by omega
    exacts [congrArg (·.a) y, congrArg (·.b) y, congrArg (·.c) y, congrArg (·.d) y]
  by_cases g : j < 184
  · have t : (z 167).getLsbD 63 = true := by by_contra n; exact c (.inr (.inr ⟨g, by simpa using n⟩))
    exact x 180 (by rw [r1 t, r2 t, q1, q2]) (by omega) g
  · exact x 184 (p2.trans p1.symm) (by omega) (by omega)
theorem full_fill (k : BK RealLg z) (l : (z 167).getLsbD 56 = true ∨ z 167 = 0#64) : Cell.Full (filS z) := by
  have e : ∀ j, 166 ≤ j → j < 184 ∨ 188 ≤ j → filS z j = z j := fun j p q => fill_io z k l p fun _ _ => by omega
  refine ⟨(Block.sat_iff _).2 ⟨trace_fill z, hash_fill z, fun u p q => ?_, ?_⟩, hi_fill z⟩
  · rw [e _ (by omega) (by omega)] at q
    rw [e _ (by omega) (by omega), e _ (by unfold Block.inW; split <;> omega) (by unfold Block.inW; split <;> omega)]; exact k.2.1 u p q
  · unfold Block.AluRel Block.cin; rw [e 188, e 189, e 190, e 191, e 192]; exact k.2.2; all_goals omega
/-- **The flat seal**: the relation RelB on an admitted dump gives blocks Z I meeting all dumped bit rows, whose words satisfy the file's rows and show (1, x, id, rank, 0) -/
theorem seal_full {cid s b c id rk h v x} (a : admitS cid s b c id rk h = true) (R : RelB b (parseB b) (cnOf s) v x) :
    let Z := fun I => filS (blk (witS b s h v) I)
    (∀ I < wd c 2, Cell.Full (Z I)) ∧ (glueC c).Sat (fun y => Z (y / 256) (y % 256)) ∧
      (List.range' 168 8).map (Z 0) = [1#64, x 0, x 1, x 2, x 3, .ofNat 64 id, .ofNat 64 rk, 0#64] := by
  have S := (admitS_ok a).2.2 R
  generalize witS b s h v = w at *
  refine ⟨fun I e => full_fill _ (S.bk I e) (S.lf I e), (rowsG_iff _ _).1 fun r m => ?_, ?_⟩
  · have e : ∀ y ∈ cols r, filS (blk w (y / 256)) (y % 256) = w y := fun y p => by
      obtain ⟨p1, p2, p3⟩ := S.col r m y p
      rw [fill_io _ (S.bk _ p1) (S.lf _ p1) p2 p3, blk, Nat.div_add_mod]
    have t := (rowsG_iff _ _).2 S.rows r m
    simp only [cols, List.forall_mem_map, List.forall_mem_append, List.forall_mem_flatMap] at e
    exact (dotv_congr _ e.1).trans (t.trans (lcv_congr _ e.2).symm)
  · have e : ∀ j, 166 ≤ j → j < 180 → filS (blk w 0) j = w j := fun j p q => (fill_eq _ p (.inl q)).trans (by simp [blk])
    have p : w 169 = x 0 ∧ w 170 = x 1 ∧ w 171 = x 2 ∧ w 172 = x 3 := ⟨congrArg (·.a) S.pub, congrArg (·.b) S.pub, congrArg (·.c) S.pub, congrArg (·.d) S.pub⟩
    simp only [List.range', List.map, Nat.reduceAdd]
    rw [e, e, e, e, e, e, e, e, S.one, S.id, S.rank, S.m7, p.1, p.2.1, p.2.2.1, p.2.2.2] <;> omega
end LayoutChecks
#print axioms LayoutChecks.seal_full
