import MergedToy.PinLeaves
import MergedToy.MarkedSponge
/-! On the marked sponge, the calls under a first digest do not collide, and the body of zeros fails Check. -/
open Finset Classical Module
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 4000
namespace MergedToy
open LoggedLedger TapeTheorems TapeTheorems.NodeRounds TapeTheorems.CompiledLine TapeTheorems.CompiledLine.Car LoggedLedger.Frame LoggedLedger.ApprovalProof LoggedLedger.ApprovalProof.Plan WitnessLedger WitnessLedger.Par WitnessLedger.Real LoggedLedger.NarrowNodeRig GroupKit
variable {B K' K1 K ι E Gc Gs Cs Sp Tg : Type} [Field B] [Field K'] [Field K] [Algebra F2 B] [Algebra F2 K] [Algebra B K] [Algebra B K']
  [Algebra K' K] [IsScalarTower B K' K] [IsScalarTower F2 B K] [Fintype B] [Fintype K'] [Fintype K] [Fintype ι]
  [Field K1] [Algebra B K1] [Algebra K1 K] [IsScalarTower B K1 K] [Fintype K1] [Field E] [Algebra E B] [Algebra E K] [IsScalarTower E B K]
  [CharP B 2] [Fintype E] [Fintype Gc] [Nonempty Gc] [Fintype Gs] [Fintype Cs] [Fintype Sp] [AddCommGroup Tg] [Fintype Tg] [CharP K 2]
theorem bit_le : ∀ (k n i : ℕ), i < 8 * k → bit (le k n) i = n.testBit i
  | 0, _, _, l => by omega
  | k + 1, n, i, l => by
    by_cases c : i < 8
    · rw [bit, Nat.div_eq_of_lt c, Nat.mod_eq_of_lt c, le]
      exact (Nat.testBit_mod_two_pow n 8 i).trans (by simp [c])
    · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 c)
      have := bit_le k (n / 256) i (by omega)
      rw [bit] at this
      rw [bit, le, show (8 + i) / 8 = i / 8 + 1 by omega, show (8 + i) % 8 = i % 8 by omega, List.getD_cons_succ, this]
      exact (Nat.testBit_div_two_pow (n := 8) n i).trans (by rw [add_comm])
theorem bit_right (s t : Str) (i) : bit (s ++ t) (8 * s.length + i) = bit t i := by
  rw [bit, bit, show (8 * s.length + i) / 8 = s.length + i / 8 by omega, show (8 * s.length + i) % 8 = i % 8 by omega,
    List.getD_append_right _ _ _ _ (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
theorem bit_left {s : Str} (t : Str) {i} (l : i < 8 * s.length) : bit (s ++ t) i = bit s i := by
  rw [bit, bit, List.getD_append _ _ _ _ (by omega)]
theorem bit_zero (n i) : bit (Frame.zero n) i = false := by
  rw [bit, Frame.zero, List.getD_eq_getElem?_getD, List.getElem?_replicate]; split_ifs <;> simp
theorem bit_take {s t : Str} (e : s.take 60 = t.take 60) {i} (l : i < 480) : bit s i = bit t i := by
  have := congrArg (·[i / 8]?) e
  simp only [List.getElem?_take, show i / 8 < 60 by omega, if_true] at this
  rw [bit, bit, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, this]
def fil (n : ℕ) : ℕ := (264 - n % 136) % 136
section
variable {h : Byte × Str → Wd 64} (mk : Marks h)
/-- Bits 1 to 3 of the hash of a call; under Marks, bits 32 to 34 of its number. -/
def tag (h : Byte × Str → Wd 64) (s : Byte × Str) : Bool × Bool × Bool := (bit (h s).1 1, bit (h s).1 2, bit (h s).1 3)
theorem str_bit (t i) (L : List Str) {n} (l : L.flatten.length = n) {k} (b : k < 56) :
    bit (Fr.str fil ⟨t, i, L⟩) (8 * (n + fil n) + k) = (i + 2 ^ 51 * t).testBit k := by
  have := bit_right (L.flatten ++ Frame.zero (fil n)) (le 7 (i + 2 ^ 51 * t)) k
  rw [List.length_append, l, zero_len, bit_le 7 _ _ b] at this
  rw [Fr.str, l]; exact this
include mk in
theorem tag_eq (t i) (L : List Str) {n} (l : L.flatten.length = n) (s : n < 4400) : tag h (31, Fr.str fil ⟨t, i, L⟩) =
    ((i + 2 ^ 51 * t).testBit 32, (i + 2 ^ 51 * t).testBit 33, (i + 2 ^ 51 * t).testBit 34) := by
  have e : (Fr.str fil ⟨t, i, L⟩).length = n + fil n + 7 := by simp [Fr.str, -List.length_flatten, l]; omega
  have f : (n + fil n) % 136 = 128 ∧ fil n < 136 := by unfold fil; omega
  have k : ∀ j < 5, bit (h (31, Fr.str fil ⟨t, i, L⟩)).1 j = (i + 2 ^ 51 * t).testBit (31 + j) := fun j c => by
    rw [mk.tag _ _ j c (by omega) (by omega), ← str_bit t i L l (by omega), e]; congr 1; omega
  rw [tag, k 1 (by omega), k 2 (by omega), k 3 (by omega)]
theorem way3 {S H N : Type} (h : S → H) (nd : ℕ → (H × H) × N → S) (s y0 y1 y2) : way h nd 0 s 0 [y0, y1, y2] =
    let a := nd 0 ((h s, y0.1), y0.2); let b := nd 1 ((h a, y1.1), y1.2); [s, a, b, nd 2 ((h b, y2.1), y2.2)] := rfl
theorem nocoll_of {A C τ : Type} {g : A → C} {t : A → τ} (ht : ∀ a b, g a = g b → t a = t b) {l : List A} (n : (l.map t).Nodup) : NoColl g l :=
  fun a x b y e => List.inj_on_of_nodup_map n x y (ht a b e)
end
variable (T : Full B K' K1 K ι E Gc Gs Cs Sp Tg) {V : Side K} (w0 : V.par.Wit) (r : NRow) (mk : Marks (hB T.sy T.P.p))
noncomputable abbrev F := fm (SK T V w0 r) (std T V).w
noncomputable abbrev cut (s : Byte × Str) : Str := (mix T V s).1.take 60
theorem mix31 (s) : mix T V (31, s) = hB T.sy T.P.p (31, s) := (mix_eq T V _ (by show (31 : Byte) ≠ 77; decide)).symm
theorem cut_tag (a b) (e : cut T (V := V) a = cut T (V := V) b) : tag (mix T V) a = tag (mix T V) b := by
  rw [tag, tag, bit_take e (by omega), bit_take e (by omega), bit_take e (by omega)]
/-- The bit that marks the key in a first call, and the sibling in a call of the path. -/
noncomputable def mark (s : Byte × Str) : Bool := if tag (mix T V) s = (true, false, false) then bit (mix T V s).1 15 else bit (mix T V s).1 10
theorem cut_mark (a b) (e : cut T (V := V) a = cut T (V := V) b) : mark T (V := V) a = mark T (V := V) b := by
  rw [mark, mark, cut_tag T a b e, bit_take e (i := 15) (by omega), bit_take e (i := 10) (by omega)]
include mk
theorem head_marks {c} {key out rw : Str} {ν : Nu} {y0 y1 y2 : Wd 64 × Nu} (l : key.length = 64 ∧ out.length = 256 ∧ rw.length = 64) :
    let cs := (F T w0 r).hcalls .grp (c, ((key, 0, ν), out, rw), 0, [y0, y1, y2])
    cs.map (tag (mix T V)) = [(true, false, false), (true, false, true), (false, true, true), (true, true, true)] ∧
    cs.map (mark T (V := V)) = [bit key 50, bit y0.1.1 3, bit y1.1.1 3, bit y2.1.1 3] := by
  have up : ∀ (k : ℕ) (x : Wd 64) (y : Wd 64 × Nu), k < 3 → let s := (std T V).w.nd .grp 0 k ((x, y.1), y.2)
      tag (mix T V) s = ((k + 1).testBit 0, (k + 1).testBit 1, true) ∧ bit (mix T V s).1 10 = bit y.1.1 3 := fun k x y c => by
    have n := y.2.2
    show tag _ (31, Fr.str fil ⟨31, _, [x.1, y.1.1]⟩) = _ ∧ bit (mix T V (31, Fr.str fil ⟨31, _, [x.1, y.1.1]⟩)).1 10 = _
    rw [tag, mix31, ← tag, tag_eq mk _ _ _ (n := 128) (by simp) (by omega), (mk.one _ _ 0 (by omega) (by simp [Fr.str, fil])).2]
    refine ⟨?_, ?_⟩
    · simp only [Nat.testBit_eq_decide_div_mod_eq, Prod.mk.injEq, decide_eq_decide, decide_eq_true_eq]; omega
    · rw [Fr.str, List.append_assoc, bit_left _ (by simp), List.flatten_cons, List.flatten_singleton, show 515 + 0 = 8 * x.1.length + 3 by simp, bit_right]
  have s0 : let s : Byte × Str := (31, Fr.str fil ⟨30, 2 ^ 32 + (ν + 2 ^ 36 * (0 : Fin 16)), [key, out, rw]⟩)
      tag (mix T V) s = (true, false, false) ∧ bit (mix T V s).1 15 = bit key 50 := by
    have n := ν.2
    dsimp only
    rw [tag, mix31, ← tag, tag_eq mk _ _ _ (n := 384) (by simp [l]) (by omega), mk.key _ _ 0 (by omega) (by simp [Fr.str, fil, l])]
    refine ⟨?_, ?_⟩
    · simp only [Nat.testBit_eq_decide_div_mod_eq, Prod.mk.injEq, decide_eq_true_eq, decide_eq_false_iff_not, Fin.val_zero]; omega
    · rw [Fr.str, List.append_assoc, List.flatten_cons, List.append_assoc, bit_left _ (by simp [l])]
  have a0 := up 0 (mix T V (31, Fr.str fil ⟨30, 2 ^ 32 + (ν + 2 ^ 36 * (0 : Fin 16)), [key, out, rw]⟩)) y0 (by omega)
  have a1 := fun x => up 1 x y1 (by omega)
  have a2 := fun x => up 2 x y2 (by omega)
  intro cs
  rw [show cs = _ from way3 (mix T V) ((std T V).w.nd .grp 0) (31, Fr.str fil ⟨30, 2 ^ 32 + (ν + 2 ^ 36 * (0 : Fin 16)), [key, out, rw]⟩) y0 y1 y2]
  simp only [List.map_cons, List.map_nil, mark, s0, a0, a1, a2]
  exact ⟨rfl, rfl⟩
theorem rt_tag {a b : Str} (l : a.length = 112 ∧ b.length = 4096) : tag (mix T V) ((std T V).w.rtc (a, b)) = (false, false, false) := by
  show tag _ (31, Fr.str fil ⟨31, _, [a, b]⟩) = _
  rw [tag, mix31, ← tag, tag_eq mk _ _ _ (n := 4208) (by simp [l]) (by omega)]; rfl
/-- No two calls under one first digest collide. -/
theorem own_calls {id hd y t} (n : id ≠ .one) (s : (std T V).w.Shape id hd (some 0) (.first y t)) :
    NoColl (cut T (V := V)) ((F T w0 r).calls id (.first y t)) := by
  obtain ⟨⟨key, g, ν⟩, tp, j, ys⟩ := t
  obtain ⟨-, a, b, c, d, e⟩ := s
  obtain ⟨d1, rfl : j = 0⟩ := d (by cases id <;> first | rfl | exact absurd rfl n)
  refine nocoll_of (cut_tag T) ?_
  rcases id with _ | _ | _
  · exact absurd rfl n
  · obtain ⟨e1, -, rfl : g = 0⟩ := e
    obtain ⟨y0, y1, y2, rfl⟩ := List.length_eq_three.1 d1
    rw [Fmt.calls, List.map_append]
    exact (congrArg List.Nodup (congrArg₂ (· ++ ·) (head_marks T w0 r mk ⟨e1, a, wd_len _⟩).1 (congrArg (· :: []) (rt_tag T (V := V) mk ⟨b, c⟩)))).mpr (by decide)
  · obtain ⟨e1, -, rfl : g = 0⟩ := e
    obtain rfl := List.length_eq_zero_iff.1 d1
    have n := ν.2
    have : tag (mix T V) (31, Fr.str fil ⟨30, 2 ^ 32 + (ν + 2 ^ 36 * (0 : Fin 16)), [key, y.1, (mix T V ((std T V).w.rtc (y.2.1, tp))).1]⟩) = (true, false, false) := by
      rw [tag, mix31, ← tag, tag_eq mk _ _ _ (n := 128) (by simp [show key.length = 64 from e1, show y.1.length = 0 from a]) (by omega)]
      simp only [Nat.testBit_eq_decide_div_mod_eq, Prod.mk.injEq, decide_eq_true_eq, decide_eq_false_iff_not, Fin.val_zero]; omega
    exact (congrArg List.Nodup (congrArg₂ List.cons this (congrArg (· :: []) (rt_tag T (V := V) mk ⟨b, c⟩)))).mpr (by decide)
omit mk in
theorem hsh_zero : (hshB T.sy).symm 0 = z64 := by
  have := rd_zero T.s0 32
  rw [zs_def] at this
  exact (Equiv.symm_apply_eq _).2 (funext fun o => (congrFun this o).symm)
omit mk in
theorem byts_zero {n z} : byts T.sy (seg 0 (0 : Dat n z → B)) = Frame.zero (2 * n) := by
  have e : seg 0 (0 : Dat n z → B) = List.replicate n 0 := List.eq_replicate_iff.2 ⟨seg_len _ _, fun b m => by
    rw [seg] at m; obtain ⟨i, rfl⟩ := List.mem_ofFn.1 m; split_ifs <;> rfl⟩
  have s : T.sy.symm 0 = (0, 0) := T.sy.symm_apply_eq.2 T.s0.symm
  rw [e, byts, Frame.zero, List.flatMap_replicate, s, mul_comm]
  exact List.flatten_replicate_replicate (m := 2)
omit mk in
theorem climb_last {S H : Type} (h : S → H) (nd) : ∀ (ys : List H) k x j, ys ≠ [] → ∃ k' < k + ys.length, ∃ z, climbH h nd k x j ys = h (nd k' z)
  | [], _, _, _, n => absurd rfl n
  | [_], k, _, _, _ => ⟨k, by simp, _, rfl⟩
  | _ :: y :: ys, k, _, _, _ => (climb_last h nd (y :: ys) (k + 1) _ _ nofun).imp fun _ a => ⟨by simpa [add_assoc, add_comm, add_left_comm] using a.1, a.2⟩
/-- A leaf whose tops are zero fails Check. -/
theorem zero_fails (ok : (sys T V w0 r).OK) {x : (bytes (car T V)).Rec} {b : (bytes (car T V)).Body} (n : x.id ≠ .one) (z : rdS T.sy b.rt.2.1 = 0) :
    ¬ (sys T V w0 r).Check x b := fun c => by
  obtain ⟨p, m⟩ := ok.pos_ne x.id (x.st ((sys T V w0 r).last x.id)).ρ
  obtain ⟨l, e⟩ := c.2.1 p m
  obtain ⟨id, hd, st, nv⟩ := x
  have d : 0 < (b.path p).length ∧ (b.path p).length ≤ 10 := by rw [l]; cases id <;> simp
  obtain ⟨k, lt, u, f⟩ := climb_last (mix T V) ((std T V).w.encNode id) (b.path p) 0 (mix T V ((std T V).w.encLeaf id (b.salt p, b.col p))) p
    (List.ne_nil_of_length_pos d.1)
  have g : (sys T V w0 r).cap id b.rt p = z64 := by
    have := hsh_zero T
    rcases id with _ | _ | _
    · exact absurd rfl n
    all_goals exact (congrArg (hshB T.sy).symm (funext fun o => congrFun z _)).trans this
  have y : bit (mix T V ((std T V).w.encNode id k u)).1 5 = true := by
    have : (std T V).w.encNode id k u = (31, Fr.str fil ⟨29, k + 1 + 0, [u.1.1, u.2.1]⟩) := by cases id <;> first | rfl | exact absurd rfl n
    rw [this, mix31, (mk.one _ _ 0 (by omega) (by simp [Fr.str, fil])).1, show 1075 + 0 = 8 * (128 + fil 128) + 51 from rfl, str_bit _ _ _ (by simp) (by omega),
      Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq]
    omega
  rw [← f, show climbH _ _ _ _ _ _ = _ from e, g] at y
  exact nomatch (bit_zero 64 5).symm.trans y
omit mk in
/-- The bodies of zeros have the shape of their type and zero tops; the group's has a zero key and zero siblings. -/
theorem zero_body (rc : T.P.RC = 0) {g a : (bytes (car T V)).Rec} (ig : g.id = .grp) (ia : a.id = .app) :
    let b := sl T V w0 r [g, a] 0 0; let b' := sl T V w0 r [g, a] 1 0
    ((std T V).w.Shape .grp g.hd (some 0) (b.τ 0) ∧ rdS T.sy b.rt.2.1 = 0 ∧ bit b.rt.1.1 50 = false ∧ b.rt.2.2.2.map (·.1) = [z64, z64, z64]) ∧
    (std T V).w.Shape .app a.hd (some 0) (b'.τ 0) ∧ rdS T.sy b'.rt.2.1 = 0 := by
  obtain ⟨_, e⟩ := zero_slice T V w0 r rc [g, a] 0
  obtain ⟨_, e'⟩ := zero_slice T V w0 r rc [g, a] 1
  intro b b'
  rw [show b = _ from e, show b' = _ from e']
  have s := ((G T V w0 r).lay rfl).shows ig 0
  have s' := ((Ap T V w0 r).lay rfl).shows ia 0
  refine ⟨⟨(G T V w0 r).shape s.len s.y s.rt s.m 0 (Nat.zero_le _), (rd_seg _ _ _).trans (map_zero _), ?_, ?_⟩,
    (Ap T V w0 r).shape s'.len s'.y s'.rt s'.m 0 (Nat.zero_le _), (rd_seg _ _ _).trans (map_zero _)⟩
  · exact (congrArg (fun z => bit (z ++ g.hd.nx.1) 50) (byts_zero T (n := 16))).trans ((bit_left _ (by simp)).trans (bit_zero _ _))
  · have : ∀ {n} (u : Fin n → _) k, ((G T V w0 r).lay rfl).sib (fun _ => (0 : B)) u k = 0 := fun u k => funext fun o => by rw [Lay.sib]; split_ifs <;> rfl
    refine List.eq_replicate_iff (n := 3).2 ⟨(List.length_map _).trans ((List.length_map _).trans (List.length_zipIdx.trans (s.len 0 (Nat.zero_le _)))), fun u m => ?_⟩
    obtain ⟨_, m1, rfl⟩ := List.mem_map.1 m
    obtain ⟨_, m2, rfl⟩ := List.mem_map.1 m1
    obtain ⟨k, -, e⟩ := List.mem_map.1 (List.fst_mem_of_mem_zipIdx m2)
    exact (congrArg (hshB T.sy).symm (e.symm.trans (this _ k))).trans (hsh_zero T)
/-- The honest head does not collide with a body whose key and siblings are zero. -/
theorem head_zero (hd : Hd V) {hd' y t} (s : (std T V).w.Shape .grp hd' (some 0) (.first y t)) (k : bit t.1.1 50 = false) (z : t.2.2.2.map (·.1) = [z64, z64, z64]) :
    NoColl (cut T (V := V)) ((F T w0 r).hcalls .grp ((F T w0 r).hd .grp (bg T w0 r hd).y (bg T w0 r hd).rt) ++ (F T w0 r).calls .grp (.first y t)) := by
  have o := own_calls T w0 r mk (id := .grp) nofun s
  have o' := nc_sub (own_calls T w0 r mk (id := .grp) nofun (shape T w0 r hd 0)) (List.subset_append_left _ _)
  obtain ⟨⟨key, g, ν⟩, tp, j, ys⟩ := t
  obtain ⟨-, a, b, c, d, e1, -, rfl : g = 0⟩ := s
  obtain ⟨d1, rfl : j = 0⟩ := d rfl
  obtain ⟨y0, y1, y2, rfl⟩ := List.length_eq_three.1 d1
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at z
  obtain ⟨t1, m1⟩ := head_marks T w0 r mk (c := some 0) (ν := 0) (y0 := (s1, 0)) (y1 := (s1, 0)) (y2 := (s1, 0)) (key := k1.1 ++ hd.nx.1) (out := hd.outer.1)
    (rw := (mix T V ((std T V).w.rtc (hd.rk.1, (bg T w0 r hd).rt.2.1))).1) ⟨by simp, wd_len _, wd_len _⟩
  obtain ⟨-, m2⟩ := head_marks T w0 r mk (c := y.2.2) (key := key) (out := y.1) (ν := ν) (y0 := y0) (y1 := y1) (y2 := y2) (rw := (mix T V ((std T V).w.rtc (y.2.1, tp))).1) ⟨e1, a, wd_len _⟩
  rw [bit_left _ (by simp), show bit k1.1 50 = true from (bit_le _ _ _ (by omega)).trans (by decide), show bit s1.1 3 = true from (bit_le _ _ _ (by omega)).trans (by decide)] at m1
  rw [show bit key 50 = false from k, z.1, z.2.1, z.2.2, show bit z64.1 3 = false from bit_zero _ _] at m2
  have x : ∀ u ∈ (F T w0 r).hcalls .grp ((F T w0 r).hd .grp (bg T w0 r hd).y (bg T w0 r hd).rt),
      ∀ v ∈ (F T w0 r).calls .grp (.first y ((key, 0, ν), tp, 0, [y0, y1, y2])), cut T (V := V) u ≠ cut T (V := V) v := fun u p v q e => by
    rcases List.mem_append.1 q with q | q
    · have p1 := m1 ▸ List.mem_map_of_mem (f := mark T (V := V)) p
      have q1 := m2 ▸ List.mem_map_of_mem (f := mark T (V := V)) q
      rw [cut_mark T u v e] at p1
      revert p1 q1; cases mark T (V := V) v <;> simp
    · have p1 := t1 ▸ List.mem_map_of_mem (f := tag (mix T V)) p
      rw [cut_tag T u v e, List.mem_singleton.1 q] at p1
      exact absurd ((rt_tag T (V := V) mk ⟨b, c⟩) ▸ p1) (by decide)
  intro u p v q e
  rcases List.mem_append.1 p with p | p <;> rcases List.mem_append.1 q with q | q
  exacts [o' u p v q e, absurd e (x u p v q), absurd e.symm (x v q u p), o u p v q e]
end MergedToy
