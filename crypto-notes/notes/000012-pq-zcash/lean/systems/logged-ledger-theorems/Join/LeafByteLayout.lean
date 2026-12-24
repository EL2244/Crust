import Join.NodeByteLayout
/-! The layout of a leaf's body (group or approval) in the byte digest format: c_1, rt, ms, c_i, sheaf calls, salted columns. -/
open Finset Classical
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
namespace LoggedLedger.Frame
open TapeTheorems TapeTheorems.NodeRounds TapeTheorems.CompiledLine TapeTheorems.CompiledLine.Car
variable {B K : Type} [Field B] [Field K] [Algebra F2 B] [Algebra F2 K] [Algebra B K] [IsScalarTower F2 B K] (sy : Byte × Byte ≃ B)
  {p : St B K (Fin 68) (Fin 4) → St B K (Fin 68) (Fin 4)} {C : Car} (D : Std C)
theorem le_split : ∀ (s : Str) (k a), le (s.length + k) (val s + 256 ^ s.length * a) = s ++ le k a
  | [], k, a => by simp [val]
  | b :: s, k, a => by
    rw [List.length_cons, Nat.add_right_comm, le, val, pow_succ', mul_assoc, add_assoc, ← mul_add, Nat.add_mul_div_left _ _ (by norm_num),
      Nat.div_eq_of_lt b.2, zero_add, le_split s]
    exact congrArg (· :: _) (Fin.ext (by simp [Nat.mod_eq_of_lt b.2]))
/-- What follows m symbols of fields: fill, the word w, padding. -/
def Std.tl (m w : ℕ) : Str := zero (D.fill (2 * m)) ++ le 7 w ++ padB 31 (2 * m + D.fill (2 * m) + 7)
def Std.fl (m : ℕ) : ℕ := m + (D.tl m 0).length / 2
theorem Std.fl_whole (m) : Whole (D.fl m) := by
  unfold Whole Std.fl Std.tl; rw [padB_eq_fast, Fast.padB]; split_ifs <;> simp <;> omega
def Std.fr {V : Type} (t : List (V ⊕ B)) (w : ℕ) : List (V ⊕ B) := t ++ cs sy (D.tl t.length w)
variable {V : Type} {t : List (V ⊕ B)} {w : ℕ}
@[simp] theorem Std.fr_len : (D.fr sy t w).length = D.fl t.length := by simp [Std.fr, Std.fl, Std.tl]
@[simp] theorem Std.fr_mem {v} : .inl v ∈ D.fr sy t w ↔ .inl v ∈ t := by simp [Std.fr]
theorem Std.fr_pw (h : Pw t) : Pw (D.fr sy t w) := h.app (cs_pw _ _) fun _ _ => cs_mem _ _ _
theorem Std.fr_eq {u : V → B} {g i L} (h : byts sy (spell u t) = L.flatten) :
    strB sy (D.w.fr g i L) = spell u (D.fr sy t (i + 2 ^ 51 * g)) := by
  have l : L.flatten.length = 2 * t.length := by rw [← h]; simp [spell]
  rw [Std.fr, spell_app, cs_spell, ← syms_byts sy, h, strB, Std.tl]
  simp only [Wire.fr, Fr.str, Wire.std, List.length_append, l, zero_len, le_len, List.append_assoc, add_assoc]
theorem hs_eq {X : Type} {u : X ⊕ Bool × Fin 32 → B} {b} (x : Wd 64) (h : ∀ o, u (.inr (b, o)) = hshB sy x o) :
    byts sy (spell u (hs X b)) = x.1 := by
  rw [spell, hs, List.map_ofFn]; exact (congrArg (fun f => byts sy (List.ofFn f)) (funext h)).trans (byts_rd sy x.2)
theorem cs_eq (u : V → B) (x : Wd 32) : byts sy (spell u (cs sy x.1)) = x.1 := by rw [cs_spell, byts_syms _ _ (by simp)]
variable (R : Kit (bytes C)) (hR : R.h = hB sy p) (id : C.Ty)
/-- A leaf type. Part 0 of round i is its text (tops, then messages after nx), parts 1-3 of round 0 are key, ports, pc, part 4 + k
is the nonce of step k; z, zc mark fixed zeros. -/
structure LeafFmt where
  nt : ℕ → ℕ
  (nO nI nS : ℕ)
  z : ℕ → ℕ → ℕ → Prop
  zc : ℕ → Prop
  node : D.node id = false ∧ R.leaf id
  eqs : D.fill 128 = 0 ∧ D.lO id = 2 * nO ∧ D.lI id = 2 * nI ∧ D.lS id = 2 * nS ∧ D.lC id = 2 * nt 0 ∧ ∀ i, D.lM id i = 32 + 2 * nt (i + 1)
  Q : Type
  [fQ : Fintype Q] [nQ : Nonempty Q]
  en : R.sys.Rec → Q → ℕ
  en_inj : ∀ r, r.id = id → Function.Injective (en r)
  en_pos : ∀ r p, r.id = id → (p ∈ R.sys.rpos r ↔ ∃ q, en r q = p)
  top : ℕ → Fin 32 → Dat (nt 0) (z 0 0)
  cap : ∀ rt r q o, rdS sy (R.cap id rt (en r q)).1 o.1 = rdS sy rt.2.1 (top (en r q) o).1
attribute [instance] LeafFmt.fQ LeafFmt.nQ
namespace LeafFmt
variable {sy D R id} (N : LeafFmt sy D R id)
def n : ℕ → ℕ → ℕ
  | i, 0 => N.nt i
  | 0, 1 => 16 | 0, 2 => N.nO | 0, 3 => N.nI
  | _, _ + 4 => 2
  | _, _ => 0
def zz (i b m : ℕ) : Prop := (i < R.sys.last id + 1 ∧ b < D.dep id + 4) → N.z i b m
abbrev X := Σ s : Fin (R.sys.last id + 1) × Fin (D.dep id + 4), Dat (N.n s.1 s.2) (N.zz s.1 s.2)
def ex (i b : ℕ) (m : Dat (N.n i b) (N.zz i b)) : N.X := ⟨(⟨i, (Classical.not_imp.mp m.2).1.1⟩, ⟨b, (Classical.not_imp.mp m.2).1.2⟩), m⟩
noncomputable def sg (i b : ℕ) : List ((N.X ⊕ Bool × Fin 32) ⊕ B) := seg (.inr 0) (.inl ∘ .inl ∘ N.ex i b)
noncomputable def by' (d : N.X → B) (i b : ℕ) : Str := byts sy (seg 0 (d ∘ N.ex i b))
@[simp] theorem sg_len (i b) : (N.sg i b).length = N.n i b := seg_len _ _
@[simp] theorem by_len (d i b) : (N.by' d i b).length = 2 * N.n i b := by simp [by']
theorem sg_eq (d e i b) : byts sy (spell (Sum.elim d e) (N.sg i b)) = N.by' d i b := congrArg _ (seg_spell _ _)
@[simp] theorem sg_mem {i b x} : .inl (.inl x) ∈ N.sg i b ↔ x.1.1 = i ∧ x.1.2 = b :=
  seg_mem.trans ⟨fun ⟨_, e⟩ => by cases e; exact ⟨rfl, rfl⟩, by rintro ⟨rfl, rfl⟩; exact ⟨x.2, rfl⟩⟩
@[simp] theorem sg_not {i b x} : .inl (.inr x) ∉ N.sg i b := fun m => nomatch seg_mem.mp m
theorem sg_pw (i b) : Pw (N.sg i b) := seg_pw fun _ _ e => by cases e; rfl
noncomputable def tb (r : R.sys.Rec) : ℕ → List ((N.X ⊕ Bool × Fin 32) ⊕ B)
  | 0 => D.fr sy (N.sg 0 1 ++ cs sy (D.nx r.hd).1 ++ (N.sg 0 2 ++ hs _ true)) (2 ^ 32 + (0 + 2 ^ 36 * D.g id r.hd) + 2 ^ 51 * 30)
  | i + 1 => D.fr sy (two _ []) ((i + 2) * 2 ^ 32 + 0 + 2 ^ 51 * 30)
noncomputable def tp (r : R.sys.Rec) : ℕ → ℕ → List ((N.X ⊕ Bool × Fin 32) ⊕ B)
  | 0, 0 => D.fr sy (N.sg 0 3 ++ N.sg 0 0) (5 * 2 ^ 40 + 0 + 2 ^ 51 * 31)
  | i + 1, 0 => D.fr sy (cs sy (D.nx r.hd).1 ++ N.sg (i + 1) 0) (6 * 2 ^ 40 + (i + 2) + 0 + 2 ^ 51 * 31)
  | _, _ + 1 => D.fr sy [] 0
noncomputable def tn (i k : ℕ) := two _ (N.sg i (k + 4) ++ cs sy (le 3 (7 * 2 ^ 8 + (i + 1) * 4 + (k + 1) + 2 ^ 19 * 31) ++ [159]))
noncomputable def nu (d : N.X → B) (i k : ℕ) : Nu := ⟨val (N.by' d i (k + 4)), (val_lt _).trans_eq (by cases i <;> simp [n])⟩
noncomputable def pl (r : R.sys.Rec) (d : N.X → B) (i : ℕ) (ys : List (Fin 32 → B)) : ℕ × List (Wd 64 × Nu) :=
  (D.plc id (some (R.pick id r.nv)), ys.zipIdx.map fun y => ((hshB sy).symm y.1, N.nu d i y.2))
theorem nd_eq (d : N.X → B) (i k) (x : Wd 64 × Wd 64) : strB sy (D.w.nd id i k (x, N.nu d i k)) =
    spell (Sum.elim d fun z : Bool × Fin 32 => cond z.1 (hshB sy x.2) (hshB sy x.1) z.2) (N.tn i k) := by
  refine Eq.trans (congrArg (strB sy) ?_) (two_eq sy d x.1 x.2 (D := 31)
    (s := N.by' d i (k + 4) ++ le 3 (7 * 2 ^ 8 + (i + 1) * 4 + (k + 1) + 2 ^ 19 * 31)) ?_)
  · have e : (N.by' d i (k + 4)).length = 4 := by cases i <;> simp [n]
    rw [← le_split, e]
    simp only [Wire.nd, Wire.std, N.node, cond_false, Wire.fr, Fr.str, Function.Embedding.refl_apply, List.flatten_cons, List.flatten_nil,
      List.append_nil, List.length_append, wd_len, N.eqs, zero, List.replicate_zero, List.append_assoc, nu]
    exact congrArg (fun w => (31, _ ++ (_ ++ le 7 w))) (by ring)
  · rw [spell_app, cs_spell, List.length_append, by_len, le_len, show N.n i (k + 4) = 2 by cases i <;> rfl, ← N.sg_eq d, List.append_assoc,
      syms_byts, padB_eq_fast]
    rfl
variable {r : R.sys.Rec} {d : N.X → B} {ys : ℕ → List (Fin 32 → B)} {b : R.sys.Body} (l : ∀ i ≤ R.sys.last id, (ys i).length = D.dep id)
  (hy : b.y = (N.by' d 0 2, N.by' d 0 3, some (R.pick id r.nv)))
  (h0 : b.rt = ((N.by' d 0 1 ++ (D.nx r.hd).1, D.g id r.hd, 0), N.by' d 0 0, N.pl r d 0 (ys 0)))
  (hm : ∀ i < R.sys.last id, b.m (i + 1) = (((D.nx r.hd).1 ++ N.by' d (i + 1) 0, 0), N.pl r d (i + 1) (ys (i + 1))))
section
include l hy h0 hm
theorem shape : ∀ i ≤ R.sys.last id, D.w.Shape id r.hd (some (R.pick id r.nv)) (b.τ i)
  | 0, x => by simp [Body.τ, Wire.Shape, Wire.At, Wire.std, hy, h0, N.eqs, N.node, n, pl, l _ x]
  | i + 1, x => ⟨shape i (by omega), by simp [round_τ (S := R.sys) b i, Wire.At, Wire.std, hm i x, N.eqs, N.node, n, pl, l _ x]⟩
include hR in
theorem climbs {i} (hi : i ≤ R.sys.last id) (g : (r.st i).d.1.length = 60 ∧ (r.st i).d.2 = 0) :
    (r.st i).d = D.w.D R.h id (b.τ i) ↔ rise (fun k => (blocks p).call (N.tn i k) d) 0 ((blocks p).fold (N.tb r) d
      (fun i => (blocks p).fold (N.tp r i) d 0 1) (i + 1)) (D.plc id (some (R.pick id r.nv))) (ys i) ∘ Fin.castAdd (n := 30) 2 =
      fun o => rdS sy (r.st i).d.1 o.1 := by
  have hh : ∀ {s t}, strB sy s = t → ∀ o, (blocks p).H t o = hshB sy (R.h s) o :=
    fun e o => by rw [← e, hR, hB, Equiv.apply_symm_apply]
  refine Fmt.climbs (Y := bytesB sy p D R hR) (F := Wire.fmt (S := (framed R D.w).sys) D.w) (c := some (R.pick id r.nv)) (nu := N.nu d)
    (tn := N.tn) (tb := N.tb r) (e := fun i => (blocks p).fold (N.tp r i) d 0 1) (ci := Fin.castAdd 2) (ys := ys) (d := d)
    (pos := fun _ => D.plc id (some (R.pick id r.nv))) (D.w.dig_inj id _)
    (fun i x => Wire.fit (S := (framed R D.w).sys) D.w (fun _ _ => rfl) _ (N.shape l hy h0 hm i x))
    (N.nd_eq d) ?_ (fun i x => ?_)
    (fun i x => by cases i; exacts [congrArg (·.2.2) h0, congrArg (·.2) (hm _ x)]) hi ?_ fun x => ?_
  · show strB sy (D.w.s0 id (b.rt.1, b.y.1, D.w.R R.h id (b.y.2.1, b.rt.2.1))) = _
    simp only [Wire.s0, Wire.R, show D.w.node id = false from N.node.1, cond_false, hy, h0]
    refine D.fr_eq sy ?_
    rw [spell_app, spell_app, spell_app, byts_app, byts_app, byts_app, sg_eq, sg_eq, cs_eq, hs_eq sy _ (hh (D.fr_eq sy
      (L := [N.by' d 0 3, N.by' d 0 0]) (by rw [spell_app, byts_app, sg_eq, sg_eq]; simp)))]
    simp [Wire.hb, Wire.rtc, Wire.std]
  · show strB sy (D.w.s1 R.h id (round (b.τ i)) (D.w.inp R.h id (b.τ i)) (D.w.Mh R.h id (round (b.τ i)) (b.m (i + 1)).1)) = _
    simp only [Wire.s1, Wire.Mh, show D.w.node id = false from N.node.1, cond_false, hm i x, round_τ (S := R.sys) b i, tot, Wire.hb, wd_len,
      if_true]
    refine D.fr_eq sy ?_
    rw [two, spell_app, spell_app, byts_app, byts_app, hs_eq sy (R.h (D.w.inp R.h id (b.τ i))) (fun _ => by cases i <;> rfl), hs_eq sy _
      (hh (D.fr_eq sy (L := [(D.nx r.hd).1 ++ N.by' d (i + 1) 0]) (by rw [spell_app, byts_app, sg_eq, cs_eq]; simp)))]
    simp [Wire.msc, Wire.std, spell, byts]
  · show (D.w.dig id _ _).2 = _
    simp [Wire.dig, Wire.std, N.node, l _ hi, g.2]
  · show (r.st i).d.1 = x.1.take (bif D.node id then 64 else 60) ↔ _
    have e : x.1.take 60 = byts sy (List.ofFn fun o : Fin 30 => rdS sy x.1 o) := by
      conv_lhs => rw [← byts_rd sy (n := 30 + 2) x.2, List.ofFn_add, byts_app, List.take_left' (by simp)]
      rfl
    rw [N.node.1, cond_false, e]
    exact ⟨fun a => funext fun o => by rw [a, rd_byts]; rfl, fun a => (byts_rd sy (n := 30) g.1).symm.trans (congrArg _ (congrArg _ a.symm))⟩
end
noncomputable abbrev lay : Lay (bytesB sy p D R hR) id where
  X := N.X
  XC := Fin 16 ⊕ Dat N.nS N.zc
  Q := N.Q
  nP _ := 1
  cap _ := D.dep id
  lb i := D.fl (if i = 0 then 64 + N.nO else 64)
  lp i k := D.fl (if k = 0 then (if i = 0 then N.nI else 16) + N.nt i else 0)
  ln _ _ := 68
  tb := N.tb
  tp := N.tp
  tn _ := N.tn
  len_eq r i k := by cases i <;> cases k <;> simp [tb, tp, tn, two, hs, n] <;> congr 1 <;> omega
  all r := by
    rintro ⟨⟨⟨i, hi⟩, b, hb⟩, m⟩
    refine ⟨i, Nat.le_of_lt_succ hi, ?_⟩
    rcases b with _ | _ | _ | _ | b
    iterate 4 cases i <;> first | exact m.1.elim0 | simp [tb, tp]
    exact .inr (.inr ⟨b, by omega, by simp [tn, two]⟩)
  tn_all _ _ _ := two_all
  Range r := ∀ i ≤ R.sys.last id, (r.st i).d.1.length = 60 ∧ (r.st i).d.2 = 0
  dep _ _ := D.dep id
  pos r _ := D.plc id (some (R.pick id r.nv))
  dep_le _ _ _ _ := le_rfl
  σ' := 30
  ci := Fin.castAdd 2
  cs r i o := rdS sy (r.st i).d.1 o
  port r d := (N.by' d 0 2, N.by' d 0 3, some (R.pick id r.nv))
  root r d ys := ((N.by' d 0 1 ++ (D.nx r.hd).1, D.g id r.hd, 0), N.by' d 0 0, N.pl r d 0 ys)
  msg r d i ys := (((D.nx r.hd).1 ++ N.by' d i 0, 0), N.pl r d i ys)
  D_eq r d ys b _ g l hy h0 hm i hi := N.climbs hR (fun i _ => l i) hy h0 (fun _ _ => hm _) hi (g i hi)
  leaf d := (⟨byts sy (List.ofFn (d ∘ .inl)), by simp⟩, byts sy (seg 0 (d ∘ .inr)))
  tl := D.fr sy (List.ofFn (.inl ∘ .inl) ++ seg (.inr 0) (.inl ∘ .inr)) (0 + 0 + 2 ^ 51 * 28)
  leaf_eq d := Eq.trans (congrArg (strB sy) (by simp [Wire.encLeaf, tot, Wire.std, N.node, N.eqs, -List.ofFn_succ])) (D.fr_eq sy
    (L := [byts sy (List.ofFn (d ∘ .inl)), byts sy (seg 0 (d ∘ .inr))]) (by
      rw [spell_app, byts_app, seg_spell, spell, List.map_ofFn]; exact congrArg₂ _ rfl (List.append_nil _).symm))
  all' x := (D.fr_mem sy).mpr (List.mem_append.mpr (x.rec (fun x => .inl (List.mem_ofFn.mpr ⟨x, rfl⟩)) fun x => .inr (seg_mem.mpr ⟨x, rfl⟩)))
  en := N.en
  en_inj := N.en_inj
  en_pos := N.en_pos
  top p o := N.ex 0 0 ⟨(N.top p o).1, fun x => (N.top p o).2 (x (by omega))⟩
  top_eq r d ys q _ _ _ := funext fun o => (N.cap _ r q o).trans ((congrFun (rd_seg sy d _) _).trans (by
    rw [segL, LinearMap.pi_apply, dif_pos ⟨(N.top _ o).1.2, fun x => (N.top _ o).2 (x (by omega))⟩]; rfl))
noncomputable def neat : (N.lay hR).Neat where
  grow := false
  whole i k := ⟨D.fl_whole _, D.fl_whole _, ⟨Nat.succ_pos _, dvd_rfl⟩, (D.fr_len sy).symm ▸ D.fl_whole _,
    by simp [Whole, bytesB, N.node, two, hs, tail, padB_eq_fast, Fast.padB, N.eqs]⟩
  mono := nofun
  pre := nofun
  lx _ r i o := by
    rw [tk, show (N.lay hR).tb r (i + 1) = hs _ false ++ _ from List.append_assoc _ _ _, List.getD_append _ _ _ _ (by simp [hs]), hs,
      List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]
  once r i k := ⟨Pw.once (by
      cases i
      exacts [D.fr_pw _ (((N.sg_pw _ _).app (cs_pw _ _) fun _ _ => cs_mem _ _ _).app ((N.sg_pw _ _).app (hs_pw _ _) (by
        rintro (x | x) <;> simp [hs_mem])) (by rintro (x | x) <;> simp +contextual [hs_mem])), D.fr_pw _ (two_pw .nil nofun)]),
    Pw.once (by
      cases i <;> cases k
      exacts [D.fr_pw _ ((N.sg_pw _ _).app (N.sg_pw _ _) (by rintro (x | x) <;> simp +contextual)), D.fr_pw _ .nil,
        D.fr_pw _ ((cs_pw _ _).app (N.sg_pw _ _) (by simp)), D.fr_pw _ .nil]),
    (two_pw ((N.sg_pw _ _).app (cs_pw _ _) fun _ _ => cs_mem _ _ _) (by simp)).once,
    (D.fr_pw _ (Pw.app (List.pairwise_ofFn.mpr fun a b l v x y => by cases x; cases y; exact l.false) (seg_pw Sum.inr_injective) fun v a b => by
      obtain ⟨_, rfl⟩ := seg_mem.mp b; obtain ⟨_, ⟨⟩⟩ := List.mem_ofFn.mp a)).once, (two_pw (cs_pw _ _) fun _ => cs_mem _ _ _).once⟩
  own _ x := if x.1.2.1 % 3 = 0 ∧ x.1.2.1 < 4 then (0, x.1.1, 0) else (1, x.1.1, x.1.2 - 3)
  own_eq r x i k := ⟨by cases i <;> simp +contextual [tb, two, hs_mem, or_imp], by cases i <;> cases k <;> simp +contextual [tp, or_imp],
    by simp +contextual [tn, two, hs_mem]⟩
  ci := Fin.castAdd_injective 30 2
end LeafFmt
end LoggedLedger.Frame
