import Join.SlotCensus
import Join.LayoutHypotheses
import Join.ByteDigestFormat
import Standards.Rfc9861.Lemmas
/-! h on bytes as a sponge on symbols, and the layout of a node's body in the byte digest format: ONE growing string. -/
open Finset Classical
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
namespace LoggedLedger.Frame
open TapeTheorems TapeTheorems.NodeRounds TapeTheorems.CompiledLine TapeTheorems.CompiledLine.Car
variable {B K : Type} [Field B] [Field K] [Algebra F2 B] [Algebra F2 K] [Algebra B K] [IsScalarTower F2 B K] (sy : Byte × Byte ≃ B)
def syms : Str → List B
  | a :: b :: s => sy (a, b) :: syms s
  | _ => []
def byts (l : List B) : Str := l.flatMap fun x => [(sy.symm x).1, (sy.symm x).2]
theorem syms_byts (l : List B) (s) : syms sy (byts sy l ++ s) = l ++ syms sy s := by
  induction l with
  | nil => rfl
  | cons a l ih => exact congrArg₂ _ (sy.apply_symm_apply a) ih
theorem byts_app (l l' : List B) : byts sy (l ++ l') = byts sy l ++ byts sy l' := List.flatMap_append
@[simp] theorem byts_len (l : List B) : (byts sy l).length = 2 * l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => exact congrArg (· + 2) ih
@[simp] theorem syms_len : ∀ s, (syms sy s).length = s.length / 2
  | [] => rfl
  | [_] => by simp [syms]
  | _ :: _ :: s => by simp only [syms, List.length_cons, syms_len s]; omega
theorem byts_syms : ∀ s : Str, s.length % 2 = 0 → byts sy (syms sy s) = s
  | [], _ => rfl
  | a :: b :: s, h => by
    show _ :: _ :: byts sy _ = _
    rw [sy.symm_apply_apply, byts_syms s (by simp only [List.length_cons] at h; omega)]
/-- What TurboSHAKE256 of RFC 9861 appends to a message of n bytes. -/
@[irreducible] def padB (D : Byte) (n : ℕ) : Str := ((Standards.Rfc9861.pad 136 (.replicate n 0) (.ofFin D)).drop n).map (·.toFin)
/-- The domain byte, zeros, and a last bit, up to a whole block of 136 bytes. -/
def Fast.padB (D : Byte) (n : ℕ) : Str := if n % 136 = 135 then [D + 128] else D :: zero (134 - n % 136) ++ [128]
@[csimp] theorem padB_eq_fast : @padB = @Fast.padB := funext₂ fun D n => by
  rw [padB, Standards.Rfc9861.pad_eq, List.drop_left' (by simp), List.length_replicate, Standards.val_mod, Fast.padB]
  split_ifs with h
  · rw [show ((-(n + 1) : ℤ) % (136 : ℕ)).toNat = 0 by omega]
    exact congrArg (fun x => [x]) ((by decide +kernel : ∀ D : Byte, (BitVec.ofFin (w := 8) D ^^^ 0x80).toFin = D + 128) D)
  · rw [show ((-(n + 1) : ℤ) % (136 : ℕ)).toNat = 134 - n % 136 + 1 by omega]
    simp [Standards.Rfc9861.ending, zero]
def strB (x : Byte × Str) : List B := syms sy (x.2 ++ padB x.1 x.2.length)
def rdS (s : Str) (n : ℕ) : B := (syms sy s).getD n 0
theorem rd_byts {n} (f : Fin n → B) (m : Fin n) : rdS sy (byts sy (List.ofFn f)) m = f m := by
  rw [rdS, ← List.append_nil (byts _ _), syms_byts]; simp [syms]
theorem byts_rd {s : Str} {n} (h : s.length = 2 * n) : byts sy (List.ofFn fun m : Fin n => rdS sy s m) = s := by
  refine Eq.trans (congrArg _ (List.ext_getElem (by simp [h]) fun i _ l => ?_)) (byts_syms sy s (by omega))
  simp [rdS, List.getElem?_eq_getElem l]
def hshB : Wd 64 ≃ (Fin 32 → B) :=
  ⟨fun w o => rdS sy w.1 o, fun f => ⟨byts sy (List.ofFn f), by simp⟩, fun w => Subtype.ext (byts_rd sy w.2), fun f => funext (rd_byts sy f)⟩
variable (p : St B K (Fin 68) (Fin 4) → St B K (Fin 68) (Fin 4))
def hB (x : Byte × Str) : Wd 64 := (hshB sy).symm ((blocks p).H (strB sy x))
/-! Templates -/
def Pw {V : Type} (t : List (V ⊕ B)) : Prop := t.Pairwise fun a b => ∀ v, a = .inl v → b ≠ .inl v
theorem Pw.once {V : Type} {t : List (V ⊕ B)} (h : Pw t) : Once t := fun n n' v a b => by
  have k : ∀ n, tk t n = .inl v → ∃ l, t[n]'l = .inl v := fun n a => by
    by_cases l : n < t.length
    exacts [⟨l, (List.getD_eq_getElem _ _ l).symm.trans a⟩, nomatch (List.getD_eq_default _ _ (not_lt.mp l)).symm.trans a]
  obtain ⟨l, a⟩ := k n a
  obtain ⟨l', b⟩ := k n' b
  exact le_antisymm (not_lt.mp fun x => List.pairwise_iff_getElem.mp h _ _ _ _ x v b a)
    (not_lt.mp fun x => List.pairwise_iff_getElem.mp h _ _ _ _ x v a b)
theorem Pw.app {V : Type} {t t' : List (V ⊕ B)} (h : Pw t) (h' : Pw t') (d : ∀ v, .inl v ∈ t → .inl v ∉ t') : Pw (t ++ t') :=
  List.pairwise_append.mpr ⟨h, h', fun _ a _ b v x y => d v (x ▸ a) (y ▸ b)⟩
def cs {V : Type} (s : Str) : List (V ⊕ B) := (syms sy s).map .inr
theorem cs_pw {V : Type} (s) : Pw (cs sy (V := V) s) := List.pairwise_map.mpr (List.pairwise_of_forall nofun)
@[simp] theorem cs_mem {V : Type} (s) (v : V) : .inl v ∉ cs sy s := by simp [cs]
@[simp] theorem cs_spell {V : Type} (u : V → B) (s) : spell u (cs sy s) = syms sy s := by simp [cs, spell, Function.comp_def]
@[simp] theorem cs_len {V : Type} (s) : (cs sy (V := V) s).length = s.length / 2 := by simp [cs]
theorem spell_app {V : Type} (u : V → B) (t t') : spell u (t ++ t') = spell u t ++ spell u t' := List.map_append
/-- n symbols, those at z fixed to 0. -/
abbrev Dat (n : ℕ) (z : ℕ → Prop) := {m : Fin n // ¬ z m}
noncomputable def seg {α : Type} {n z} (o : α) (e : Dat n z → α) : List α := List.ofFn fun m => if h : z m then o else e ⟨m, h⟩
variable {n : ℕ} {z : ℕ → Prop} {V : Type}
@[simp] theorem seg_len {α : Type} (o : α) (e : Dat n z → α) : (seg o e).length = n := List.length_ofFn
theorem seg_mem {e : Dat n z → V} {v} : Sum.inl v ∈ seg (.inr (0 : B)) (.inl ∘ e) ↔ ∃ x, e x = v := by
  refine List.mem_ofFn.trans ⟨fun ⟨m, h⟩ => ?_, fun ⟨x, h⟩ => ⟨x.1, (dif_neg x.2).trans (congrArg _ h)⟩⟩
  split_ifs at h; exact ⟨_, Sum.inl.inj h⟩
theorem seg_pw {e : Dat n z → V} (i : Function.Injective e) : Pw (seg (.inr (0 : B)) (.inl ∘ e)) :=
  List.pairwise_ofFn.mpr fun a b l v x y => by
    split_ifs at x y; exact l.ne (congrArg Subtype.val (i (Sum.inl.inj (x.trans y.symm))))
theorem seg_spell (u : V → B) (e : Dat n z → V) : spell u (seg (.inr 0) (.inl ∘ e)) = seg 0 (u ∘ e) := by
  rw [spell, seg, List.map_ofFn]; exact congrArg _ (funext fun m => by dsimp only [Function.comp]; split_ifs <;> rfl)
noncomputable def segL (e : Dat n z → V) : (V → B) →ₗ[B] ℕ → B :=
  LinearMap.pi fun m => if h : m < n ∧ ¬ z m then LinearMap.proj (e ⟨⟨m, h.1⟩, h.2⟩) else 0
theorem rd_seg (u : V → B) (e : Dat n z → V) : rdS sy (byts sy (seg 0 (u ∘ e))) = segL e u := funext fun m => by
  rw [segL, LinearMap.pi_apply]
  by_cases l : m < n
  · refine (rd_byts sy _ ⟨m, l⟩).trans ?_
    by_cases x : z m <;> simp [x, l]
  · rw [dif_neg fun x => l x.1]; exact List.getD_eq_default _ _ (by simp; omega)
def hs (X : Type) (b : Bool) : List ((X ⊕ Bool × Fin 32) ⊕ B) := List.ofFn fun o => .inl (.inr (b, o))
theorem hs_mem {X : Type} {b v} : Sum.inl v ∈ hs (B := B) X b ↔ ∃ o, .inr (b, o) = v := by simp only [hs, List.mem_ofFn, Sum.inl.injEq]
theorem hs_pw (X b) : Pw (hs (B := B) X b) := List.pairwise_ofFn.mpr fun a b l v x y => by cases x; cases y; exact l.false
theorem hs_spell {X : Type} (d : X → B) (x y : Wd 64) (b) : byts sy (spell (Sum.elim d fun z : Bool × Fin 32 =>
    cond z.1 (hshB sy y) (hshB sy x) z.2) (hs X b)) = (cond b y x).1 := by
  rw [spell, hs, List.map_ofFn]; cases b; exacts [byts_rd sy x.2, byts_rd sy y.2]
/-- A call on two hashes and a tail. -/
def two (X : Type) (t : List ((X ⊕ Bool × Fin 32) ⊕ B)) := hs X false ++ (hs X true ++ t)
theorem two_all {X t} (z) : .inl (.inr z) ∈ two (B := B) X t := by
  rcases z with ⟨_ | _, o⟩ <;> simp [two, hs_mem]
theorem two_pw {X t} (h : Pw t) (n : ∀ z, .inl (.inr z) ∉ t) : Pw (two (B := B) X t) :=
  (hs_pw _ _).app ((hs_pw _ _).app h fun v a => by obtain ⟨_, rfl⟩ := hs_mem.mp a; exact n _) fun v a => by
    obtain ⟨_, rfl⟩ := hs_mem.mp a; simp [hs_mem, n]
theorem two_eq {X : Type} (d : X → B) (x y : Wd 64) {D s t} (h : spell (Sum.elim d fun z : Bool × Fin 32 =>
    cond z.1 (hshB sy y) (hshB sy x) z.2) t = syms sy (s ++ padB D (128 + s.length))) : strB sy (D, x.1 ++ (y.1 ++ s)) =
    spell (Sum.elim d fun z : Bool × Fin 32 => cond z.1 (hshB sy y) (hshB sy x) z.2) (two X t) := by
  rw [two, spell_app, spell_app, h, ← syms_byts sy, ← syms_byts sy, hs_spell, hs_spell, strB]
  simp [← add_assoc]
/-- The arguments of Wire.std. -/
structure Std (C : Car) where
  node : C.Ty → Bool
  fill : ℕ → ℕ
  (gap lM : C.Ty → ℕ → ℕ)
  mid : C.Ty → ℕ → Str
  (cgap lO lI lC lS dep : C.Ty → ℕ)
  plc : C.Ty → Option C.Sl → ℕ
  nx : C.Hd → Wd 32
  g : C.Ty → C.Hd → Fin 16
variable {C : Car} (D : Std C)
abbrev Std.w := Wire.std C D.node D.fill D.gap D.lM D.mid D.cgap D.lO D.lI D.lC D.lS D.dep D.plc D.nx D.g
variable (R : Kit (bytes C)) (hR : R.h = hB sy p)
def tail (D : Byte) (s : Str) : Str := s ++ padB D (128 + s.length)
noncomputable def bytesB : Bytes (framed R D.w).sys (blocks p) where
  str := strB sy
  hsh := hshB sy
  h_eq s := (congrArg (fun h => hshB sy (h s)) hR).trans (Equiv.apply_symm_apply _ _)
  tc id k := two _ (cs sy (bif D.node id then tail 18 [] else tail 31 (zero (D.fill 128) ++ le 7 (k + 1 + 0 + 2 ^ 51 * 29))))
  tc_eq id k x := by
    show strB sy (bif D.node id then _ else _) = _
    cases D.node id <;> refine Eq.trans ?_ (two_eq sy _ x.1 x.2 (cs_spell sy _ _)) <;> simp [Wire.fr, Fr.str, Wire.std]
  tc_all _ _ := two_all
variable (id : C.Ty)
/-- A node type: nb i blocks for message i, cb for a column, zeros at z, zc; where the columns and tops are. -/
structure NodeFmt where
  nb : ℕ → ℕ
  cb : ℕ
  z : ℕ → ℕ → Prop
  zc : ℕ → Prop
  pos : 0 < cb ∧ ∀ i, 0 < nb i
  node : D.node id = true
  eqs : D.cgap id = 0 ∧ D.lO id = 0 ∧ D.lI id = 0 ∧ D.lS id = 2 * (68 * cb - 4) ∧ D.lC id = 2 * (68 * nb 0 - 4) ∧
    ∀ i, D.gap id i = 0 ∧ D.mid id i = tail 19 [] ∧ D.lM id i = 2 * (68 * nb (i + 1) - 4)
  Q : Type
  [fQ : Fintype Q] [nQ : Nonempty Q]
  en : R.sys.Rec → Q → ℕ
  en_inj : ∀ r, r.id = id → Function.Injective (en r)
  en_pos : ∀ r p, r.id = id → (p ∈ R.sys.rpos r ↔ ∃ q, en r q = p)
  top : ℕ → Fin 32 → Dat (68 * nb 0 - 4) (z 0)
  cap : ∀ rt r q o, rdS sy (R.cap id rt (en r q)).1 o.1 = rdS sy rt.2.1 (top (en r q) o).1
attribute [instance] NodeFmt.fQ NodeFmt.nQ
namespace NodeFmt
variable {sy D R id} (N : NodeFmt sy D R id)
abbrev X := Σ i : Fin (R.sys.last id + 1), Dat (68 * N.nb i - 4) (N.z i)
noncomputable def sg {α : Type} (o : α) (d : N.X → α) (i : ℕ) : List α := if h : i < _ then seg o fun m => d ⟨⟨i, h⟩, m⟩ else []
def ex {i : ℕ} (h : i < R.sys.last id + 1) (m : Dat (68 * N.nb i - 4) (N.z i)) : N.X ⊕ Bool × Fin 32 := .inl ⟨⟨i, h⟩, m⟩
noncomputable def rnd (i : ℕ) : List ((N.X ⊕ Bool × Fin 32) ⊕ B) :=
  if i < R.sys.last id + 1 then N.sg (.inr 0) (.inl ∘ .inl) i ++ cs sy (tail 19 []) else []
/-- Messages 0..i, each with its padding. -/
noncomputable def tb : ℕ → List ((N.X ⊕ Bool × Fin 32) ⊕ B)
  | 0 => N.rnd 0
  | i + 1 => tb i ++ N.rnd (i + 1)
theorem rnd_len (i) : (N.rnd i).length = if i < R.sys.last id + 1 then 68 * N.nb i else 0 := by
  unfold rnd sg; have := N.pos.2 i; split_ifs <;> simp [tail, padB_eq_fast, Fast.padB]; omega
theorem rnd_mem {i v} : .inl v ∈ N.rnd i ↔ ∃ x : N.X, x.1 = i ∧ .inl x = v := by
  unfold rnd sg; split_ifs with h
  · rw [List.mem_append, or_iff_left (cs_mem _ _ _)]
    exact (seg_mem (e := N.ex h)).trans ⟨fun ⟨_, e⟩ => ⟨_, rfl, e⟩, by rintro ⟨x, rfl, e⟩; exact ⟨_, e⟩⟩
  · exact ⟨nofun, fun ⟨x, e, _⟩ => absurd (e ▸ x.1.2) h⟩
theorem tb_mem {v} : ∀ {i}, .inl v ∈ N.tb i ↔ ∃ x : N.X, x.1 ≤ i ∧ .inl x = v
  | 0 => by simp only [tb, rnd_mem, Nat.le_zero]
  | i + 1 => by simp only [tb, List.mem_append, tb_mem, rnd_mem, Nat.le_succ_iff, or_and_right, exists_or]
theorem tb_pw : ∀ i, Pw (N.tb i) := by
  have k : ∀ i, Pw (N.rnd i) := fun i => by
    unfold rnd sg; split_ifs with h
    exacts [(seg_pw (e := N.ex h) fun _ _ e => by cases e; rfl).app (cs_pw _ _) fun _ _ => cs_mem _ _ _, .nil]
  refine Nat.rec (k 0) fun i ih => ih.app (k _) fun v a b => ?_
  obtain ⟨x, l, rfl⟩ := N.tb_mem.mp a
  obtain ⟨_, e, ⟨⟩⟩ := N.rnd_mem.mp b
  omega
noncomputable def pl (r : R.sys.Rec) (i : ℕ) (ys : List (Fin 32 → B)) : ℕ × List (Wd 64 × Nu) :=
  ((r.st i).d.2.2, ys.zipIdx.map fun y => ((hshB sy).symm y.1, 0))
variable {p} {r : R.sys.Rec} {d : N.X → B} {ys : ℕ → List (Fin 32 → B)} {b : R.sys.Body} (hy : b.y = ([], [], none))
  (h0 : b.rt = (([], 0, 0), byts sy (N.sg 0 d 0), pl (sy := sy) r 0 (ys 0)))
  (hm : ∀ i < R.sys.last id, b.m (i + 1) = ((byts sy (N.sg 0 d (i + 1)), 0), pl (sy := sy) r (i + 1) (ys (i + 1))))
theorem sg_len {i} (h : i ≤ R.sys.last id) : (byts sy (N.sg 0 d i)).length = 2 * (68 * N.nb i - 4) := by
  rw [sg, dif_pos (Nat.lt_succ_of_le h), byts_len, seg_len]
section
include hy h0 hm
theorem shape (hd) : ∀ i ≤ R.sys.last id, D.w.Shape id hd none (b.τ i)
  | 0, l => by simp [Body.τ, Wire.Shape, Wire.At, Wire.std, hy, h0, N.eqs, N.node, N.sg_len l, -byts_len]
  | i + 1, l => ⟨shape hd i (by omega), by simp [round_τ (S := R.sys) b i, Wire.At, Wire.std, hm i l, N.eqs, N.node, N.sg_len l, -byts_len]⟩
theorem grows (h e) : ∀ i ≤ R.sys.last id, ∃ s, D.w.inp h id (b.τ i) = (19, s) ∧ s.length % 136 = 128 ∧
    s ++ tail 19 [] = byts sy (spell (Sum.elim d e) (N.tb i)) := by
  have k : ∀ i ≤ R.sys.last id, byts sy (spell (Sum.elim d e) (N.rnd i)) = byts sy (N.sg 0 d i) ++ tail 19 [] := fun i l => by
    have l := Nat.lt_succ_of_le l
    rw [rnd, if_pos l, spell_app, byts_app, cs_spell, byts_syms _ _ (by rw [tail, padB_eq_fast]; rfl), sg, sg, dif_pos l, dif_pos l]
    exact congrArg (byts sy · ++ tail 19 []) (seg_spell _ (N.ex l))
  intro i
  induction i with
  | zero => exact fun l => ⟨_, by simp [Body.τ, Wire.inp, Wire.s0, Wire.R, Wire.std, hy, h0, N.eqs, N.node, zero],
      by have := N.pos.2 0; rw [N.sg_len l]; omega, (k 0 l).symm⟩
  | succ i ih =>
    intro l
    obtain ⟨s, a, c, f⟩ := ih (by omega)
    refine ⟨s ++ tail 19 [] ++ byts sy (N.sg 0 d (i + 1)), ?_, ?_, by rw [tb, spell_app, byts_app, k _ l, ← f, List.append_assoc]⟩
    · rw [Body.τ, Wire.inp, a]
      simp [round_τ (S := R.sys) b i, Wire.s1, Wire.Mh, tot, Wire.std, hm i l, N.eqs, N.node, N.sg_len l, -byts_len, zero]
    · have := N.pos.2 (i + 1)
      rw [List.length_append, List.length_append, N.sg_len l, tail, padB_eq_fast]; show (_ + 8 + _) % _ = _; omega
theorem spelt (i) (l : i ≤ R.sys.last id) (e) :
    (bytesB sy p D R hR).Is ((Wire.fmt (S := (framed R D.w).sys) D.w).inp id (b.τ i)).1 (N.tb i) d e := by
  obtain ⟨s, a, c, f⟩ := N.grows hy h0 hm R.h (fun z => cond z.1 e.2 e.1 z.2) i l
  refine Eq.trans (b := strB sy (19, s)) (congrArg (strB sy) (Eq.trans (by cases i <;> rfl) a)) ?_
  rw [strB, show padB 19 s.length = tail 19 [] by simp [tail, padB_eq_fast, Fast.padB, c], f, ← List.append_nil (byts _ _), syms_byts]
  exact List.append_nil _
include hR in
theorem climbs {i} (hi : i ≤ R.sys.last id) (l : (ys i).length = (r.st i).d.2.1) (g : (r.st i).d.1.length = 64) (e) :
    (r.st i).d = D.w.D R.h id (b.τ i) ↔ rise (fun _ => (blocks p).call (two _ (cs sy (tail 20 []))) d) 0
      ((blocks p).fold N.tb d e (i + 1)) (r.st i).d.2.2 (ys i) ∘ _root_.id = fun o => rdS sy (r.st i).d.1 o.1 := by
  refine Fmt.climbs (Y := bytesB sy p D R hR) (F := Wire.fmt (S := (framed R D.w).sys) D.w) (c := none) (nu := fun _ _ => (0 : Nu))
    (tn := fun _ _ => two _ (cs sy (tail 20 []))) (pos := fun i => (r.st i).d.2.2) (D.w.dig_inj id none)
    (fun i l => Wire.fit (S := (framed R D.w).sys) D.w (fun _ _ => rfl) _ (N.shape hy h0 hm r.hd i l))
    (fun i k x => Eq.trans (congrArg (strB sy) ?_) (two_eq sy d x.1 x.2 (cs_spell sy _ _))) (N.spelt hR hy h0 hm 0 (Nat.zero_le _) _)
    (fun i l => N.spelt hR hy h0 hm _ l _)
    (fun i l => by cases i; exacts [congrArg (·.2.2) h0, congrArg (·.2) (hm _ l)]) hi ?_ fun x => ?_
  · show D.w.nd id i k _ = _
    simp [Wire.nd, Wire.std, tot, N.node]
  · show (D.w.dig id none _).2 = _
    simp [Wire.dig, Wire.std, N.node, l]
  · refine Iff.trans ?_ ((hshB sy).injective.eq_iff (b := ⟨_, g⟩)).symm
    show _ = x.1.take (bif D.node id then 64 else 60) ↔ _
    rw [N.node, cond_true, List.take_of_length_le x.2.le, Subtype.ext_iff, eq_comm]; rfl
end
noncomputable abbrev lay : Lay (bytesB sy p D R hR) id where
  X := N.X
  XC := Dat (68 * N.cb - 4) N.zc
  Q := N.Q
  nP _ := 0
  cap _ := 8
  lb i := (N.tb i).length
  lp _ _ := 68
  ln _ _ := 68
  tb _ := N.tb
  tp _ _ _ := cs sy (zero 136)
  tn _ _ _ := two _ (cs sy (tail 20 []))
  len_eq _ _ _ := ⟨rfl, by simp, by simp [two, hs, tail, padB_eq_fast, Fast.padB]⟩
  all _ x := ⟨_, le_rfl, .inl (N.tb_mem.mpr ⟨x, Nat.le_of_lt_succ x.1.2, rfl⟩)⟩
  tn_all _ _ _ := two_all
  Range r := ∀ i ≤ R.sys.last id, (r.st i).d.2.1 ≤ 8 ∧ (r.st i).d.1.length = 64
  dep r i := (r.st i).d.2.1
  pos r i := (r.st i).d.2.2
  dep_le _ i h l := (h i l).1
  σ' := 32
  ci := _root_.id
  cs r i o := rdS sy (r.st i).d.1 o
  port _ _ := ([], [], none)
  root r d ys := (([], 0, 0), byts sy (N.sg 0 d 0), pl (sy := sy) r 0 ys)
  msg r d i ys := ((byts sy (N.sg 0 d i), 0), pl (sy := sy) r i ys)
  D_eq r d ys b _ g l hy h0 hm i hi := N.climbs hR hy h0 (fun _ _ => hm _) hi (l i) (g i hi).2 _
  leaf d := (⟨zero 32, zero_len _⟩, byts sy (seg 0 d))
  tl := seg (.inr 0) (.inl ∘ _root_.id) ++ cs sy (tail 17 [])
  leaf_eq d := by
    have := N.pos.1
    refine Eq.trans (b := strB sy (17, byts sy (seg 0 d))) (congrArg _ (by simp [Wire.encLeaf, tot, Wire.std, N.node, N.eqs, zero])) ?_
    rw [spell_app, seg_spell, cs_spell, strB, syms_byts, tail, padB_eq_fast, Fast.padB, Fast.padB]
    simp only [byts_len, seg_len, show 2 * (68 * N.cb - 4) % 136 = 128 by omega]; rfl
  all' x := List.mem_append_left _ (seg_mem.mpr ⟨x, rfl⟩)
  en := N.en
  en_inj := N.en_inj
  en_pos := N.en_pos
  top p o := ⟨0, N.top p o⟩
  top_eq r d ys q _ _ _ := funext fun o => (N.cap _ r q o).trans ((rd_byts sy _ _).trans (dif_neg (N.top _ o).2))
noncomputable def neat : (N.lay hR).Neat where
  grow := true
  whole i k := ⟨by
      have a := fun i => N.rnd_len i
      induction i with
      | zero => have := N.pos.2 0; rw [Whole, show (N.lay hR).lb 0 = _ from a 0, if_pos (Nat.succ_pos _)]; omega
      | succ i ih => have := a (i + 1); simp only [Whole, tb, List.length_append] at *; split_ifs at this <;> omega,
    ⟨Nat.succ_pos _, dvd_rfl⟩, ⟨Nat.succ_pos _, dvd_rfl⟩, by have := N.pos.1; simp [Whole, tail, padB_eq_fast, Fast.padB]; omega, by simp [Whole, bytesB, N.node, two, hs, tail, padB_eq_fast, Fast.padB]⟩
  mono _ i l := by have := N.pos.2 (i + 1); simp only [tb, List.length_append, rnd_len, if_pos (Nat.succ_lt_succ l)]; omega
  pre _ r i l := by
    refine ⟨fun z m => (nomatch N.tb_mem.mp m), fun n m => ?_⟩
    have : ∀ j, i ≤ j → N.tb i <+: N.tb j := fun j l => Nat.le_induction List.prefix_rfl
      (fun j _ ih => ih.trans (List.prefix_append _ _)) j l
    obtain ⟨t, e⟩ := this _ l
    exact (congrArg (tk · n) e).symm.trans (List.getD_append _ _ _ _ m)
  lx n := absurd rfl n
  once _ i _ := ⟨(N.tb_pw i).once, (cs_pw _ _).once, (two_pw (cs_pw _ _) fun _ => cs_mem _ _ _).once,
    ((seg_pw Function.injective_id).app (cs_pw _ _) fun _ _ => cs_mem _ _ _).once, (two_pw (cs_pw _ _) fun _ => cs_mem _ _ _).once⟩
  own _ _ := (1, R.sys.last id, 0)
  own_eq _ x i k := ⟨fun _ e => by rw [e rfl], fun m => absurd m (cs_mem _ _ _), by simp [two, hs_mem]⟩
  ci := Function.injective_id
end NodeFmt
attribute [irreducible] seg segL NodeFmt.rnd
end LoggedLedger.Frame
