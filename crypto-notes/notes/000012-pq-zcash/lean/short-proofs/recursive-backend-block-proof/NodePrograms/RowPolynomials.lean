import NodePrograms.SealProgramDefinition
import LayoutCheckers.GateBitSoundness
import TowerProofs.ProgramField
/-! Rows of the program give polynomials that vanish. -/
set_option linter.deprecated false
namespace NodeLayerPrograms
open TowerField RowChecker CompiledCircuits Leaf LayoutChecks TowerProofs.Q
open TowerProofs (Q)
variable {P : Pg} {W : Nat → Q} {inv : Array Q} {tp : Tp}
theorem hf_add (j) (a b : Q) : hf j (a + b) = hf j a ^^^ hf j b := BitVec.extractLsb'_xor
theorem hf_bit {j i} {x : Q} (h : i < 64) : (hf j x).getLsbD i = x.bit (64 * j + i) :=
  (BitVec.getLsbD_extractLsb' (n := 128) ..).trans (by simp [h, Q.bit])
theorem un_add (E) (a b : Q) : un inv E (a + b) = fadd (un inv E a) (un inv E b) := by
  cases E <;> simp [un, sp, fadd, apl_add, hf_add]
theorem bitK_xor (a b) : bitK (a ^^ b) = bitK a ^^^ bitK b := by cases a <;> cases b <;> rfl
theorem atom_add (x y : Q) (a) : atom inv (x + y) a = atom inv x a ^^^ atom inv y a := by
  unfold atom; split; · rw [bit_add, bitK_xor]
  split; · exact hf_add ..
  rw [un_add]; unfold co; split; rfl; split <;> rfl
theorem q2 : (2 : Q) = 0 := CharTwo.two_eq_zero
theorem emb_eq (a) : emb P a = TowerField.io P.xe a := by
  have : ∀ n i, (List.range' i n).foldr (fun i s => s * P.xe + if a.getLsbD i then 1 else 0) 0 =
      ∑ j ∈ Finset.range n, if a.getLsbD (i + j) then P.xe ^ j else 0 := fun n => by
    induction n with
    | zero => exact fun _ => rfl
    | succ n ih =>
      intro i
      rw [List.range'_succ, List.foldr_cons, ih, Finset.sum_range_succ', Finset.sum_mul]
      simp only [ite_mul, zero_mul, pow_succ, pow_zero, Nat.add_zero, Nat.add_assoc, Nat.add_comm 1]
  simpa [emb, TowerField.io, List.range_eq_range'] using this 64 0
theorem io_add (E s t) : io P E (fadd s t) = io P E s + io P E t := by
  cases E
  · exact BitVec.xor_append.symm
  · simp only [io, fadd, emb_eq, TowerField.io_xor _ q2, ite_true]; ring
theorem io_zero (E) : io P E T.zero = 0 := by simpa using io_add (P := P) E T.zero T.zero
theorem same_eq {f g : Q → Q} (hf : ∀ x y, f (x + y) = f x + f y) (hg : ∀ x y, g (x + y) = g x + g y) (h : same f g = true) (x) : f x = g x := by
  rw [apl_of_add f hf, apl_of_add g hg]
  exact apl_congr _ _ fun i e => of_decide_eq_true (List.all_eq_true.1 h i (List.mem_range.2 e))
theorem lcv_xor (u w : Nat → TowerField.K) : ∀ l, lcv (fun i => u i ^^^ w i) l = fadd (lcv u l) (lcv w l)
  | [] => by simp
  | e :: l => by simp only [lcv_cons, lcv_xor u w l, ← RowChecker.kT_add]; tf; ring
def TpOk (P inv) (tp : Tp) := ∀ t ∈ tp, (∀ e ∈ t.2, e.1 < 256) ∧ ∀ x, P.co[t.1.2.2]! * view P t.1.2.1 x = io P t.1.1 (lcv (atom inv x) t.2)
structure Ok (P : Pg) (inv : Array Q) : Prop where
  mul : ∀ a b, emb P (TowerField.kmul a b) = emb P a * emb P b
  c0 : P.co[0]! = 1
  un : ∀ E x, io P E (un inv E x) = x
  inj : ∀ E t, io P E t = 0 → t.c0 = 0#64 ∧ t.c1 = 0#64
theorem sp_app (a b : TowerField.K) : sp (jn2 a b) = ⟨a, b, 0⟩ := by
  unfold sp; congr 1 <;> refine BitVec.eq_of_getLsbD_eq fun i h => (hf_bit h).trans ((BitVec.getLsbD_append (x := b) (y := a)).trans ?_) <;>
    simp [h, -BitVec.getLsbD_eq_getElem]
theorem okT_ok (h : okT P inv tp = true) : Ok P inv ∧ TpOk P inv tp := by
  simp only [okT, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨a, b⟩, -⟩, c⟩, d⟩, e⟩ := h
  have z : ∀ a b : TowerField.K, jn2 a b = 0 → a = 0#64 ∧ b = 0#64 := fun a b y => by
    have := sp_app a b; rw [y] at this; exact ⟨(congrArg T.c0 this).symm, (congrArg T.c1 this).symm⟩
  refine ⟨⟨fun x y => ?_, b, fun E x => ?_, fun E t y => ?_⟩, fun t m => ?_⟩
  · simp only [emb_eq]; refine TowerField.io_mul _ q2 ?_ x y
    simp only [Nat.repeat] at a; linear_combination a
  · cases E
    · exact BitVec.extractLsb'_append_extractLsb' (w := 64) (len := 64)
    · exact same_eq (fun x y => by rw [un_add, io_add]) (fun _ _ => rfl) c x
  · cases E
    · exact z _ _ y
    · have := same_eq (fun x y => by rw [show sp (x + y) = _ from un_add (inv := inv) false x y, io_add, apl_add]; rfl) (fun _ _ => rfl) d (jn2 t.c0 t.c1)
      rw [sp_app, show io P true ⟨t.c0, t.c1, 0⟩ = 0 from y, apl_zero] at this
      exact z _ _ this.symm
  · have := List.all_eq_true.1 e t m
    rw [Bool.and_eq_true] at this
    exact ⟨fun e m => of_decide_eq_true (List.all_eq_true.1 this.1 e m), same_eq (fun x y => by rw [view, apl_add, mul_add]; rfl)
      (fun x y => by rw [funext (atom_add x y), lcv_xor, io_add]) this.2⟩
theorem val_at {w a} (h : a < 256) : val W inv (256 * w + a) = atom inv (W w) a := by
  rw [val, show (256 * w + a) / 256 = w by omega, show (256 * w + a) % 256 = a by omega]
theorem val_b (i) (h : isb i = true) : val W inv i = 0#64 ∨ val W inv i = 1#64 := by
  rw [val, atom, if_pos (of_decide_eq_true h), bitK]; split <;> simp
variable (k : Ok P inv) (h1 : W 0 = 1)
include k
theorem io_smul (E t a) (h : E = false → a = 0#64 ∨ a = 1#64) : io P E (fmul t (kT a)) = io P E t * emb P a := by
  cases E
  · rcases h rfl with rfl | rfl
    · rw [show kT 0#64 = T.zero from rfl, fmul_zero, io_zero, emb_eq, TowerField.io_zero, mul_zero]
    · rw [show kT 1#64 = one from rfl, fmul_one, emb_eq, TowerField.io_one, mul_one]
  · simp [io, fmul, kT]; rw [k.mul, k.mul]; ring
theorem bits_ok (E e) : io P E (lcv (val W inv) (bits P inv E e)) = P.co[e.2.2]! * view P e.2.1 (W e.1) := by
  unfold bits view
  generalize hn : 128 = n
  replace hn := hn.ge
  induction n with
  | zero => simp [io_zero, apl]
  | succ n ih =>
    rw [List.range_succ, List.filter_append, List.map_append, lcv_append, io_add, ih (by omega), apl]
    by_cases z : (P.vw[e.2.1]!)[n]! = 0
    · simp [z, io_zero]
    · rw [List.filter_cons_of_pos (by simpa using z), List.filter_nil, List.map_singleton, lcv_cons, lcv_nil, fadd_zero,
        val_at (by omega), atom, if_pos (by omega), io_smul k _ _ _ fun _ => by unfold bitK; split <;> simp, k.un, emb_eq]
      cases (W e.1).bit n <;> simp [bitK, TowerField.io_zero, TowerField.io_one, mul_add]
include h1
omit k in
theorem val0 : val W inv 0 = 1#64 := by rw [val, h1]; rfl
theorem form_ok {z} (hz : ∀ i, z i = true → val W inv i = 0#64) (t : TpOk P inv tp) (u E f) : io P E (lcv (val W inv) (form P inv tp z u E f)) = fv P W f := by
  have : ∀ l : Lc, lcv (val W inv) (l.filter (!z ·.1)) = lcv (val W inv) l := fun l => by
    induction l with
    | nil => rfl
    | cons e l ih =>
      rw [List.filter_cons, lcv_cons, ← ih]
      cases y : z e.1
      · rfl
      · rw [hz _ y, show kT 0#64 = T.zero from rfl]; simp
  rw [form, this, fv]
  induction P.fo[f]! with
  | nil => exact io_zero _
  | cons e l ih =>
    rw [List.flatMap_cons, lcv_append, io_add, ih, List.map_cons, List.sum_cons]
    refine congrArg (· + _) ?_
    replace t : TpOk P inv (if e.1 + 3 = u then [] else tp) := by split; exacts [nofun, t]
    generalize (if e.1 + 3 = u then [] else tp) = tp at t
    have lk : ∀ {a l}, tp.lookup a = some l → (a, l) ∈ tp := fun h => by
      obtain ⟨_, _, rfl, -⟩ := List.lookup_eq_some_iff.1 h; simp
    unfold ent; split
    · next z => rw [lcv_cons, lcv_nil, fadd_zero, val0 h1, show kT 1#64 = one from rfl, fmul_one, k.un, z, h1]
    split
    · next l y =>
      obtain ⟨a, b⟩ := t _ (lk y)
      rw [b]; refine congrArg _ ?_
      clear b y; dsimp only at a ⊢
      induction l with
      | nil => rfl
      | cons x l ih => rw [List.map_cons, lcv_cons, lcv_cons, ih fun e m => a e (by simp [m]), val_at (a x (by simp))]
    split
    · next l y =>
      split
      · next z =>
        obtain ⟨a, b⟩ := t _ (lk y)
        rw [← one_mul (view ..), ← k.c0, b, z]
        clear b y; dsimp only at a ⊢
        induction l with
        | nil => simp [io_zero]
        | cons x l ih =>
          rw [List.map_cons, lcv_cons, lcv_cons, io_add, io_add, ih fun e m => a e (by simp [m]), val_at (a x (by simp)),
            io_smul k _ _ _ (by simp), io_smul k _ _ _ (by simp), k.un]; ring
      · exact bits_ok k ..
    · exact bits_ok k ..
omit k h1
theorem pl_ok {u : Nat → TowerField.K} {ib j} : ∀ l : Lc, (∀ e ∈ l, if ib e.1 then u e.1 = 0#64 ∨ u e.1 = 1#64 else e.2.c0 = 1#64 ∧
    u (e.1 / 256 * 256 + (64 * (e.1 % 256 - 128) + j)) = bitK ((u e.1).getLsbD j)) → lcv u (pl ib j l) = kT (bitK ((lcv u l).c0.getLsbD j))
  | [], _ => by simp [pl, T.zero, kT, bitK]
  | e :: l, h => by
    have ih := pl_ok l fun f m => h f (by simp [m])
    have a := h e (by simp)
    have : (lcv u (e :: l)).c0 = kmul e.2.c0 (u e.1) ^^^ (lcv u l).c0 := by simp [lcv_cons, fadd, fmul, kT]
    rw [this, BitVec.getLsbD_xor, bitK_xor, ← RowChecker.kT_add, ← ih, pl, List.filterMap_cons]
    split at a
    · next c => rcases a with a | a <;> cases z : e.2.c0.getLsbD j <;> simp [c, a, z, lcv_cons, pl, bitK, show kT 0#64 = T.zero from rfl, -BitVec.getLsbD_eq_getElem]
    · next c => simp [c, a, lcv_cons, pl, -BitVec.getLsbD_eq_getElem]
theorem pl_val {l j} (h : okb l = true) (hj : j < 64) : lcv (val W inv) (pl isb j l) = kT (bitK ((lcv (val W inv) l).c0.getLsbD j)) :=
  pl_ok l fun e m => by
    split
    · exact val_b _ ‹_›
    · next c =>
      have := (Bool.or_eq_true_iff.1 (List.all_eq_true.1 h e m)).resolve_left c
      simp only [Bool.and_eq_true, decide_eq_true_eq, isb] at this c
      refine ⟨this.2, ?_⟩
      rw [mul_comm, val_at (by omega), atom, if_pos (by omega), val, atom, if_neg c, if_pos this.1, hf_bit hj]
theorem left_ok {E : Bool} : ∀ l : Lc, lok E l = true →
    ∃ a, lcv (val W inv) l = kT a ∧ (E = false → a = 0#64 ∨ a = 1#64)
  | [], _ => ⟨0#64, rfl, fun _ => .inl rfl⟩
  | e :: l, h => by
    rw [lok, List.all_cons, Bool.and_eq_true] at h
    obtain ⟨a, b, c⟩ := left_ok l h.2
    cases E
    · simp only [Bool.false_eq_true, ite_false, Bool.and_eq_true, decide_eq_true_eq] at h
      exact ⟨val W inv e.1 ^^^ a, by rw [lcv_cons, b, h.1.2, one_fmul, RowChecker.kT_add], fun _ => by
        rcases val_b (W := W) (inv := inv) _ h.1.1 with z | z <;> rcases c rfl with y | y <;> simp [z, y]⟩
    · have h : e.2 = kT e.2.c0 := of_decide_eq_true h.1
      exact ⟨_, by rw [lcv_cons, b, h, RowChecker.kT_mul, RowChecker.kT_add], nofun⟩
include k in
theorem polys_ok {Lg} (S : Sat P W Lg) (t : TpOk P inv tp) {zz} (hz : ∀ i, zz i = true → val W inv i = 0#64) (r) : ∀ s ∈ polys P inv tp zz r, lcv (mv (val W inv)) s.c = T.zero := by
  unfold polys; split; · simp
  next x hx =>
  have t' : TpOk P inv (if r.2 = 2 then [] else tp) := by split; exacts [nofun, t]
  have e := S.rows x (Array.mem_of_getElem? hx)
  dsimp only
  generalize (if r.2 = 2 then [] else tp) = t2 at *
  generalize (r.2 == 0 || decide (2 < r.2)) = E
  split; swap; · simp
  next c =>
  rw [Bool.and_eq_true] at c
  have z := pol_ok (ib := isb) (val0 (inv := inv) S.one) val_b le_rfl c.1
  generalize pol _ _ _ = p at z ⊢
  have z := k.inj E (lcv (mv (val W inv)) p) (by
    rw [z, io_add, form_ok k S.one hz t', ← e]; refine congrArg (· + _) ?_
    have c := c.2
    dsimp only at c ⊢
    generalize x.1 = l at c
    induction l with
    | nil => exact io_zero _
    | cons q l ih =>
      rw [List.map_cons, List.all_cons, Bool.and_eq_true] at c
      obtain ⟨a, a1, a2⟩ := left_ok (W := W) (inv := inv) _ c.1
      have := form_ok k S.one hz t r.2 true q.1
      rw [← lcv_norm, a1] at this
      rw [List.map_cons, dotv, io_add, ih c.2, a1, show ∀ a b, fmul a b = fmul b a from fun _ _ => by tf; ring, io_smul k _ _ _ a2,
        form_ok k S.one hz t', List.map_cons, List.sum_cons, ← this]
      simp [io, kT, emb_eq, TowerField.io_zero, mul_comm])
  have y : ∀ q ∈ [CompiledCircuits.cp T.c0 p, CompiledCircuits.cp T.c1 p], lcv (mv (val W inv)) q = T.zero ∧ ∀ e ∈ q, ∃ f ∈ p, f.1 = e.1 := by
    have : ∀ g, ∀ e ∈ CompiledCircuits.cp g p, ∃ f ∈ p, f.1 = e.1 := fun g e m => by
      obtain ⟨f, n, y⟩ := List.mem_filterMap.1 m
      split at y <;> cases y; exact ⟨f, n, rfl⟩
    simp only [List.forall_mem_cons]
    exact ⟨⟨(cp_co _ 0 p).trans (congrArg kT z.1), this _⟩, ⟨(cp_co _ 1 p).trans (congrArg kT z.2), this _⟩, nofun⟩
  split
  · next b =>
    intro s m0
    obtain ⟨q, m, n⟩ := List.mem_flatMap.1 m0
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 n
    refine canon_of ((pl_ok q fun e n => ?_).trans (by rw [(y q m).1]; simp [T.zero, kT, bitK]))
    obtain ⟨f, n, w⟩ := (y q m).2 e n
    have := Bool.and_eq_true_iff.1 (List.all_eq_true.1 b.2 f n)
    rw [if_pos rfl, ← w, mv]
    rcases val_b (W := W) (inv := inv) _ this.1 with z | z <;> rcases val_b (W := W) (inv := inv) _ this.2 with y | y <;> simp [z, y]
  · exact List.forall_mem_map.2 fun q m => canon_of (y q m).1
end NodeLayerPrograms
