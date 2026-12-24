import FlatAuthority.Words
/-! Lemma I', first part: a witness of A gives the meaning of b. -/
namespace SealedCell.Flat
open TowerField Leaf
variable {E : Env} {Q : Qy → Prop} {r : Nat} {w : Wit}

theorem Qin_check (q : All Q (w.Qin E r)) {j} (h : j < r) : All Q ((w.c j).Q E w.m) := fun y m =>
  q y (List.mem_append_left _ (List.mem_flatMap.2 ⟨j, List.mem_range.2 h, m⟩))
theorem Qin_cell (q : All Q (w.Qin E r)) {i} (h : i < 32) (b : w.beta i) : All Q (com2Q E "rk" (w.rkIn E r i) (w.srk i)) := fun y m =>
  q y (List.mem_append_right _ (List.mem_flatMap.2 ⟨i, List.mem_filter.2 ⟨List.mem_range.2 h, b⟩, m⟩))

theorem same_msg (h : Rel E r w) {j} (l : j + 1 < r) (n : ¬ (w.c (j+1)).nm) :
    (w.c (j+1)).mask = (w.c j).mask ∧ (w.c (j+1)).cls = (w.c j).cls := by
  obtain ⟨a, b, c⟩ := h .sameMask j (by omega) n; exact ⟨a, by simp only [Check.cls, b, c]⟩

/-- The run up to check j holds n j valid signatures at rising seats of one key tree, on one message. -/
theorem run (J : Inj E Q) (r16 : r ≤ 16) (h : Rel E r w) (q : All Q (w.Qin E r)) : ∀ j < r, ∃ I : List Nat,
    I.length = (w.n j).toNat ∧ 1 ≤ I.length ∧ I.length ≤ j + 1 ∧ I.Pairwise (· < ·) ∧
    ∀ i ∈ I, i < (w.c j).seat + 1 ∧ Signed E Q ((w.c j).kr E) (ev E ((w.c j).msgIn w.m)) i := by
  have own : ∀ j < r, Signed E Q ((w.c j).kr E) (ev E ((w.c j).msgIn w.m)) (w.c j).seat := fun j l => by
    have := Qin_check q l; simp only [All, Check.Q, List.forall_mem_append, List.forall_mem_cons] at this
    exact ⟨_, _, _, _, rfl, rfl, this.1.1.2.1, this.1.2, h .sig j l⟩
  have start : ∀ j < r, (w.c j).nw → _ := fun j l a =>
    (⟨[(w.c j).seat], by rw [h .restart j l a]; rfl, by simp, by simp, by simp, by simpa using own j l⟩ : ∃ I : List Nat,
      I.length = (w.n j).toNat ∧ 1 ≤ I.length ∧ I.length ≤ j + 1 ∧ I.Pairwise (· < ·) ∧
      ∀ i ∈ I, i < (w.c j).seat + 1 ∧ Signed E Q ((w.c j).kr E) (ev E ((w.c j).msgIn w.m)) i)
  intro j
  induction j with
  | zero => exact fun l => start 0 l (h .first).1
  | succ j ih =>
    intro l; by_cases a : (w.c (j+1)).nw
    · exact start _ l a
    obtain ⟨I, i1, i2, i3, i4, i5⟩ := ih (by omega)
    have q0 := Qin_check q (show j < r by omega); have q1 := Qin_check q l
    simp only [All, Check.Q, List.forall_mem_append] at q0 q1
    have e := J.com2 q1.2 q0.2 (h .samePolicy j (by omega) a)
    simp only [polM, List.cons_append, List.nil_append, List.cons.injEq, true_and] at e
    have ek := l_inj1 e.2
    obtain ⟨m1, m2⟩ := same_msg h l fun b => a (h .newPolicy _ l b)
    have em : (w.c (j+1)).msgIn w.m = (w.c j).msgIn w.m := by simp only [Check.msgIn, m1, m2]
    have s := h .rise j (by omega) a
    refine ⟨I ++ [(w.c (j+1)).seat], ?_, by simp, by simp; omega, ?_, ?_⟩
    · rw [h .step j (by omega) a, BitVec.toNat_add, ← i1]; simp; omega
    · exact List.pairwise_append.2 ⟨i4, by simp, fun i m k n => by have := (i5 i m).1; simp at n; omega⟩
    · exact List.forall_mem_append.2 ⟨fun i m => ⟨by have := (i5 i m).1; omega, by rw [ek, em]; exact (i5 i m).2⟩, by simpa using own _ l⟩

theorem met (J : Inj E Q) (r16 : r ≤ 16) (h : Rel E r w) (q : All Q (w.Qin E r)) {j} (l : j < r) (e : w.n j = (w.c j).t) :
    Met E Q (ev E ((w.c j).msgIn w.m)) ((w.c j).pol E) := by
  obtain ⟨I, i1, i2, -, i4, i5⟩ := run J r16 h q j l
  have q0 := Qin_check q l; simp only [All, Check.Q, List.forall_mem_append] at q0
  exact ⟨_, _, _, _, I, q0.2, rfl, by rw [← e]; omega, by rw [← e]; omega, i4, i5⟩

/-- The masks, with their classes, at which blocks start below j. -/
def blocks (w : Wit) : Nat → List (Nat × Fin 3)
  | 0 => []
  | j+1 => if (w.c j).nm then ((w.c j).mask.toNat, (w.c j).cls) :: blocks w j else blocks w j

theorem blocks_spec (h : Rel E r w) : ∀ j ≤ r, Tiles (w.cov j).toNat (blocks w j) ∧
    (∀ k < j, ((w.c k).mask.toNat, (w.c k).cls) ∈ blocks w j) ∧ ∀ M ∈ blocks w j, ∃ k < j, M = ((w.c k).mask.toNat, (w.c k).cls)
  | 0, _ => ⟨⟨by simp [Wit.cov, blocks], by simp [blocks]⟩, by simp, by simp [blocks]⟩
  | j+1, l => by
    obtain ⟨t, a, b⟩ := blocks_spec h j (by omega)
    rw [Wit.cov, blocks]; split
    · next n =>
      refine ⟨⟨fun i => ?_, List.pairwise_cons.2 ⟨fun N m i x y => ?_, t.apart⟩⟩, fun k g => ?_, ?_⟩
      · simp only [BitVec.toNat_or, Nat.testBit_or, Bool.or_eq_true, t.cover, List.mem_cons, exists_eq_or_imp]; exact or_comm
      · have := congrArg (·.toNat.testBit i) (h .disjoint j (by omega) n)
        simp [Nat.testBit_and, show (w.c j).mask.toNat.testBit i = true from x, (t.cover i).2 ⟨N, m, y⟩] at this
      · by_cases e : k = j
        · exact e ▸ .head _
        · exact .tail _ (a k (by omega))
      · exact List.forall_mem_cons.2 ⟨⟨j, by omega, rfl⟩, fun M m => have ⟨k, g, e⟩ := b M m; ⟨k, by omega, e⟩⟩
    · next n =>
      refine ⟨t, fun k g => ?_, fun M m => have ⟨k, g, e⟩ := b M m; ⟨k, by omega, e⟩⟩
      by_cases e : k = j
      · subst e; cases k with
        | zero => exact absurd (h .first).2 n
        | succ k => obtain ⟨x, y⟩ := same_msg h (by omega) n; rw [x, y]; exact a k (by omega)
      · exact a k (by omega)

theorem cov_bit (h : Rel E r w) (i) : (w.cov r).toNat.testBit i = (decide (i < 32) && w.beta i) := by
  rw [show (w.cov r).toNat.testBit i = (w.cov r).getLsbD i from rfl, h .cover, word_bit]
  by_cases g : i < 32 <;> simp [g]; omega

theorem cov_lt (h : Rel E r w) : (w.cov r).toNat < 2 ^ 32 :=
  Nat.lt_pow_two_of_testBit _ fun i g => by simp [cov_bit h]; omega

theorem mask_sub (h : Rel E r w) {j} (l : j < r) {i} (b : (w.c j).mask.toNat.testBit i) : i < 32 ∧ w.beta i := by
  obtain ⟨t, a, -⟩ := blocks_spec h r (Nat.le_refl _)
  simpa [cov_bit h] using (t.cover i).2 ⟨_, a j l, b⟩

/-- An input of a covered cell points at a check below r whose count is its threshold and whose mask holds the cell. -/
theorem pointed (h : Rel E r w) {i} (l) (g : i < 32) (b : w.beta i) :
    (w.ptr i l).val < r ∧ w.n (w.ptr i l).val = (w.c (w.ptr i l).val).t ∧ (w.c (w.ptr i l).val).mask.toNat.testBit i := by
  generalize ej : (w.ptr i l).val = j
  have ub : (w.u j).getLsbD (i + 32 * l.toNat) = true := by rw [u_bit w l g]; simp [Wit.e, b, ej]
  have nz : w.u j ≠ 0#64 := fun z => by simp [z] at ub
  have lt : j < r := Nat.lt_of_not_le fun z => nz (h .high j (ej ▸ (w.ptr i l).isLt) z)
  refine ⟨lt, BitVec.xor_eq_zero_iff.1 (((kmul_eq_zero _ _).1 (h .count j lt)).resolve_left nz), ?_⟩
  have low : ∀ k, 32 ≤ k → (w.c j).mask.getLsbD k = false := fun k z =>
    Bool.eq_false_iff.2 fun y => by have := (mask_sub h lt y).1; omega
  have := congrArg (·.getLsbD (i + 32 * l.toNat)) (h .inMask j lt)
  simp only [BitVec.getLsbD_and, ub, BitVec.getLsbD_not, Bool.true_and] at this
  have t := twice_bit low g
  show (w.c j).mask.getLsbD i = true
  cases l
  · rw [show i + 32 * false.toNat = i from rfl, t.1] at this; rw [decide_eq_true (by omega)] at this; simpa using this
  · rw [show i + 32 * true.toNat = i + 32 from rfl, t.2] at this; rw [decide_eq_true (by omega)] at this; simpa using this

theorem one_mask {i} : ∀ {L : List (Nat × Fin 3)}, (L.Pairwise fun M N => ∀ i, M.1.testBit i → ¬ N.1.testBit i) →
    ∀ {M N}, M ∈ L → N ∈ L → M.1.testBit i → N.1.testBit i → M = N
  | a :: L, h, M, N, m, n, x, y => by
    rw [List.pairwise_cons] at h
    rcases List.mem_cons.1 m with e | m' <;> rcases List.mem_cons.1 n with f | n'
    · rw [e, f]
    · exact absurd y (h.1 _ n' i (e ▸ x))
    · exact absurd x (h.1 _ m' i (f ▸ y))
    · exact one_mask h.2 m' n' x y

/-- Lemma I', soundness, on the witness's own openings of M and R. -/
theorem authorized (J : Inj E Q) (r16 : r ≤ 16) (h : Rel E r w) (q : All Q (w.Qin E r)) :
    Authorized E Q (w.cov r).toNat w.m w.rk := by
  obtain ⟨t, a, b⟩ := blocks_spec h r (Nat.le_refl _)
  refine ⟨_, t, fun M m => ?_⟩
  obtain ⟨k, l, rfl⟩ := b M m
  refine ⟨Nat.lt_pow_two_of_testBit _ fun i g => Bool.eq_false_iff.2 fun y => by have := (mask_sub h l y).1; omega,
    Qin_check q l _ (.head _), fun i y => ?_⟩
  obtain ⟨g, be⟩ := mask_sub h l y
  have key : ∀ s, Met E Q (ev E (mq w.m ((w.c k).mask.toNat, (w.c k).cls))) (w.p E i s r) := fun s => by
    obtain ⟨p1, p2, p3⟩ := pointed h s g be
    rw [p_eq w be, if_pos p1]
    have : ((w.c k).mask.toNat, (w.c k).cls) = ((w.c (w.ptr i s).val).mask.toNat, (w.c (w.ptr i s).val).cls) := by
      exact one_mask t.apart m (a _ p1) y p3
    rw [this]; exact met J r16 h q p1 p2
  exact ⟨_, _, _, Qin_cell q g be, h .opens i g be, key false, key true⟩

theorem Authorized.part {cov m rk} (h : Authorized E Q cov m rk) (c : cov < 2 ^ 32) (a : Q (scQ m)) (b : Q (rQ rk)) :
    PartT E Q cov (ev E (scQ m)) (ev E (rQ rk)) :=
  have ⟨L, t, f⟩ := h; ⟨c, L, t, fun M x => ⟨(f M x).1, m, ⟨a, rfl, (f M x).2.1⟩, rk, b, rfl, (f M x).2.2⟩⟩

/-- Lemma I', soundness: a witness of A gives the base design's meaning of b. -/
theorem sound (J : Inj E Q) (r16 : r ≤ 16) (h : Rel E r w) (q : All Q (w.Q E r)) : PartT E Q (w.cov r).toNat (w.M E) (w.R E) := by
  simp only [All, Wit.Q, List.forall_mem_append, List.forall_mem_cons] at q
  exact (authorized J r16 h q.2).part (cov_lt h) q.1.2.2.2.1 q.1.2.2.1

/-- An accepted A is true in the sense that the base design asks of Au. -/
theorem Obj.sound (J : Inj E Q) (r16 : r ≤ 16) {y} (o : Obj E Q r y) : ATrue E Q y := by
  obtain ⟨w, h, q, rfl⟩ := o.resolve_right J.td
  intro p o q' e; obtain ⟨rfl, rfl⟩ := l_inj2 (J.inj (q _ (.head _)) q' rfl e)
  refine ⟨fun c a R g q2 e => ?_, fun m s g q' e => absurd e.symm (J.nz q' (.inl rfl))⟩
  obtain ⟨rfl, rfl, rfl⟩ := partQ_inj (cov_lt h) g (J.inj (q _ (.tail _ (.head _))) q2 rfl e)
  exact Flat.sound J r16 h q
end SealedCell.Flat
