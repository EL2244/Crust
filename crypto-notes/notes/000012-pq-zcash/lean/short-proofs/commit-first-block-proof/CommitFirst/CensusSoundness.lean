import CommitFirst.CounterCensusTest
import LayoutCheckers.GateBitSoundness
/-! cenOk is sound. -/
set_option autoImplicit false
set_option linter.deprecated false
namespace CommitFirst.CounterCensusModel
open TowerField RowChecker CompiledCircuits LayoutChecks
inductive Sp (g : List K) : K → Prop
  | z : Sp g 0#64
  | s {x a} : Sp g x → a ∈ g → Sp g (x ^^^ a)
variable {g h : List K} {x y : K} {w : Nat → K}
theorem Sp.add (p : Sp g x) (q : Sp g y) : Sp g (x ^^^ y) := by
  induction q with | z => rwa [BitVec.xor_zero] | s _ m i => rw [← BitVec.xor_assoc]; exact .s i m
theorem Sp.one (m : x ∈ g) : Sp g x := by simpa using Sp.z.s m
theorem Sp.mul (p : Sp g x) (e : ∀ a ∈ g, Sp h (kmul y a)) : Sp h (kmul y x) := by
  induction p with | z => rw [kmul_zero]; exact .z | s _ m i => rw [kmul_xor]; exact i.add (e _ m)
theorem Sp.mask (p : Sp g x) (e : ∀ a ∈ g, a &&& y = 0) : x &&& y = 0 := by
  induction p with
  | z => simp
  | s _ m i => rw [show ∀ a b : K, (a ^^^ b) &&& y = a &&& y ^^^ b &&& y from fun a b => by ext i; simp [Bool.and_xor_distrib_right], i, e _ m]; rfl
theorem sp_bits (m x : K) : Sp (bits m) (m &&& x) := by
  have : ∀ n ≤ 64, ∀ x : K, (∀ i, x.getLsbD i = true → i < n ∧ m.getLsbD i = true) → Sp (bits m) x := fun n => by
    induction n with
    | zero => exact fun _ x e => (BitVec.eq_of_getLsbD_eq fun i _ => by simpa using e i : x = 0#64) ▸ .z
    | succ n ih =>
      intro l x e
      by_cases t : x.getLsbD n = true
      · have := (ih (by omega) (x ^^^ .twoPow 64 n) fun i p => by
          rw [BitVec.getLsbD_xor, BitVec.getLsbD_twoPow] at p
          by_cases c : n = i
          · subst c; simp [t, show n < 64 from l, -BitVec.getLsbD_eq_getElem] at p
          · have := e i (by simpa [c] using p); exact ⟨by omega, this.2⟩).s (a := .twoPow 64 n) (List.mem_map_of_mem (List.mem_filter.2 ⟨List.mem_range.2 l, (e n t).2⟩))
        rwa [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero] at this
      · exact ih (by omega) x fun i p => ⟨(Nat.lt_succ_iff_lt_or_eq.1 (e i p).1).resolve_right fun c => t (c ▸ p), (e i p).2⟩
  exact this 64 le_rfl _ fun i p => ⟨BitVec.lt_of_getLsbD p, by rw [BitVec.getLsbD_and, Bool.and_eq_true] at p; exact p.1⟩
def vl (w : Nat → K) (f : Fm) : K := (lcv w (kl f)).c0
theorem vl_cons (c a f) : vl w ((c, a) :: f) = kmul a (w c) ^^^ vl w f := by
  rw [vl, kl, List.map_cons, lcv_cons, ← kl, kl_kT, kT_mul, kT_add]; rfl
def Ok (w : Nat → K) (F : Array Fa) : Prop := ∀ f ∈ F, Sp f.2 (vl w f.1)
theorem Ok.get {F} (o : Ok w F) (i) : Sp (F.getD i ([], [])).2 (vl w (F.getD i ([], [])).1) := by
  unfold Array.getD; split; exacts [o _ (Array.getElem_mem _), .z]
variable {row : Nat → RowChecker.Row} {al : Nat} (one : w 168 = 1#64) (hr : ∀ x, (row x).Holds w) (ha : ∀ j < al, w (256 * j + 192) = w (256 * j + 188) &&& w (256 * j + 189))
include one
theorem po_ok {q} (s : small 2147483648 q = true) : lcv (mv w) (po q) = T.zero ↔ q.Holds w := by
  rw [po, pol_ok (ib := fun _ => false) one nofun le_rfl s, eq_comm, fadd_eq]; rfl
include hr in
theorem imp_ok {rs q} (h : imp row rs q = true) : q.Holds w := by
  simp only [imp, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.forall_mem_map, List.flatMap_map] at h
  obtain ⟨⟨a, s⟩, e⟩ := h
  replace e := congrArg (lcv (mv w)) e
  rw [lcv_norm, lcv_append, show lcv _ (List.flatMap _ rs) = T.zero by
    clear e; induction rs with
    | nil => rfl
    | cons x l i =>
      rw [List.flatMap_cons, lcv_append, i fun y m => s y (.tail _ m), lcv_scale, cp_co, (po_ok one (s x (.head _))).2 (hr _), show kT (co _ T.zero) = T.zero by unfold co; split_ifs <;> rfl, fmul_zero, fadd_zero], fadd_zero] at e
  exact (po_ok one a).1 e
include ha
theorem ask_ok {F s} (o : Ok w F) (h : (ask al F s).1.Holds w) : Sp (ask al F s).2.2 (vl w (ask al F s).2.1) := by
  unfold ask at *; dsimp only at *
  generalize s.a.headD (0, 0) = x, (s.a.getD 1 (0, 0)).1 = y at *
  have kv : ∀ f, lcv w (kl f) = kT (vl w f) := kl_kT w
  split_ifs at * with _ _ c <;> dsimp only at * <;> simp only [holds_mul, RowChecker.holds_eq, kv, kT_mul, lcv_var] at h
  · rcases (kmul_eq_zero _ _).1 (congrArg T.c0 h) with e | e
    · exact e ▸ .z
    · rw [vl_cons, one, kmul_one, BitVec.xor_eq_zero_iff] at e; exact .one (e ▸ .head _)
  · rw [← kT_inj h, kmul_comm]
    exact (o.get _).mul fun a m => kmul_comm .. ▸ (o.get _).mul fun _ n => .one (List.mem_flatMap.2 ⟨a, m, List.mem_map_of_mem n⟩)
  · rw [show vl w s.f = (kT (vl w s.f)).c0 from rfl, h]
    suffices ∀ l ⊆ s.a, ∃ v, lcv w (l.flatMap fun e => scale (kT e.2) (kl (F.getD e.1 ([], [])).1)) = kT v ∧ Sp _ v by
      obtain ⟨v, p, q⟩ := this _ (List.Subset.refl _); rw [p]; exact q
    intro l; induction l with
    | nil => exact fun _ => ⟨_, rfl, .z⟩
    | cons e l i =>
      intro m; obtain ⟨v, p, q⟩ := i (List.subset_of_cons_subset m)
      exact ⟨_, by rw [List.flatMap_cons, lcv_append, p, lcv_scale, kv, kT_mul, kT_add],
        ((o.get _).mul fun _ n => .one (List.mem_eraseDups.2 (List.mem_flatMap.2 ⟨e, m (.head _), List.mem_map_of_mem n⟩))).add q⟩
  all_goals
    have h := kT_inj h
    simp only [vl_cons, one, kmul_one, show vl w [] = 0#64 from rfl, BitVec.xor_zero, show (1 : K) = 1#64 from rfl, one_kmul, ha (x.1 / 2) (by omega)] at h ⊢
    generalize x.2 = m at h ⊢
    rcases Nat.mod_two_eq_zero_or_one x.1 with e | e <;> rw [e] at h <;> simp only [← h, e, Nat.sub_zero, show ∀ n, n + 189 - 1 = n + 188 from fun _ => rfl]
  · exact sp_bits ..
  · rw [BitVec.and_comm]; exact sp_bits ..
  · rw [show ∀ a b : K, a &&& b ^^^ b = ~~~a &&& b from fun a b => by ext i; simp; cases a[i] <;> simp]; exact sp_bits ..
  · rw [show ∀ a b : K, b &&& a ^^^ b = ~~~a &&& b from fun a b => by ext i; simp; cases a[i] <;> simp]; exact sp_bits ..
include hr in
theorem facts_ok : ∀ l F, Ok w F → Ok w (facts row al l F)
  | [], _, o => o
  | s :: l, F, o => facts_ok l _ fun f m => by
    rcases Array.mem_push.1 m with m | rfl
    · exact o f m
    · split; exacts [ask_ok one ha o (imp_ok one hr ‹_›), .z]
omit ha in
theorem avoids_ok {f : Fa} {c m v} (s : Sp f.2 (vl w f.1)) (h : avoids f c m v = true) : w c &&& m ≠ v := by
  simp only [avoids, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  generalize (f.1.getD 1 (0, 0)).2 = k at h
  have := s.mask h.2
  simp only [h.1.1, vl_cons, one, kmul_one, show vl w [] = 0#64 from rfl, BitVec.xor_zero, show (1 : K) = 1#64 from rfl, one_kmul] at this
  rw [show ∀ a b : K, (a ^^^ b) &&& m = a &&& m ^^^ b &&& m from fun a b => by ext i; simp [Bool.and_xor_distrib_right]] at this
  exact BitVec.xor_eq_zero_iff.1 this ▸ h.1.2
omit one ha in
theorem rowAll_ok {b : ByteArray} (sat : (glueC b).Sat w) (x : Nat) : (rowAll b (offs b) (2 ^ min (wd b 4) 13) x).Holds w := by
  have p : ∀ y, (rowAt b (offs b) (2 ^ min (wd b 4) 13) y).Holds w := fun y => by
    unfold rowAt; dsimp only; split_ifs with _ a a
    exacts [(holds_mul ..).2 (sat.1 _ (List.mem_map_of_mem (List.mem_range.2 a))), rfl, (sat.2.1 _ (List.mem_map_of_mem (List.mem_range.2 a))).symm, rfl]
  have q : ∀ y, (rowSum b (offs b) (2 ^ min (wd b 4) 13) y).Holds w := fun y => by
    unfold rowSum; dsimp only; split_ifs with a
    · simp only [glueC, Glue.Sat, List.forall_mem_map, List.mem_range] at sat
      unfold nr at a; unfold RowChecker.Row.Holds; exact sat.2.2 y a
    · rfl
  unfold rowAll; split; exacts [p _, q _]
variable {b : ByteArray} {cap l ix idle} (k : cenOk b al cap l ix idle = true) (sat : (glueC b).Sat w)
include k sat
/-- **the census**: a block is idle, or off, or its counter is not tagged 4 -/
theorem cen_ok : ∀ j < cap, idle j = true ∨ (w (256 * j + 167)).getLsbD 56 = false ∨ (w (256 * j + 166)).toNat / 2 ^ 54 ≠ 4 := fun j p => by
  simp only [cenOk, Bool.and_eq_true, Nat.all_eq_finRange_all, List.all_eq_true, Bool.or_eq_true] at k
  have o := (facts_ok (row := rowAll b (offs b) (2 ^ min (wd b 4) 13)) one (rowAll_ok sat) ha l #[] nofun).get (ix j)
  refine (k.2 ⟨j, p⟩ (List.mem_finRange _)).imp_right fun e => e.symm.imp (fun e => Bool.eq_false_iff.2 fun t => avoids_ok one o e ?_) fun e t => avoids_ok one o e ?_
  · exact (BitVec.and_twoPow _ 56).trans (if_pos t)
  · refine BitVec.eq_of_getLsbD_eq fun i u => ?_
    have f : ∀ i < 64, (0xffc0000000000000 : K).getLsbD i = decide (54 ≤ i) ∧ (0x0100000000000000 : K).getLsbD i = (decide (54 ≤ i) && (4).testBit (i - 54)) := by decide +kernel
    rw [BitVec.getLsbD_and, (f i u).1, (f i u).2, ← t, Nat.testBit_div_two_pow]
    by_cases c : 54 ≤ i
    · simp only [c, decide_true, Bool.and_true, Bool.true_and, show i - 54 + 54 = i by omega, show 54 + (i - 54) = i by omega]; rfl
    · simp [c]
omit one ha in
/-- no row reads an idle control word -/
theorem cen_sat {u} (e : ∀ c, off idle c = false → u c = w c) : (glueC b).Sat u := by
  simp only [cenOk, Bool.and_eq_true, Nat.all_eq_finRange_all, List.all_eq_true, List.forall_mem_cons (a := [0, 1, 2]), List.forall_mem_cons (a := [3]), List.forall_mem_singleton (a := 8 :: _), Bool.not_eq_true'] at k
  obtain ⟨⟨k0, k3, k8⟩, -⟩ := k
  simp only [glueC, Glue.Sat, List.forall_mem_map, List.mem_range] at sat ⊢
  refine ⟨fun R r => ?_, fun R r => (lcv_congr _ fun x m => e _ (k3 3 (by simp) ⟨R, r⟩ (List.mem_finRange _) x m)).trans (sat.2.1 R r), fun R r => ?_⟩
  · have := fun s n => lcv_congr (v := u) (w := w) _ fun x m => e _ (k0 s n ⟨R, r⟩ (List.mem_finRange _) x m)
    rw [this 0 (by simp), this 1 (by simp), this 2 (by simp)]; exact sat.1 R r
  · have := fun s n x m => e _ (k8 s n ⟨R, r⟩ (List.mem_finRange _) x m)
    rw [lcv_congr _ (this 8 (.head _)), dotv_congr _ (List.forall_mem_map.2 fun i n => have n := List.mem_range.1 n
      ⟨this _ (.tail _ (List.mem_range'_1.2 (by omega))), this _ (.tail _ (List.mem_range'_1.2 (by omega)))⟩)]; exact sat.2.2 R r
end CommitFirst.CounterCensusModel
#print axioms CommitFirst.CounterCensusModel.cen_ok
#print axioms CommitFirst.CounterCensusModel.cen_sat
