import TowerProofs.ShortTowerTop
import TowerProofs.ProgramCheckTables
/-! The TOP as a computable term over Q at the fixed layout: layers in the order h, sub, E; slots below cls 12 in no row. -/
open Finset
set_option linter.unusedSectionVars false
namespace TowerProofs
open IP IndexMaps SlotProgramsModel
attribute [local irreducible] instFintypeQ
section
variable {K Msg Cell : Type} [Field K] [DecidableEq K] (dK : Msg → ℕ → K) (s : Src K Cell) (X : ℕ)
def ptreeX : ℕ → List K → K → IP Msg Cell (List K × K)
  | 0, c, v => .ret (c, v)
  | k + 1, c, v => (roundsL (1 + X + 64) (s.ch 1) (fun _ => 4) (fun rs v m r => v + c.getD rs.length 0 * (dK m 0 + dK m 1) + r * (dK m 0 + r * dK m 1)) c.length [] v).bind fun r => send 4 fun m =>
      check (r.2 = dK m 0 * dK m 1) <| chalL (X + 64) (s.ch 0) fun t => ptreeX k (r.1 ++ [t]) (dK m 0 + t * (dK m 0 + dK m 1))
def topX [Fintype K] [CharP K 2] (ln n no a lb : ℕ) (e : SlotE K) (L : ℕ → K × K) (cf : Cell → Option (Fin 2 → K)) (cg : Cell → Option (K × (Fin n → K) × (Fin ln → K))) : IP Msg Cell (ClX K) :=
  chalL 0 cf fun f => (ptreeX dK s X (ln + lb) [] (∏ i ∈ range (2 ^ (ln + lb)), (f 0 + (L i).1 + f 1 * (L i).2))).bind fun t => chalL 0 cg fun c =>
  (roundsL (2 + X + 64) (s.ch 2) (fun _ => 6) (fun _ v m r => cub v (dK m) r) ln [] (c.1 * (t.2 + f 0))).bind fun r =>
  tailX dK s X n no { e with om := fun ν p => ee 0 (List.ofFn c.2.2) r.1 * e.om ν p + c.1 * ee 0 (t.1.take ln) r.1 * tenE 0 (swT a (t.1.drop ln) (f 1)) p } (List.ofFn c.2.1) r.1 (fun _ => 0) r.2
/-- from the order h, sub, E to the order sub, E, h -/
def rot6 {α} (r : List α) : List α := r.drop 6 ++ r.take 6
def PlE.rot (e : PlE K) : PlE K := { e with C := fun l al p r => e.C l al p (rot6 r), w := fun l r => e.w l (rot6 r) }
def tau (m I : ℕ) : ℕ := I / 2 ^ 6 + 2 ^ m * (I % 2 ^ 6)
variable [Fintype K] [CharP K 2] [Fintype Cell] {dK s X}
theorem sum_rot {nt} {r : List K} (l : r.length = 9 + nt) (F : K → ℕ → K) : ∑ I ∈ range (2 ^ (9 + nt)), F (eqT (rot6 r) I) I = ∑ I ∈ range (2 ^ (9 + nt)), F (eqT r I) (tau (3 + nt) I) := by
  have a := sum_app (r.take 6) (r.drop 6) (m := 6) (n := 3 + nt) (by simp; omega) fun v I => F v (tau (3 + nt) I)
  rw [List.take_append_drop, show 6 + (3 + nt) = 9 + nt by omega] at a
  rw [a, show 9 + nt = 3 + nt + 6 by omega, rot6, sum_app _ _ (by simp; omega), sum_comm]
  exact sum_congr rfl fun y _ => sum_congr rfl fun x m => by rw [tau, (dm (mem_range.mp m) y).1, (dm (mem_range.mp m) y).2, mul_comm (eqT _ y)]
theorem PlE.Exact.rot {e : PlE K} {Y nt fi nJ} (h : e.Exact Y (9 + nt) fi nJ) : e.rot.Exact Y (9 + nt) (fun I => fi (tau (3 + nt) I)) nJ := by
  have n : ∀ {r : List K}, r.length = 9 + nt → (rot6 r).length = 9 + nt := fun l => by simp [rot6]; omega
  refine ⟨fun l al p r a b => (h.c l al p _ a (n b)).trans (congrArg _ (funext fun x => ?_)), h.W, h.U, fun l r b j u v p w => (h.w l _ b j (n u) v p w).trans (congrArg _ (funext fun J => congrArg (· ^ _) ?_))⟩
  · simp only [Sys.pf, mle_eq, ip, b, n b]; exact sum_rot b fun v I => v * Y.ct l (fi I).1 (fi I).2.1 (fi I).2.2 x
  · simp only [push, sum_product]; exact sum_congr rfl fun x _ => by convert sum_rot u fun v I => if Y.pl l (fi I).1 (fi I).2.1 (fi I).2.2 x = some J then eqT b x * v else 0
theorem ptree_sim : ∀ k c v, Sim (fun a b => a = b ∧ a.1.length = c.length + k) (ptreeX dK s X k c v) (ptree dK s k c v)
  | 0, _, _ => sim_ret ⟨rfl, rfl⟩
  | k + 1, c, v => sim_rounds fun r l => sim_send fun _ => sim_check id fun _ => sim_chal fun t => by simpa [l, add_assoc, add_comm 1] using ptree_sim k (r.1 ++ [t]) _
theorem top_sim {e : SlotE K} {P : Slot K} {x nJ} {M : T2 K} {a lb L cf cg om} (he : e.Exact P x nJ) (n : P.n = a + (lb + 1)) (ho : ∀ ν, ν.length = P.n → Ext P.n (om ν) fun p => ∑ q ∈ range (2 ^ P.n), eqT ν q * M q p) :
    Sim (fun a b => a.Rep nJ b.v b.U b.w b.pb) (topX dK s X P.ln P.n P.no a lb { e with om := om } L cf cg) (P.top dK s x M a lb L cf cg) :=
  sim_chal fun f => (ptree_sim _ _ _).bind fun t _ y => y.1 ▸ sim_chal fun c => sim_rounds fun u hu => sim_rounds fun r hr => sim_send fun _ => sim_check (fun z => by
    have l := y.2
    simp only [ee] at z
    rw [ho _ (by simp) _ hr, eqP_ext 0 (by simp [hu]), eqP_ext 0 (by simp [hu, l]), tenE_eq 0 _ _ (by simp [swT, eqP, hr, l, n])] at z
    rw [mle_lin, z]; simp [mle_eq r.1 0, ip]) fun _ => sim_chal fun _ => sim_rounds fun _ hc => sim_ret ⟨rfl, he.F _ _ _ (by simp) hr hc, fun j => he.w _ _ j hc hu, he.pb _ _ hc hu⟩
end
/-- the program with the slots below cls 12 read as rows -/
def SlotProgramsModel.Prog.z12 (P : SlotProgramsModel.Prog) : Prog := { P with cls := P.cls.setIfInBounds 12 0 }
theorem z12_cls (P : SlotProgramsModel.Prog) (s) : P.z12.cls.getD s 0 = if s = 12 then 0 else P.cls.getD s 0 := by
  simp only [Prog.z12, Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds, @eq_comm _ 12]; split_ifs <;> rfl
theorem z12_up (P : SlotProgramsModel.Prog) {s} (l : s < 13) : KL.up P.z12 s = KL.up P s := by rw [KL.up, KL.up, z12_cls, if_neg (show ¬ s - 1 = 12 by omega)]; rfl
namespace KL
open Classical Rows
variable {L : KL} {P : SlotProgramsModel.Prog} {A : Clms Q} {TB W : T2 Q} (pub : ℕ → ℕ → Q) {al : ℕ}
theorem join_row (h : L.OK P A TB) (hW : ∀ J u, Bit (W J u)) (ha : al < 2 ^ L.g) {s i} (hs : s < 13) (hi : i < ((if s = 0 then P.ns else P.cls.getD (s - 1) 0) - P.cls.getD s 0) / 2 ^ s)
    (h2 : (L.slot P).err ((L.slot P).val ((L.slot P).env (L.x pub) L.nJ W (brev L.g al))) (brev L.n (P.cls.getD s 0 + i * 2 ^ s)) = 0) :
    P.rowv (wd (L.cl W al) (pub al)) (List.range' (P.cls.getD s 0 + i * 2 ^ s) (2 ^ s)) = 0 := by
    obtain ⟨t, et⟩ := (h.cls.2.2 s hs).2
    have p0 : 0 < 2 ^ s := by positivity
    have u : P.cls.getD s 0 + i * 2 ^ s + 2 ^ s ≤ up P s := by
      have := (Nat.le_div_iff_mul_le p0).mp hi; have := (h.cls.2.2 s hs).1; rw [Nat.succ_mul] at *; unfold up at *; omega
    have un : ∀ s < 13, up P s ≤ P.ns := fun s => by
      induction s with
      | zero => exact fun _ => le_rfl
      | succ s ih => exact fun l => (h.cls.2.2 s (by omega)).1.trans (ih (by omega))
    have ns := (un s hs).trans h.cls.1
    generalize hq : P.cls.getD s 0 + i * 2 ^ s = q at *
    have q2 : q = (t + i) * 2 ^ s := by rw [← hq, et]; ring
    have rw1 : ∀ p, q ≤ p → p < q + 2 ^ s → row (P.cls.getD · 0) p 12 = q := fun p a b => by
      rw [(row_eq h (by omega) (b.trans_le u) 12 le_rfl (by omega)).2, q2, Nat.div_eq_of_lt_le (q2 ▸ a) (by rw [Nat.succ_mul]; omega)]
    have rv : ∀ w l, P.rowv w l = (l.map fun p => P.fv w P.sa p * P.fv w P.sb p + P.fv w P.sc p).sum := fun w l => by induction l <;> simp_all [Prog.rowv]
    rw [rv, ← List.sum_toFinset _ List.nodup_range', ← h2, Slot.err, ← sum_brev, ← sum_filter]
    refine sum_congr (Finset.ext fun p => ?_) fun p m => ?_
    · simp only [List.mem_toFinset, List.mem_range'_1, mem_filter, mem_range, slot, decide_eq_true_eq, brev_brev (show q < 2 ^ L.n by omega), rw1 q le_rfl (by omega)]
      refine ⟨fun a => ?_, fun ⟨l, a⟩ => ?_⟩
      · have l : p < 2 ^ L.n := by omega
        rw [brev_brev l]; exact ⟨l, by have := un s hs; omega, rw1 p a.1 a.2⟩
      rw [brev_brev l] at a
      obtain ⟨s', l', b1, b2⟩ := cls_ex h a.1
      have e := a.2; rw [(row_eq h b1 b2 12 le_rfl (by omega)).2] at e
      have c1 := Nat.div_mul_le_self p (2 ^ s')
      obtain ⟨t', et'⟩ := (h.cls.2.2 s' l').2
      have c2 : P.cls.getD s' 0 ≤ q := by rw [← e, et', mul_comm]; exact Nat.mul_le_mul_right _ ((Nat.le_div_iff_mul_le (by positivity)).mpr (by rw [mul_comm]; omega))
      obtain rfl : s' = s := by
        by_contra n
        rcases lt_or_gt_of_ne n with n | n
        · have := (row_eq h b1 b2 (s - 1) (by omega) (by omega)).1; rw [up, if_neg (by omega)] at u; omega
        · have := (row_eq h (p := q) (s := s) (by omega) (by omega) (s' - 1) (by omega) (by omega)).1; rw [up, if_neg (by omega)] at b2; omega
      exact ⟨by omega, e ▸ Nat.lt_div_mul_add p0⟩
    · have l := mem_range.mp (mem_filter.mp m).1
      exact (congrArg₂ _ (congrArg₂ _ (val_eq pub h hW ha 0 l) (val_eq pub h hW ha 1 l)) (val_eq pub h hW ha 2 l)).symm
variable (L P) in
noncomputable def MT : T2 Q := fun q p => (if (L.slot P.z12).us p ∧ (L.slot P.z12).rw p = (L.slot P.z12).rw q then 1 else 0) - if brev L.n p < P.cls.getD 12 0 ∧ brev L.n q / 2 ^ 12 = brev L.n p / 2 ^ 12 then 1 else 0
variable (h : L.OK P.z12 A TB) (d : 2 ^ 12 ∣ P.cls.getD 12 0 ∧ P.cls.getD 12 0 ≤ P.cls.getD 11 0)
include h
theorem up_le : ∀ s < 13, up P s ≤ 2 ^ L.n
  | 0, _ => h.cls.1
  | s + 1, l => by have := (h.cls.2.2 s (by omega)).1; rw [z12_cls, if_neg (by omega), z12_up _ (by omega)] at this; exact this.trans (up_le s (by omega))
include d
theorem omT_ext (n : 12 ≤ L.n) (u : ∀ s < 13, 2 ^ s ∣ up P.z12 s) {ν : List Q} (l : ν.length = L.n) : Ext L.n (omS L P ν) fun p => ∑ q ∈ range (2 ^ L.n), eqT ν q * L.MT P q p := fun r e => by
  obtain ⟨⟨m, hm⟩, le⟩ := d
  have b : 2 ^ 12 * m ≤ 2 ^ L.n := hm ▸ le.trans (up_le h 12 (by omega))
  have pw : 2 ^ L.n = 2 ^ 12 * 2 ^ (L.n - 12) := by rw [← pow_add]; congr; omega
  have a : ∀ p, ∑ q ∈ range (2 ^ L.n), eqT ν q * L.MT P q p = 1 * (L.slot P.z12).om ν p + -1 * if brev L.n p < 2 ^ 12 * m then et (ν.take (L.n - 12)) (brev L.n p / 2 ^ 12) else 0 := fun p => by
    simp only [MT, mul_sub, sum_sub_distrib, hm, one_mul, neg_one_mul, ← sub_eq_add_neg]
    refine congrArg₂ _ (sum_congr rfl fun q _ => by split_ifs <;> simp) ?_
    by_cases y : brev L.n p < 2 ^ 12 * m; swap; simp only [y, false_and, if_false, mul_zero, sum_const_zero]
    have := et_sum (r := ν) (s := 12) (by omega) (2 ^ (L.n - 12)) fun y => if y = brev L.n p / 2 ^ 12 then 1 else 0
    rw [← pw, ← sum_et ν l fun v q => v * if q / 2 ^ 12 = brev L.n p / 2 ^ 12 then 1 else 0, l] at this
    simp only [y, true_and, if_true]; refine Eq.trans (by convert this) ?_
    simp only [mul_ite, mul_one, mul_zero, sum_ite_eq', mem_range]; exact if_pos (Nat.div_lt_of_lt_mul (pw ▸ brev_lt _ _))
  have c := et_sum (r := r) (s := 12) (by omega) m (et (ν.take (L.n - 12)))
  rw [funext a, mle_lin, ← om_ext h n u l r e, mle_eq, ip, e, sum_et r e fun v p => v * if p < 2 ^ 12 * m then et (ν.take (L.n - 12)) (p / 2 ^ 12) else 0,
    ← sum_subset (range_mono b) fun p _ m => by rw [if_neg (mt mem_range.mpr m), mul_zero], sum_congr rfl fun p m => by rw [if_pos (mem_range.mp m)], c, e,
    omS, omS, sum_range_succ _ 12, sum_range_succ _ 12, z12_up _ (by omega), z12_cls, if_pos rfl, hm, Nat.mul_div_cancel_left _ (by positivity),
    sum_congr rfl fun s (k : s ∈ range 12) => by rw [← z12_up P (by have := mem_range.mp k; omega), ← (z12_cls P s).trans (if_neg (mem_range.mp k).ne)]]
  simp only [pre, Nat.zero_div, sum_range_zero]; ring
/-- a b + c at slot p -/
def gv (P : SlotProgramsModel.Prog) (w : ℕ → Q) (p : ℕ) : Q := P.fv w P.sa p * P.fv w P.sb p + P.fv w P.sc p
theorem joinT (hW : ∀ J u, Bit (W J u)) (ha : al < 2 ^ L.g) (h1 : (L.sys P).Rows L.nJ W 3)
    (h2 : ∀ q < 2 ^ L.n, (L.slot P.z12).Rg (L.MT P q) ((L.slot P.z12).val ((L.slot P.z12).env (L.x pub) L.nJ W (brev L.g al))) = 0) :
    (∀ c d, P.ct[ctq P.inb c]? = some d → NPlaneb ((L.cl W al).cal c) d) ∧ P.Sat (wd (L.cl W al) (pub al)) := by
  refine ⟨(join (P := { P with ns := 0, cls := #[], clm := [] }) (A := { A with Tb := 0, vs := fun _ => none }) (TB := TB) pub ⟨h.inb, h.nu, h.ne, h.ct, h.term, by simp, by simp⟩ hW ha h1
    (fun _ _ _ _ => by simp [Slot.err, slot]) fun _ _ _ _ => by simp [rd1, TowerProofs.rd, ip]).1, fun r m => ?_⟩
  simp only [Prog.rows, List.mem_flatMap, List.mem_range, List.mem_map] at m
  obtain ⟨s, hs, i, hi, rfl⟩ := m
  obtain ⟨⟨m, hm⟩, le⟩ := d
  have rv : ∀ w l, P.z12.rowv w l = P.rowv w l := fun w l => by induction l with | nil => rfl | cons _ _ ih => rw [Prog.rowv, ih]; rfl
  have mo : ∀ k ≤ 12, 2 ^ 12 * m ≤ P.cls.getD (12 - k) 0 := fun k => by
    induction k with
    | zero => exact fun _ => hm.ge
    | succ k ih =>
      intro l; have := (h.cls.2.2 (12 - k) (by omega)).1; rw [z12_cls, z12_up _ (by omega), up, if_neg (show ¬ 12 - k = 0 by omega)] at this
      split_ifs at this with y; exacts [by rw [show 12 - (k + 1) = 11 by omega]; exact hm ▸ le, (ih (by omega)).trans this]
  have mo := mo (12 - s) (by omega); rw [show 12 - (12 - s) = s by omega] at mo
  have u : P.cls.getD s 0 + i * 2 ^ s < 2 ^ L.n := by
    have := (Nat.le_div_iff_mul_le (Nat.two_pow_pos s)).mp hi; have := up_le h s hs; have := Nat.two_pow_pos s; rw [Nat.succ_mul] at *; unfold up at *; omega
  have k := join_row pub h hW ha hs (i := if s = 12 then m + i else i) (by
    rw [← up, z12_up _ hs, z12_cls, up]; by_cases y : s = 12
    · subst y; simp only [if_true] at hi ⊢; omega
    · rwa [if_neg y, if_neg y])
  rw [show P.z12.cls.getD s 0 + (if s = 12 then m + i else i) * 2 ^ s = P.cls.getD s 0 + i * 2 ^ s by rw [z12_cls]; split_ifs with y; exacts [by rw [y, hm]; ring, rfl], rv] at k
  refine k (Eq.trans (sum_congr rfl fun p _ => ?_) (h2 _ (brev_lt L.n (P.cls.getD s 0 + i * 2 ^ s))))
  rw [MT, brev_brev u, hm, if_neg (show ¬ (_ ∧ _ / 2 ^ 12 = _) by omega)]; split_ifs <;> simp
omit d
theorem pair_eq (hW : ∀ J u, Bit (W J u)) {a lb J} (n : L.n = a + (lb + 1)) (l : J < 2 ^ (L.g + lb)) : (L.slot P.z12).pair (L.x pub) L.nJ W a lb J =
    (fun al i => (gv P (wd (L.cl W al) (pub al)) (2 * i), gv P (wd (L.cl W al) (pub al)) (2 * i + 1))) (brev L.g (J % 2 ^ L.g)) (brev lb (J / 2 ^ L.g)) := by
  have y : J / 2 ^ L.g < 2 ^ lb := Nat.div_lt_of_lt_mul (by rwa [← pow_add])
  have k : ∀ e < 2, Slot.G ((L.slot P.z12).val ((L.slot P.z12).env (L.x pub) L.nJ W (J % 2 ^ L.g))) (2 ^ a * (J / 2 ^ L.g + 2 ^ lb * e)) =
      gv P (wd (L.cl W (brev L.g (J % 2 ^ L.g))) (pub (brev L.g (J % 2 ^ L.g)))) (2 * brev lb (J / 2 ^ L.g) + e) := fun e t => by
    have z : J / 2 ^ L.g + 2 ^ lb * e < 2 ^ (lb + 1) := by have := Nat.mul_le_mul_left (2 ^ lb) (show e ≤ 1 by omega); rw [pow_succ]; omega
    have b : brev L.n (2 ^ a * (J / 2 ^ L.g + 2 ^ lb * e)) = 2 * brev lb (J / 2 ^ L.g) + e := by
      rw [n, ProgramTables.brev_add, Nat.mul_mod_right, brev_zero, Nat.mul_div_cancel_left _ (by positivity), brev_top _ _ z, (dm y e).1, (dm y e).2, mul_zero, zero_add]
    have v := fun k => val_eq pub h hW (brev_lt L.g (J % 2 ^ L.g)) k (b ▸ brev_lt L.n _)
    rw [← b, brev_brev (Nat.mod_lt _ (by positivity)), brev_brev (by rw [n, pow_add]; exact Nat.mul_lt_mul_of_pos_left z (by positivity)), b] at v
    rw [Slot.G, v, v, v]; rfl
  exact Prod.ext (k 0 two_pos) (by have := k 1 one_lt_two; rwa [mul_one] at this)
end KL
namespace Coin
variable {Msg Cell S : Type} [Fintype Cell] (c : Coin Cell)
theorem plainT {X} (dK : Msg → ℕ → Q) {L : KL} {P : SlotProgramsModel.Prog} {nt} (x : X ≤ 12 ∧ 64 ≤ c.n ∧ nt ≤ 10 ∧ 4 ≤ L.ne ∧ L.C * 2 ^ L.g ≤ 2 ^ nt ∧ P.ct.size ≤ 128 * L.C) {e : PlE Q}
    (he : e.Exact (L.sys P) (9 + nt) (fiP L.ne (9 + nt)) L.nJ) (lab) : ∃ lay', Sim (fun a b => ∀ j, (a j).Rep L.nJ (b j).v (b j).U (b j).w 0)
      (chalL lab (c.rd (5 + X) fun w (i : Fin (9 + nt + 13)) => w i) fun k => playersX dK (c.src X) X (9 + nt) ns e.rot 3 (List.ofFn k) 0) lay' ∧
    ∀ W, (∀ J u, Bit (W J u)) → ¬ (L.sys P).Rows L.nJ W 3 → Safe (1 / 2 ^ (128 + X)) (fun c : ℕ → Claim Q => ∃ j ≤ 3, (c j).False L.nJ W) lay' := by
  have su : ∀ {u}, (∃ I < 2 ^ (9 + nt), fiP L.ne (9 + nt) I = u) → ∃ I < 2 ^ (9 + nt), fiP L.ne (9 + nt) (tau (3 + nt) I) = u := fun ⟨I, l, e⟩ => by
    have a : I / 2 ^ (3 + nt) < 2 ^ 6 := Nat.div_lt_of_lt_mul (by rwa [← pow_add, show 3 + nt + 6 = 9 + nt by omega])
    have b := Nat.mod_lt I (Nat.two_pow_pos (3 + nt))
    exact ⟨I / 2 ^ (3 + nt) + 2 ^ 6 * (I % 2 ^ (3 + nt)), by rw [show 9 + nt = 6 + (3 + nt) by omega, pow_add 2 6]; omega, by rw [tau, (dm a _).1, (dm a _).2, Nat.mod_add_div, e]⟩
  refine ⟨_, sim_chal fun _ => players_sim he.rot _ _ _, fun W _ n => Sys.plain_safe' dK (c.src_ok x.1 x.2.1) (fun l i a d b y m z => su (fiP_surj x.2.2.2.1 i a d b y m (by_contra fun q => z ?_))) ?_ n⟩
  · have dead : ¬ eN L.ne y / 2 ^ L.g < L.C := fun t => q (lt_of_lt_of_le ((Nat.div_lt_iff_lt_mul (by positivity)).mp t) x.2.2.2.2.1)
    have w : ∀ l, (L.sys P).wv L.nJ W l i d y = 0 ∧ (L.sys P).ct l i d y = 0 := fun l => ⟨funext fun _ => by simp only [Sys.wv, KL.sys, n4, if_neg dead]; rfl, funext fun u => by
      simp only [KL.sys, n4]; rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (by omega)]; split_ifs <;> simp [Rows.plane, toK]⟩
    clear z
    induction l with
    | zero => rfl
    | succ l ih => funext u; simp only [Sys.low, Sys.form, w, ih, ip, Pi.zero_apply, mul_zero, sum_const_zero, add_zero]
  · have := c.draw (g := 5 + X) (π := fun w (i : Fin (9 + nt + 13)) => w i) (fun i : Fin (9 + nt + 13) => i.1) (Equiv.refl _) (fun _ => rfl) Fin.val_injective (fun i => by omega) (by omega) (by positivity)
      (dd 5 X (a := (9 + nt + 13 : ℕ)) (by exact_mod_cast (by omega : 9 + nt + 13 ≤ 2 ^ 5)))
    convert this
/-- every client meets the rows, and the list is the multiset of pairs at the special slots -/
def TopR (L : KL) (P : SlotProgramsModel.Prog) (lb : ℕ) (pub : ℕ → ℕ → Q) (l : ℕ → Q × Q) (W : ℕ → Rows.Client) : Prop := (∀ al < 2 ^ L.g, (∀ c d, P.ct[ctq P.inb c]? = some d → Rows.NPlaneb ((W al).cal c) d) ∧ P.Sat (SlotProgramsModel.wd (W al) (pub al))) ∧
  (range (2 ^ (L.g + lb))).val.map l = (range (2 ^ (L.g + lb))).val.map fun J => (fun al i => (KL.gv P (SlotProgramsModel.wd (W al) (pub al)) (2 * i), KL.gv P (SlotProgramsModel.wd (W al) (pub al)) (2 * i + 1))) (brev L.g (J % 2 ^ L.g)) (brev lb (J / 2 ^ L.g))
theorem topQ {X} (dK : Msg → ℕ → Q) (pub : S → ℕ → ℕ → Q) (l : S → ℕ → Q × Q) {L : KL} {P : SlotProgramsModel.Prog} {A : Clms Q} {TB : T2 Q} {L0 : LvX Q Cell S} {Ls} (lag) {lay lay' a lb gb}
    (h : (c.core X dK (L.sys P) L.nJ L0 Ls).OK (1 / 2 ^ (128 + X))) (hL : ∀ l ∈ L0 :: Ls, l.Exact) (x : X ≤ 12 ∧ 64 ≤ c.n ∧ L.n + L.g ≤ 30 ∧ 12 ≤ L.n ∧ L.n = a + (lb + 1) ∧ L.g + L.n ≤ 2 ^ gb ∧ gb ≤ 64)
    (hP : L.OK P.z12 A TB) (d : 2 ^ 12 ∣ P.cls.getD 12 0 ∧ P.cls.getD 12 0 ≤ P.cls.getD 11 0) (u : ∀ s < 13, 2 ^ s ∣ KL.up P.z12 s)
    (h1 : Sim (fun a b => ∀ j, (a j).Rep L.nJ (b j).v (b j).U (b j).w 0) lay lay')
    (h2 : ∀ W, (∀ J u, Bit (W J u)) → ¬ (L.sys P).Rows L.nJ W 3 → Safe (1 / 2 ^ (128 + X)) (fun c : ℕ → Claim Q => ∃ j ≤ 3, (c j).False L.nJ W) lay')
    {g : S → SlotE Q} (hg : ∀ s, (g s).Exact (L.slot P.z12) (L.x (pub s)) L.nJ) :
    IOP.Safe (1 / 2 ^ (128 + X)) (fun T o => (T[1]?.bind fun t => t 0) = some o.1 ∧ TopR L P lb (pub o.1) (l o.1) (L.cl ((c.core X dK (L.sys P) L.nJ L0 Ls).X T o)))
      (VF dK (c.src X) X lay 3 1 lag (pick 0 · [7, 6, 5, 2, 1, 0]) (pick 0 · [10, 9, 8, 4, 3]) tfQ L0 Ls fun s =>
        (topX dK (c.src X) X L.g L.n (10 + L.ub) a lb { g s with om := KL.omS L P } (l s) (c.rd (L.g + lb + X) fun w i => w i) (c.rd (gb + X) fun w => (w (L.n + L.g), fun i => w i, fun i => w (L.n + i)))).bind fun k => .ret fun _ => k) [] :=
  vf_sim h (fun _ _ => rfl) rfl rfl hL h1 (fun s => (top_sim (hg s) x.2.2.2.2.1 fun _ => KL.omT_ext hP d x.2.2.2.1 u).bind fun _ _ y => sim_ret fun _ => y) _ _ _
    (IOP.Safe.mono le_rfl (fun _ _ _ y => ⟨y.1, fun _ a => KL.joinT _ hP d (fun _ _ => h.cd _ _) a y.2.1 (y.2.2.1 _ (brev_lt _ _)), y.2.2.2.trans (Multiset.map_congr rfl fun _ m => KL.pair_eq _ hP (fun _ _ => h.cd _ _) x.2.2.2.2.1 (mem_range.mp m))⟩)
      (Core.soundS h h2 (R := fun s W => (L.slot P.z12).Top (L.x (pub s)) L.nJ W (L.MT P) a lb (l s)) fun W _ s n => ((L.slot P.z12).top_safe _ _ _ _ _ _ _ _ h.s x.2.2.2.2.1
        (by convert c.draw (g := L.g + lb + X) (π := fun w (i : Fin 2) => w i) (fun i : Fin 2 => i.1) (Equiv.refl _) (fun _ => rfl) Fin.val_injective (fun i => by omega) (by omega) (by positivity) (dd (L.g + lb) X (a := (2 ^ (L.g + lb) : ℕ)) (by norm_num)); rfl)
        (c.draw (Sum.elim (fun _ : Unit => L.n + L.g) (Sum.elim (fun i : Fin L.n => i.1) fun i : Fin L.g => L.n + i)) ((Equiv.sumArrowEquivProdArrow _ _ _).trans ((Equiv.funUnique _ _).prodCongr (Equiv.sumArrowEquivProdArrow _ _ _))) (fun _ => rfl)
          (by rintro (a | a | a) (b | b | b) e <;> simp only [Sum.elim_inl, Sum.elim_inr] at e <;> first | rfl | omega | (congr; omega)) (by rintro (a | a | a) <;> simp only [Sum.elim_inl, Sum.elim_inr] <;> omega)
          (by omega) (by positivity) (dd gb X (by show (L.n : ℝ) + L.g ≤ _; exact_mod_cast (by omega : L.n + L.g ≤ 2 ^ gb)))) n).bind fun _ a => ⟨0, one_pos, a⟩))
end Coin
#print axioms Coin.topQ
#print axioms Coin.plainT
end TowerProofs
