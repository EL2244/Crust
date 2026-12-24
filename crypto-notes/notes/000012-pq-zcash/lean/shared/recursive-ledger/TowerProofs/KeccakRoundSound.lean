import TowerProofs.KeccakSchedule
/-! VK is round-by-round sound for KeccakPrograms.Prog.Sat with Keccak-f on the live slots. -/
open Finset
namespace TowerProofs.ReferenceVerifier.Vk
open IP IndexMaps
attribute [local irreducible] instFintypeQ
variable {k : Vk} {Msg Cell : Type} [Fintype Cell] {c : Coin Cell} (dK : Msg → ℕ → Q)
theorem lnOf_bit {a b : ℕ → Ix → Q} (ha : ∀ s y, Bit (a s y)) (hb : ∀ s y, Bit (b s y)) (L) {z} (l : z < 64) : toK ((lnOf a b L).getLsbD z) = (if L % 2 = 0 then a else b) (L / 50) (L % 50 / 2, brev 6 z) := by
  rw [lnOf, BitVec.getLsbD_ofNat, Nat.testBit_ofBits_lt _ _ l, decide_eq_true l, Bool.true_and]; exact toK_dec (by split_ifs; exacts [ha _ _, hb _ _])
theorem reix {a b : ℕ → Ix → Q} (ha : ∀ s y, Bit (a s y)) (hb : ∀ s y, Bit (b s y)) (n) (F : T2 Q) : ∑ y ∈ IX, (TowerProofs.ip n (fun s => F (50 * s + 2 * y.1) (brev 6 y.2)) (a · y) + TowerProofs.ip n (fun s => F (50 * s + 2 * y.1 + 1) (brev 6 y.2)) (b · y)) =
    ∑ L ∈ range (50 * 2 ^ n), ∑ z ∈ range 64, F L z * toK ((lnOf a b L).getLsbD z) := by
  simp only [TowerProofs.ip, ← sum_add_distrib]
  rw [sum_split, sum_comm]; refine sum_congr rfl fun s _ => ?_
  rw [show range 50 = range (2 * 25) from rfl, sum_two, IX, sum_product]; refine sum_congr rfl fun l m => ?_
  have := mem_range.mp m
  rw [← sum_add_distrib, show range 64 = range (2 ^ 6) from rfl, ← sum_brev]; refine sum_congr rfl fun z o => ?_
  have o := mem_range.mp o
  rw [lnOf_bit ha hb _ o, lnOf_bit ha hb _ o, if_pos (by omega), if_neg (by omega), brev_brev o, add_comm (2 * l) (50 * s), add_comm (2 * l + 1), ← add_assoc]
  congr 3 <;> (try congr 1) <;> omega
theorem ap_q2 (m : ℕ → Q) (x y : TowerField.K) : Q.apl m (SlotProgramsModel.q2 x y) 128 = ∑ z ∈ range 64, m z * toK (x.getLsbD z) + ∑ z ∈ range 64, m (64 + z) * toK (y.getLsbD z) := by
  rw [KL.apl_eq, show 128 = 64 + 64 from rfl, sum_range_add]
  exact congrArg₂ _ (sum_congr rfl fun z o => by rw [Q.bit, SlotProgramsModel.q2, BitVec.getLsbD_append, if_pos (mem_range.mp o)]) (sum_congr rfl fun z _ => by rw [Q.bit, SlotProgramsModel.q2, BitVec.getLsbD_append, if_neg (by omega), Nat.add_sub_cancel_left])
theorem idx (m j : ℕ) : (k.P.mp[m]!)[j]! = (k.P.mp.getD m #[]).getD j 0 := by simp only [Array.getElem!_eq_getD]; rfl
theorem end_ok (h : k.Sched) {a b : ℕ → Ix → Q} (ha : ∀ s y, Bit (a s y)) (hb : ∀ s y, Bit (b s y)) (x j w) : TowerProofs.dot (k.rk c dK).nt w ((k.rk c dK).val x j a b 0) =
    (k.rk c dK).pub x w j + ∑ y ∈ IX, (TowerProofs.ip (k.LC + 6) ((k.rk c dK).Vi w · y) (a · y) + TowerProofs.ip (k.LC + 6) ((k.rk c dK).Vo w · y) (b · y)) := by
  simp only [rk]; rw [reix ha hb _ (k.vw w)]
  generalize lnOf a b = ln, pubK (dK x) (k.ni * k.nat j) = pub
  have M : 50 * (64 * k.f.nU) ≤ 50 * 2 ^ (k.LC + 6) := by have := h.az.2.2.2; rw [pow_add]; omega
  generalize 50 * 2 ^ (k.LC + 6) = N at M
  obtain ⟨p1, p2, p3⟩ := pull_dot h ln pub (nf := k.P.fx.length) _ [] (0, w) (h.pull 0 (Nat.zero_le _))
  have lin : ∀ (s : Finset ℕ) (F : ℕ → T2 Q), ∑ L ∈ range N, ∑ z ∈ range 64, (∑ i ∈ s, F i L z) * toK ((ln L).getLsbD z) = ∑ i ∈ s, ∑ L ∈ range N, ∑ z ∈ range 64, F i L z * toK ((ln L).getLsbD z) := fun s F => by
    simp only [sum_mul]; rw [sum_comm (s := s)]; exact sum_congr rfl fun _ _ => sum_comm
  simp only [vw, ← List.sum_toFinset _ h.ord.1, add_mul, sum_add_distrib, lin, h.az.2.2.1, zero_add, List.append_nil] at p1 ⊢
  refine Eq.trans p1.symm ?_
  rw [TowerProofs.dot, sum_range_add, ← fw, add_assoc, add_assoc, ← add_assoc (∑ _ ∈ k.ord.toFinset, _), add_left_comm (∑ _ ∈ range _, _), ← sum_add_distrib, ← sum_add_distrib]
  refine congrArg _ (congrArg₂ _ (Eq.trans (sum_subset (fun i m => mem_range.mpr (lt_size h (List.mem_toFinset.mp m))) fun i l m => ?_).symm (sum_congr rfl fun i m => ?_)) (sum_congr rfl fun i m => ?_))
  · have m := mt List.mem_toFinset.mpr m
    rw [tb, if_neg fun y => m (p2 i (List.mem_reverse.mp y)).1, tabl, if_pos (mem_range.mp l), if_neg m, mul_zero]
  · have m := List.mem_toFinset.mp m
    obtain ⟨y, e, u⟩ := h.ord.2 i m
    have np : (∀ c ls ps, y ≠ .sum c ls ps) → tb ln pub k 0 (k.cov 0 0).toList.reverse i = KeccakPrograms.wv k.P ln pub (k.wval ln pub) y := fun n => by
      have : ∀ l ≤ k.DM, i ∉ (k.cov l 0).toList := fun l o t => let ⟨_, _, _, _, z⟩ := (pull_dot h ln pub (nf := 0) _ [] (0, w) (h.pull l o)).2.1 i t; n _ _ _ (Option.some.inj (e.symm.trans z))
      rw [tb, if_neg fun t => this 0 (Nat.zero_le _) (List.mem_reverse.mp t), tabl_val h _ _ m fun ⟨l, o, t⟩ => this l (mem_Ioc.mp o).2 t, wval_eq h _ _ e]
    cases y with
    | sum => simp only [e, u.2, tb, tabl, lt_size h m, m, if_true, rem, Ioc_self, sum_empty, List.mem_reverse]; rcases u.1 with t | t <;> simp [t]
    | pub => rw [np (by simp)]; simp [e, u.1, KeccakPrograms.wv]
    | view v y z =>
      obtain ⟨v', l, e1, ⟨e2, e4⟩, e3⟩ := u
      have := lanes_sum ln e3 M fun t z => (k.P.mp[v]!)[if t then 64 + z else z]!
      simp only [np (by simp), e, e1, e4, zero_add, mul_assoc, ← mul_sum, KeccakPrograms.wv, SlotProgramsModel.ap, ap_q2, ← idx]
      refine congrArg _ (this.symm.trans (sum_congr rfl fun L _ => sum_congr rfl fun z _ => congrArg (· * _) ?_))
      obtain ⟨_, _, _, _, rfl⟩ := List.length_eq_four.mp e2
      simp [lsum]
  · have m := mem_range.mp m
    have n : k.P.w.size + i ∉ k.ord := fun t => by have := lt_size h t; omega
    have := lanes_sum ln (h.fx i _ (List.getElem?_eq_getElem m)) M fun t z => (if t then Q.of (2 ^ 64) else 1) * (k.P.mp[0]!)[z]!
    simp only [decide_eq_true_eq] at this
    simp only [mul_assoc, ← mul_sum, this]
    rw [fw, p3 _ n, tb, if_neg fun y => n (p2 _ (List.mem_reverse.mp y)).1, tabl, if_neg (by omega), Nat.add_sub_cancel_left, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem m, Option.elim_some, Option.getD_some,
      ← Q.apl_id (SlotProgramsModel.q2 _ _), ap_q2, mul_add, add_comm, mul_comm (w _), mul_sum]
    exact congrArg _ (congrArg _ (congrArg₂ _ (by simp only [Bool.false_eq_true, if_false, one_mul]; exact sum_congr rfl fun z o => by rw [(h.id z (mem_range.mp o)).1])
      (by rw [mul_sum]; exact sum_congr rfl fun z o => by rw [(h.id z (mem_range.mp o)).1, if_pos trivial, ← mul_assoc, (h.id z (mem_range.mp o)).2])))
structure GoodK (k : Vk) (q : Lv) (r : List Lv) (p : LvC ⊕ UdC) (s : List LvC) : Prop where
  lv : k.f.lv = q :: r ∧ q.fb = 1 ∧ Bot k.f q r s p
  con : k.f.CB = cbQ ∧ ∀ i < 4, lcQ.TH i = k.f.th i ∧ lcQ.RV i = k.f.v i
  sch : k.Sched
  num : k.f.X ≤ 12 ∧ k.f.gg + 3 + k.NRB ≤ 32 ∧ k.f.neu ≤ k.f.nU ∧ k.f.gg + 1 ≤ k.f.LN ∧ k.f.ns = 2 ^ (k.f.gg + 4) ∧ 0 < k.f.neu ∧ k.LC ≤ 16 ∧ 0 < k.P.az.length
/-- the same with any number of items a slot -/
structure GoodU (k : Vk) (q : Lv) (r : List Lv) (p : LvC ⊕ UdC) (s : List LvC) : Prop where
  lv : k.f.lv = q :: r ∧ q.fb = 1 ∧ Bot k.f q r s p
  con : k.f.CB = cbQ ∧ ∀ i < 4, lcQ.TH i = k.f.th i ∧ lcQ.RV i = k.f.v i
  sch : k.Sched
  num : k.f.X ≤ 12 ∧ k.f.gg + 3 + k.NRB ≤ 32 ∧ k.f.neu ≤ k.f.nU ∧ k.f.gg + 1 ≤ k.f.LN ∧ k.f.ns = k.ni * 2 ^ (k.f.gg + 4) ∧ 0 < k.f.neu ∧ k.LC ≤ 16 ∧ 0 < k.P.az.length
theorem GoodK.ni {q r p s} (h : k.GoodK q r p s) : k.ni = 1 := by rw [Vk.ni, h.num.2.2.2.2.1, Nat.div_self (Nat.two_pow_pos _)]
theorem GoodK.u {q r p s} (h : k.GoodK q r p s) : k.GoodU q r p s := ⟨h.lv, h.con, h.sch, by rw [h.ni, one_mul]; exact h.num⟩
instance {q r p s} : CoeOut (k.GoodK q r p s) (k.GoodU q r p s) := ⟨GoodK.u⟩
theorem isKec : (k.rk c dK).IsKec := ⟨rfl, rfl, ⟨rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl⟩
variable {q r p s} (h : k.GoodU q r p s) (m : 4096 ≤ c.n)
include h m
theorem rk_ok (L0 Ls) : (k.rk c dK).OK (k.core c dK L0 Ls) (1 / 2 ^ (128 + k.f.X)) := by
  have n := h.num; have o := (isKec (k := k) (c := c) dK).ok
  have cg := c.draw (g := 5 + k.f.X) (π := fun w (i : Fin (k.f.gg + 3 + k.NRB)) => w (if i < k.f.gg then k.f.gg - 1 - i else i)) (fun i : Fin (k.f.gg + 3 + k.NRB) => if i < k.f.gg then k.f.gg - 1 - i else i) (Equiv.refl _) (fun _ => rfl)
    (fun a b e => Fin.ext (by dsimp only at e; split_ifs at e <;> omega)) (fun i => by split_ifs <;> omega) (by omega) (by positivity) (Coin.dd 5 _ (a := (k.f.gg + 3 + k.NRB : ℕ)) (by exact_mod_cast n.2.1))
  exact ⟨c.one (by omega) (by omega) (by positivity) (Coin.dd 9 _ (by norm_num)), cg, xb_ok cantorQ, o.1, o.2.1, o.2.2, fun a b X l t => RK.inst_ok rfl X l (t.trans (add_comm _ _)),
    fun x j a b _ ha hb => st_ok h.sch _ _ (end_ok dK h.sch ha hb x j) _ le_rfl _⟩
theorem safeU : IOP.Safe (1 / 2 ^ (128 + k.f.X)) (fun T o => let N := k.core c dK (lv0 c dK k.f q p) (lvs c dK k.f 1 r s)
    (T[1]?.bind fun t => t 0) = some o.1 ∧ ∀ j < 2 ^ (k.f.gg + 3), let ln := lnOf ((k.rk c dK).In N (N.X T o) j) ((k.rk c dK).Out N (N.X T o) j)
      k.P.Sat ln (pubK (dK o.1) (k.ni * k.nat j)) (k.wval ln (pubK (dK o.1) (k.ni * k.nat j))) ∧ ∀ t < 64 * k.f.neu, (KeccakPrograms.gate ln t).2 = KeccakPerm.f (KeccakPrograms.gate ln t).1) (k.VK c dK q r p s) [] := by
  have n := h.num; have S := h.sch
  obtain ⟨o, ex⟩ : (k.core c dK (lv0 c dK k.f q p) (lvs c dK k.f 1 r s)).OK (1 / 2 ^ (128 + k.f.X)) ∧ ∀ l ∈ lv0 c dK k.f q p :: lvs c dK k.f 1 r s, l.Exact := by
    have b := h.lv.2.2
    cases p with
    | inl p =>
      obtain ⟨a, b, _, d, e, x, y, u⟩ := b
      have o := Coin.lvC_ok (fun s => decQ k.f 0 7 (dK s)) a b d (e.fit m)
      have i := lvs_ok dK m 1 r s (lv0 c dK k.f q (.inl p)).toLv (by show Up k.f p.k (8 + 2 + (p.nv - 10)) r s; rwa [Nat.add_sub_cancel' d])
      exact ⟨c.core_ok n.1 m ⟨n4_bits _ _ _, Nat.zero_le _⟩ ⟨rfl, by show p.R + (8 + 2 + (p.nv - 10)) = 6 + (k.f.LN + 10); omega⟩ (fun _ _ => decQ_fix k.f h.con.1 7 _ _) (e.1 ▸ o.1) i.1, List.forall_mem_cons.mpr ⟨o.2, i.2⟩⟩
    | inr p =>
      obtain ⟨a, _, e, x, y, u⟩ := b
      have o := Coin.lvF_ok (fun s => decQ k.f 0 p.R (dK s)) a (e.fit m)
      have i := lvs_ok dK m 1 r s (lv0 c dK k.f q (.inr p)).toLv u
      exact ⟨c.core_ok n.1 m ⟨n4_bits _ _ _, Nat.zero_le _⟩ ⟨rfl, by show p.R + p.nv = 6 + (k.f.LN + 10); omega⟩ (fun _ _ => decQ_fix k.f h.con.1 7 _ _) (e.1 ▸ o.1) i.1, List.forall_mem_cons.mpr ⟨o.2, i.2⟩⟩
  have ro := rk_ok dK h m (lv0 c dK k.f q p) (lvs c dK k.f 1 r s)
  refine IOP.Safe.mono le_rfl (fun T a _ y => ⟨y.1, fun j l => ?_⟩) (RK.vx_sim _ _ o (fun _ _ => rfl) rfl rfl ex _ _ _ (RK.sound ro o))
  generalize k.core c dK _ _ = N at *
  have hW : ∀ J u, Bit (N.X T a J u) := fun _ _ => o.cd _ _
  generalize N.X T a = W at *
  intro ln
  have row : ∀ i < 2 ^ k.NRB, ∀ t < k.P.w.size + k.P.fx.length, (if i < k.P.az.length then k.P.az.getD i 0 else k.P.w.size + (i - k.P.az.length)) = t → k.tabl ln (pubK (dK a.1) (k.ni * k.nat j)) k.DM t = 0 := fun i u t v e => by
    have := y.2 j l i u; simp only [rk, e, TowerProofs.dot, ite_mul, one_mul, zero_mul, sum_ite_eq, mem_range, v, if_true, R, List.length_map, List.length_range] at this; exact this
  have az := S.az
  refine ⟨⟨fun i x e => wval_eq S _ _ e, fun i u => ?_, fun x u => ?_⟩, fun t u => funext fun i => BitVec.eq_of_getLsbD_eq fun z v => ?_⟩
  · obtain ⟨t, v, rfl⟩ := List.getElem_of_mem u
    rw [← tabl_val S _ _ (l := k.DM) (az.1 _ u) (by simp [Pl])]; exact row t (by omega) _ (by have := lt_size S (az.1 _ u); omega) (by simp [v])
  · obtain ⟨t, v, rfl⟩ := List.getElem_of_mem u
    simpa [tabl, v, CharTwo.add_eq_zero] using row (k.P.az.length + t) (by omega) (k.P.w.size + t) (by omega) (by simp)
  have lb := fun L z (v : z < 64) => lnOf_bit (a := (k.rk c dK).In N W j) (b := (k.rk c dK).Out N W j) (fun _ _ => rd_bit hW _ _) (fun _ _ => RK.St_bit ro hW ..) L v
  have pl : (k.rk c dK).pl ((k.rk c dK).fi j t).1 ((k.rk c dK).fi j t).2.1 ((k.rk c dK).fi j t).2.2 = (k.rk c dK).pi j t ∧ ((k.rk c dK).pi j t).isSome := by
    simp only [rk, dm (brev_lt k.f.gg _), brev_brev (show t / 64 < 2 ^ k.LC by omega), brev_brev (Nat.mod_lt j (Nat.two_pow_pos _)), if_pos (show t / 64 < k.f.neu by omega), if_pos (show t / 64 < k.f.nU by omega)]; simp
  have := RK.kec_join (isKec dK) (N := N) (W := W) (pl.1 ▸ pl.2) (l := List.ofFn (KeccakPrograms.gate ln t).1) (fun u w z v => by
    rw [List.getD_eq_getElem _ _ (by simpa using w), List.getElem_ofFn, RK.St]; dsimp only; rw [pl.1]
    refine ((lb _ z v).trans ?_).symm
    rw [if_pos (by simp only; omega), show (50 * t + 2 * u) / 50 = t by omega, show (50 * t + 2 * u) % 50 / 2 = u by omega]; rfl) i i.2 z v
  have e := lb (50 * t + 2 * i + 1) z v
  rw [if_neg (by omega), show (50 * t + 2 * i + 1) / 50 = t by omega, show (50 * t + 2 * i + 1) % 50 / 2 = i by omega] at e
  have inj : ∀ x y : Bool, (toK x : Q) = toK y → x = y := fun x y => by cases x <;> cases y <;> simp [toK]
  exact inj _ _ (e.trans this)
omit h in
theorem safeK (h : k.GoodK q r p s) : IOP.Safe (1 / 2 ^ (128 + k.f.X)) (fun T o => let N := k.core c dK (lv0 c dK k.f q p) (lvs c dK k.f 1 r s)
    (T[1]?.bind fun t => t 0) = some o.1 ∧ ∀ j < 2 ^ (k.f.gg + 3), let ln := lnOf ((k.rk c dK).In N (N.X T o) j) ((k.rk c dK).Out N (N.X T o) j)
      k.P.Sat ln (pubK (dK o.1) (k.nat j)) (k.wval ln (pubK (dK o.1) (k.nat j))) ∧ ∀ t < 64 * k.f.neu, (KeccakPrograms.gate ln t).2 = KeccakPerm.f (KeccakPrograms.gate ln t).1) (k.VK c dK q r p s) [] := by
  have := safeU dK h.u m; simp only [h.ni, one_mul] at this; exact this
#print axioms safeK
end TowerProofs.ReferenceVerifier.Vk
