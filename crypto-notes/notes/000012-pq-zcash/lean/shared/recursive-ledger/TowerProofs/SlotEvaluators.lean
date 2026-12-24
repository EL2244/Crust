import TowerProofs.FormatClaims
import TowerProofs.ReferenceTerms
/-! HT and HK for the evaluators slotE (formats without alternatives). -/
open Finset
namespace TowerProofs.ReferenceVerifier
open IndexMaps WeightExact
variable {Msg Cell : Type} [Fintype Cell] (C : Cx Msg Cell) {f : Fmt} {L : KL} {P : SlotProgramsModel.Prog} {TB : T2 Q}
/-- the format describes the layout L and the program P (decidable) -/
structure Fits (f : Fmt) (L : KL) (P : SlotProgramsModel.Prog) : Prop where
  e : f.gg = L.g ∧ f.C = L.C ∧ f.H = L.H ∧ f.nu = L.nu ∧ lg f.nu = L.ub ∧ f.neu = L.C ∧ f.al = []
  p : f.sp = L.n ∧ f.pns = P.ns ∧ ∀ s, f.cls s = P.cls.getD s 0
  n : 12 ≤ L.n ∧ 0 < L.nu ∧ L.g + 1 ≤ f.LN ∧ 4 * L.C + L.H ≤ f.nU ∧ 1 + f.nm + f.np ≤ 2048
  z : P.form.getD 0 [] = [] ∧ ∀ k, (KL.sel P k).size ≤ P.ns
  c : ∀ q ∈ f.clm, q.1 < 48 ∧ [0, 2, 5, 1, 3, 4, 6, 7].filterMap (q.2.getD · none) ≠ []
  k : f.clm.length ≤ 2 ^ lg f.clm.length ∧ lg f.clm.length ≤ f.sp ∧ f.voff < 2 ^ f.sp ∧ ∀ q ∈ f.fac, q.1 < 8 ∧ lg q.2.2 ≤ f.gb q.1 ∧ lg q.2.2 ≤ f.sp ∧ q.2.1 < 2 ^ f.sp
theorem hT {A} (x : Fits f L P) (h : L.OK P A TB) (ht : ∀ F, C.tv f.tab F = SlotProgramsModel.tabP P (vx F) (SlotProgramsModel.inner P.view (vx F))) (sb) {S : LV} (s : f.nm ≤ S.length) : C.HT f sb S (slotE f L P TB (C.dl S)) := by
  obtain ⟨_, _, _, _, _, _, ne, nJ⟩ := L
  obtain ⟨rfl, rfl, rfl, rfl, rfl, e6, e7⟩ := x.e
  obtain rfl := x.p.1
  have n := x.n; have nu := h.nu
  dsimp only at n nu e6
  have un : ∀ s < 13, KL.up P s ≤ P.ns := fun s => by
    induction s with
    | zero => exact fun _ => le_rfl
    | succ s ih => exact fun l => (h.cls.2.2 s (by omega)).1.trans (ih (by omega))
  refine ⟨fun nu rho a b => ?_, fun t rho rc rp v a b c d => ⟨rfl, fun r l => ⟨?_, ?_⟩, fun j _ RS l => ?_⟩⟩
  · refine Eq.trans ?_ (d_omega C.tv C.ρ f x.p n.1 (fun s k => ⟨(h.cls.2.2 s k).1, (un s k).trans h.cls.1⟩) a b.ge).symm
    simp only [slotE, KL.omS, List.take_take, min_eq_left (Nat.sub_le _ _)]; rfl
  · simp only [Fmt.uK, Fmt.FB, Fmt.tailCl, if_pos e7, x.p.2.1]
    exact (d_TP C.tv C.ρ _ h ⟨n.1, n.2.1⟩ x.z ht ⟨b, c, l, a⟩).symm
  · have p := d_pubs C.tv C.ρ f (rp := rp) s
    simp only [Fmt.tailCl, slotE, KL.pbS]
    refine congrArg₂ (· * ·) ?_ (Eq.trans ?_ (d_pb C.tv C.ρ (PB := f.pubs S rp) (by omega) l).symm)
    · have t := d_tp C.tv C.ρ (nu := f.nu) (u := 2 * (f.nu - 1)) c (Nat.lt_succ_self _) (by omega)
      have u := et_blk (r := (rc.map (den C.tv C.ρ)).take 9) (s := 3) (by simp; omega) 0 0 (by norm_num)
      rw [show ((rc.map (den C.tv C.ρ)).take 9).length - 3 = 6 by simp; omega, List.take_take, List.drop_take] at u
      rw [d_R _ _ _ _ (Nat.lt_succ_self _), if_pos (by omega), show 2 * (f.nu - 1) / 2 = (8 * f.nu - 8) / 8 by omega, d_mul] at t
      refine (congrArg₂ (· * ·) u t.symm).trans (Eq.symm ((d_mul _ _ _ _).trans ?_))
      rw [d_mul, d_R _ _ _ _ (by omega), d_mul, show (8 * f.nu - 8) % 8 = 0 by omega, d_eqt _ _ _ (Nat.two_pow_pos _), d_eqt _ _ _ (Nat.two_pow_pos _)]
      simp only [sl, List.map_take, List.map_drop, show min 6 9 = 6 from rfl]; ring
    · simp only [p.1, p.2, d]; rfl
  · simp only [Cx.wK, Cx.E, Fmt.tailCl, Fmt.ET, Fmt.T0, Fmt.icT, e6, Cx.dl, slotE, wKs]
    unfold Cx.D
    rw [d_lane C.tv C.ρ (ub := lg f.nu) ⟨by omega, by omega, by rw [pow_succ]; omega⟩ ⟨by simp [R], fun u k => d_tp _ _ c k (by omega)⟩, d_ic, ee_take _ _ _ (by simp [d]), List.map_drop, List.map_take]
theorem chunk_eq (A : Clms Q) (a : ℕ → List Q) : ∀ n, (∀ i < n, (a i).length = A.gb i) → ((List.range n).flatMap a).length = A.off n ∧ (∀ i < n, A.chunk ((List.range n).flatMap a) i = a i) ∧
    ∀ y < 2 ^ A.off n, A.tens (fun i => eqT (a i)) n y = eqT ((List.range n).flatMap a) y
  | 0, _ => ⟨rfl, by simp, fun y l => by obtain rfl : y = 0 := by simpa [Clms.off] using l
                                         rfl⟩
  | n + 1, h => by
    obtain ⟨b, c, d⟩ := chunk_eq A a n fun i l => h i (by omega)
    have o : ∀ i, A.off (i + 1) = A.off i + A.gb i := fun i => sum_range_succ _ _
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    refine ⟨by simp [b, o, h], fun i l => ?_, fun y _ => by rw [Clms.tens, eqT_app, b, d _ (Nat.mod_lt _ (by positivity))]⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp l with l | rfl
    · have : A.off (i + 1) ≤ A.off n := sum_le_sum_of_subset (range_mono l)
      rw [← c i l, Clms.chunk, Clms.chunk, List.drop_append_of_le_length (by have := o i; omega), List.take_append_of_le_length (by have := o i; rw [List.length_drop]; omega)]
    · rw [Clms.chunk, ← b, List.drop_left, ← h i l, List.take_length]
theorem hK (x : Fits f L P) (nd : (f.clm.map (·.2)).eraseDups.Nodup) (ht : ∀ t v, (∀ i < 8, (v.getD (go i) []).length ≤ 2 ^ f.gb (go i)) → C.tv t v = KL.tv (clms f TB) TB t v) (sb S) :
    C.HK f sb (slotE f L P TB S) (clms f TB) := by
  have ch : ∀ a : ℕ → LV, (∀ i < 8, (a i).length = (clms f TB).gb i) → _ := fun a l => chunk_eq (clms f TB) (fun i => C.dl (a i)) 8 fun i k => by simp [Cx.dl, l i k]
  have gd : ∀ (a : ℕ → LV) (η : LV) (F : LV → LV), ∀ i < 8, ([a 2, a 1, a 0, a 5, a 4, a 3, a 7, a 6, η].map F).getD i [] = F (a (go i)) := fun a η F i k => by interval_cases i <;> rfl
  refine ⟨⟨rfl, rfl, rfl, fun _ _ => rfl⟩, fun a η fm l k _ => ?_, fun a η r be l k m => ?_⟩ <;> obtain ⟨c1, c2, c3⟩ := ch a l <;>
    rw [show C.dl ((List.range 8).flatMap a) = (List.range 8).flatMap fun i => C.dl (a i) from List.map_flatMap]
  · simp only [Fmt.grT, x.e.2.2.2.2.2.2]
    refine (d_gr C.tv C.ρ f TB _ ((List.mergeSort_perm _ _).nodup_iff.mpr nd) (fun q m => by simpa using ⟨_, m⟩) (fun k m => ?_) ⟨k, x.k.1⟩ (fun q _ => dot [] (g _ q.1)) (fun q m _ => ?_) _ fun i k => ?_).symm
    · obtain ⟨t, m⟩ : ∃ t, (t, k) ∈ f.clm := by simpa using m
      exact (x.c _ m).2
    · have v : ∀ i < 8, ((([a 2, a 1, a 0, a 5, a 4, a 3, a 7, a 6, η].take 8).map fun l => eqt l).map (List.map (den C.tv C.ρ))).getD (go i) [] = (eqt (a i)).map (den C.tv C.ρ) := fun i k => by interval_cases i <;> rfl
      rw [d_dot, List.map_nil, List.sum_nil, zero_add, d_R _ _ _ _ (by have := (x.c q m).1; omega), d_tab, ht _ _ fun i k => by rw [v i k, List.length_map, l_eqt _ (by positivity), min_self, l i k]; rfl, mle_eq, c1, ip_comm]
      refine sum_congr rfl fun y hy => congrArg _ ((KL.tens_congr _ 8 (fun i k y b => ?_) y (mem_range.mp hy)).trans (c3 y (mem_range.mp hy)))
      rw [v i k, ← d_g, ← l i k, d_eqt _ _ _ (brev_lt _ _), ← et_brev (by simp) (brev_lt _ _), brev_brev (l i k ▸ b)]; rfl
    · rw [Fmt.ZT, gd _ _ _ _ (go_go i k).2, (go_go i k).1, d_Z _ _ _ _ (Nat.zero_le _), List.take_of_length_le (by simp), c2 i k, ← et_brev rfl (by positivity), KL.brev_zero]; rfl
  · refine Eq.symm ((d_dot _ _ _ _).trans ?_)
    rw [d_0, add_zero, List.map_map]
    refine (zi_sum 0 (fun (q : ℕ × ℕ × ℕ) m => den C.tv C.ρ (g (pw be (f.fac.length + 2)) (m + 1) * prod 1 ((R (f.sp - lg q.2.2)).map fun i => if q.2.1.testBit (f.sp - 1 - i) then g r i else g r i + 1)) *
      den C.tv C.ρ (g (([a 2, a 1, a 0, a 5, a 4, a 3, a 7, a 6, η].map fun l => (l.reverse.zip r.reverse).scanl (fun q x => q * (x.2 + x.1 + 1)) (1 : Tm)).getD q.1 []) (lg q.2.2) *
        g ((Fmt.ZT [a 2, a 1, a 0, a 5, a 4, a 3, a 7, a 6, η]).getD q.1 []) (lg q.2.2))) (f.fac ++ [(8, f.voff, f.clm.length)]) 0).trans (sum_congr (by simp [clms]) fun i b => ?_)
    have b : i < f.fac.length + 1 := mem_range.mp b
    have p : den C.tv C.ρ (g (pw be (f.fac.length + 2)) (0 + i + 1)) = C.D be ^ (i + 1) := by rw [d_g, d_pw _ _ _ (by omega)]; simp [R, b]
    simp only [slotE, Fmt.ZT]; split_ifs with y
    · have q := x.k.2.2.2 _ (show f.fac.getD i 0 ∈ f.fac by simp [y])
      have t := l _ (go_go _ q.1).2; simp only [clms, (go_go _ q.1).1] at t
      rw [List.getD_append _ _ _ _ y, gd _ _ _ _ q.1, gd _ _ _ _ q.1, d_kap _ _ _ m q.2.2.2 q.2.2.1 (t ▸ q.2.1), p, show (clms f TB).grp i = go (f.fac.getD i 0).1 from rfl, c2 _ (go_go _ q.1).2]
      simp only [kapV, Cx.dl, List.length_map]
    · rw [List.getD_append_right _ _ _ _ (by omega), show i - f.fac.length = 0 by omega]
      refine (d_kap _ _ _ m x.k.2.2.1 x.k.2.1 k.ge).trans ?_
      rw [p]; simp only [kapV, Cx.dl, List.length_map, k]; rfl
#print axioms hT
#print axioms hK
end TowerProofs.ReferenceVerifier
