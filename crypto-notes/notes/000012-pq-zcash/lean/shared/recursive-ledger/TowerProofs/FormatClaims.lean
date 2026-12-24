import TowerProofs.ColumnWeights
/-! The exactness half: the claims of a format, exact evaluators, TP, the grouped check of ACC, symbols. -/
open Finset
namespace TowerProofs.ReferenceVerifier.WeightExact
open IndexMaps
variable (tv : ℕ → List (List Q) → Q) (ρ : ℕ → Q)
local notation "D" => den tv ρ
def vx (F : List (List Q)) (i y : ℕ) : Q := (F.getD i []).getD y 0
theorem d_tab (t F) : D (tabT t F) = tv t (F.map (List.map D)) := by
  refine congrArg (tv t) ?_
  induction F with
  | nil => rfl
  | cons l F ih => rw [List.foldr_cons, List.map_cons, ← ih]; induction l <;> simp_all [ev2, den]
theorem d_flat (e : LV) {m} (h : e.length = m) (p : 0 < m) : ∀ (s : LV) (i), D (g (s.flatMap fun x => e.map (x * ·)) i) = D (g s (i / m)) * D (g e (i % m))
  | [], _ => by simp
  | x :: s, i => by
    rw [List.flatMap_cons, g]
    by_cases l : i < m
    · rw [List.getD_append _ _ _ _ (by simpa [h] using l), Nat.div_eq_of_lt l, Nat.mod_eq_of_lt l]; simp [h, l]
    · rw [List.getD_append_right _ _ _ _ (by simp; omega), ← g, d_flat e h p s, List.length_map, h, Nat.div_eq_sub_div p (not_lt.mp l), Nat.mod_eq_sub_mod (not_lt.mp l)]; rfl
/-- the claims of the child's program, in round order -/
def clms (f : Fmt) (TB : T2 Q) : Clms Q where
  kv := lg f.clm.length
  nf := f.fac.length
  gbe := lg (f.fac.length + 1)
  gb i := f.gb (go i)
  Tb c := (f.clm[brev (lg f.clm.length) c]?).elim 0 fun q => TB q.1
  grp m := go (f.fac.getD m 0).1
  vs c := some (brev f.sp (f.voff + brev (lg f.clm.length) c))
  fa c i := (f.clm[brev (lg f.clm.length) c]?).bind fun q => if i < 8 then q.2.getD (go i) none else none
  sl m t := let q := f.fac.getD m 0; if brev (f.gb q.1) t < 2 ^ lg q.2.2 then some (brev f.sp (q.2.1 + brev (f.gb q.1) t)) else none
def kapV (n : ℕ) (c : List Q) (off k : ℕ) (r : List Q) : Q := et (c.take (c.length - k)) 0 * ee 0 (c.drop (c.length - k)).reverse (r.drop (n - k)).reverse * et (r.take (n - k)) (off / 2 ^ k)
/-- evaluators in the code's form; the tables are exact by definition -/
noncomputable def slotE (f : Fmt) (L : KL) (P : SlotProgramsModel.Prog) (TB : T2 Q) (S : List Q) : SlotE Q where
  om := KL.omS L P
  F t r c u := mle u fun u => mle c fun b => ∑ k ∈ range (2 ^ 2), eqT t k * mle r fun p => (L.slot P).F k p b u
  w := wKs L.g L.C L.H L.ub
  pb := KL.pbS L (pubV f S) (1 + f.nm + f.np)
  Tb i r := mle r ((clms f TB).Tb i)
  kt η pt m := if m < f.fac.length then kapV f.sp ((clms f TB).chunk pt ((clms f TB).grp m)) (f.fac.getD m 0).2.1 (lg (f.fac.getD m 0).2.2) else kapV f.sp η f.voff η.length
theorem go_go : ∀ i < 8, go (go i) = i ∧ go i < 8 := by decide
theorem slotE_exact {f : Fmt} {L : KL} {P TB} (S) (h : L.OK P (clms f TB) TB) (n : 12 ≤ L.n ∧ 9 + L.g ≤ L.nJ ∧ 1 + f.nm + f.np ≤ 2 ^ 11) (u : ∀ s < 13, 2 ^ s ∣ KL.up P s)
    (a : ∀ q ∈ (8, f.voff, f.clm.length) :: f.fac, lg q.2.2 ≤ f.sp ∧ 2 ^ lg q.2.2 ∣ q.2.1 ∧ q.2.1 + 2 ^ lg q.2.2 ≤ 2 ^ f.sp) (b : ∀ q ∈ f.fac, q.1 < 8 ∧ lg q.2.2 ≤ f.gb q.1) :
    (slotE f L P TB S).Exact (L.slot P) (L.x (pubV f S)) L.nJ ∧ (slotE f L P TB S).ExactA (clms f TB) f.sp := by
  refine ⟨⟨fun _ => KL.om_ext h n.1 u, fun _ _ _ _ _ _ _ _ => rfl, fun _ _ j x y => wK_ext j x y n.2.1,
    fun _ _ => KL.pb_ext h.nu.2 ⟨by omega, n.2.2, fun _ k l => by rw [pubV, if_neg (by omega), if_neg (by omega)]⟩⟩, fun _ _ _ => rfl, fun η pt m x y => ?_⟩
  simp only [slotE, Clms.kt]
  by_cases l : m < f.fac.length
  · have q : f.fac.getD m 0 ∈ f.fac := by simp [l]
    have a := a _ (List.mem_cons_of_mem _ q); have b := b _ q
    have : ((clms f TB).chunk pt ((clms f TB).grp m)).length = f.gb (f.fac.getD m 0).1 := by
      have : (clms f TB).off (go (f.fac.getD m 0).1) + f.gb (go (go (f.fac.getD m 0).1)) ≤ (clms f TB).off 8 := (sum_range_succ _ _).ge.trans (sum_le_sum_of_subset (range_mono (go_go _ b.1).2))
      simp only [Clms.chunk, List.length_take, List.length_drop, y]; simp only [clms, (go_go _ b.1).1] at this ⊢; omega
    rw [if_pos l, if_pos (show m < (clms f TB).nf from l)]
    exact run_ext (this ▸ b.2) a.1 a.2.1 a.2.2 fun t _ => by rw [this]; rfl
  · have a := a _ List.mem_cons_self
    rw [if_neg l, if_neg (show ¬ m < (clms f TB).nf from l), ← x]; simp only [clms] at x ⊢; simp only [← x] at a ⊢
    exact run_ext le_rfl a.1 a.2.1 a.2.2 fun t _ => (if_pos (brev_lt _ _)).symm
/-- TP at the factors of tail and batch -/
theorem d_TP {f : Fmt} {L : KL} {P A TB} (S) (h : L.OK P A TB) (n : 12 ≤ L.n ∧ 0 < L.nu) (z : P.form.getD 0 [] = [] ∧ ∀ k, (KL.sel P k).size ≤ P.ns) {t} (ht : ∀ F, tv t F = SlotProgramsModel.tabP P (vx F) (SlotProgramsModel.inner P.view (vx F)))
    {rho rc r s : LV} (l : rho.length = L.n ∧ rc.length = 10 + L.ub ∧ r.length = 11 ∧ s.length = 2) :
    D (tabT t [eqt (sl rho (L.n - 6) 6), eqt (sl rho (L.n - 12) 6), eqt (rho.take (L.n - 12)) ((P.ns + 4095) / 4096), eqt (r.drop 5), (eqt [g rc (9 + L.ub)]).flatMap fun x => (eqt (r.take 5)).map (x * ·),
      eqt s, eqt (rc.take 6), (R (8 * L.nu - 7)).map fun i => g (eqt (sl rc 9 L.ub) L.nu) (i / 8) * g (eqt (sl rc 6 3)) (i % 8)]) = (slotE f L P TB S).F (s.map D).reverse (rho.map D) (rc.map D) (r.map D) := by
  rw [d_tab, ht]
  have q : ∀ (v : LV) (k i), v.length = k → i < 2 ^ k → D (g (eqt v) i) = et (v.map D) i := fun v k i a b => d_eqt _ _ _ (a ▸ b)
  refine KL.tabP_eq h n.1 z (by simp [l]) (by simp [l]) (by simp [l]) (fun i k => ?_) (fun i k => ?_) (fun i k => ?_) fun i k => ?_ <;>
    simp only [vx, List.map_cons, List.getD_cons_succ, List.getD_cons_zero, ← d_g, ← List.map_drop, ← List.map_take]
  · refine ⟨?_, q _ 6 _ (by simp [sl]; omega) k, q _ 6 _ (by simp [l]) k, ?_, q _ 6 _ (by simp; omega) k⟩
    · rw [q _ 6 _ (by simp [sl]; omega) k, sl, List.take_of_length_le (by simp; omega)]
    · rw [d_flat _ _ _ (m := 32) (by rw [l_eqt _ (by positivity)]; simp [l]) (by norm_num), q _ 1 _ rfl (by omega), q _ 5 _ (by simp [l]) (by omega), List.drop_eq_getElem_cons (by omega), List.drop_of_length_le (by omega)]
      simp [et, g, l]
  · exact d_eqt _ _ _ (by omega)
  · exact q _ 2 _ l.2.2.2 k
  · rw [d_R _ _ _ _ (by omega), d_mul, d_eqt _ _ _ (by omega), q _ 3 _ (by simp [sl]; omega) (by omega)]; rfl
theorem grp_sum {κ : Type} [DecidableEq κ] (ks : List κ) (nd : ks.Nodup) (n) (key : ℕ → κ) (h : ∀ i < n, key i ∈ ks) (a : ℕ → Q) (F : κ → Q) :
    (ks.map fun k => (∑ i ∈ range n, if key i = k then a i else 0) * F k).sum = ∑ i ∈ range n, a i * F (key i) := by
  rw [← List.sum_toFinset _ nd]; simp only [sum_mul]; rw [sum_comm]
  exact sum_congr rfl fun i m => by simp [h i (mem_range.mp m)]
theorem fm_sum {α} (d : α) (p : α → Prop) [DecidablePred p] (F : α → ℕ → Tm × Tm) (l : List α) : D (dot (l.zipIdx.filterMap fun x => if p x.1 then some (F x.1 x.2) else none)) =
    ∑ i ∈ range l.length, if p (l.getD i d) then D (F (l.getD i d) i).1 * D (F (l.getD i d) i).2 else 0 := by
  have := zi_sum d (fun x i => if p x then D (F x i).1 * D (F x i).2 else 0) l 0
  simp only [zero_add] at this
  rw [d_dot, d_0, add_zero, ← this]; generalize l.zipIdx = z
  induction z with
  | nil => rfl
  | cons x z ih => by_cases c : p x.1 <;> simp [c, ih]
theorem fac_prod (k : List (Option ℕ)) (Z : ℕ → Tm) (fm : LV) : ∀ o : List ℕ, ((o.filterMap fun i => if k.getD i none = none then some (Z i) else none).map D).prod *
    (((o.filterMap (k.getD · none)).map (g fm)).map D).prod = (o.map fun i => (k.getD i none).elim (D (Z i)) fun m => D (g fm m)).prod
  | [] => by simp
  | i :: o => by rw [List.map_cons, List.prod_cons, ← fac_prod k Z fm o, List.filterMap_cons, List.filterMap_cons]; cases k.getD i none <;> simp <;> ring
/-- the check of ACC, claims grouped by their factors; T t = the value of table t at the point -/
theorem d_gr (f : Fmt) (TB) (ks : List (List (Option ℕ))) (nd : ks.Nodup) (h : ∀ q ∈ f.clm, q.2 ∈ ks) (ne : ∀ k ∈ ks, [0, 2, 5, 1, 3, 4, 6, 7].filterMap (k.getD · none) ≠ [])
    {η fm : LV} {pt : List Q} (l : η.length = lg f.clm.length ∧ f.clm.length ≤ 2 ^ lg f.clm.length) (T : ℕ × List (Option ℕ) → ℕ → Tm) (hT : ∀ q ∈ f.clm, ∀ i, D (T q i) = mle pt (TB q.1))
    (Z : ℕ → Tm) (hZ : ∀ i < 8, D (Z (go i)) = eqT ((clms f TB).chunk pt i) 0) :
    ((ks.map fun k => (prod (dot (f.clm.zipIdx.filterMap fun x => if x.1.2 = k then some (g (eqt η f.clm.length) x.2, T x.1 x.2) else none))
      ([0, 2, 5, 1, 3, 4, 6, 7].filterMap fun i => if k.getD i none = none then some (Z i) else none),
      prod (g (([0, 2, 5, 1, 3, 4, 6, 7].filterMap (k.getD · none)).map (g fm)) 0) (([0, 2, 5, 1, 3, 4, 6, 7].filterMap (k.getD · none)).map (g fm)).tail)).map fun x => D x.1 * D x.2).sum =
    ∑ i ∈ range (2 ^ lg f.clm.length), eqT (η.map D) i * (mle pt ((clms f TB).Tb i) * ∏ j ∈ range 8, ((clms f TB).fa i j).elim (eqT ((clms f TB).chunk pt j) 0) fun m => D (g fm m)) := by
  have mem : ∀ i < f.clm.length, f.clm.getD i default ∈ f.clm := fun i k => by simp [k]
  rw [List.map_map, List.map_congr_left (g := fun k => (∑ i ∈ range f.clm.length, if (f.clm.getD i default).2 = k then et (η.map D) i * mle pt (TB (f.clm.getD i default).1) else 0) *
    ∏ j ∈ range 8, (k.getD (go j) none).elim (eqT ((clms f TB).chunk pt j) 0) fun m => D (g fm m)) fun k m => ?_, grp_sum ks nd _ _ fun i k => h _ (mem i k)]
  · refine Eq.trans ?_ (sum_et (η.map D) (by simp [l]) fun v c => v * (mle pt ((f.clm[c]?).elim 0 fun q => TB q.1) *
      ∏ j ∈ range 8, ((f.clm[c]?).bind fun q => if j < 8 then q.2.getD (go j) none else none).elim (eqT ((clms f TB).chunk pt j) 0) fun m => D (g fm m))).symm
    rw [← sum_subset (range_mono l.2) fun c _ m => by rw [List.getElem?_eq_none (not_lt.mp (mt mem_range.mpr m))]; simp [mle_eq, TowerProofs.ip]]
    exact sum_congr rfl fun c m => by simp only [List.getD_eq_getElem?_getD (l := f.clm), List.getElem?_eq_getElem (mem_range.mp m), Option.getD_some, Option.elim_some, Option.bind_some, mul_assoc]; rw [prod_congr rfl fun j k => by rw [← if_pos (mem_range.mp k) (t := List.getD _ (go j) none) (e := none)]]
  · have := fac_prod tv ρ k Z fm [0, 2, 5, 1, 3, 4, 6, 7]
    obtain ⟨y, t, e⟩ := List.exists_cons_of_ne_nil (ne k m)
    simp only [Function.comp, d_prod, fm_sum tv ρ default (fun q : ℕ × List (Option ℕ) => q.2 = k) fun q i => (g (eqt η f.clm.length) i, T q i), mul_assoc]
    refine congrArg₂ _ (sum_congr rfl fun i k => by rw [d_eqt _ _ _ (mem_range.mp k), hT _ (mem i (mem_range.mp k))]) (Eq.trans (by rw [e]; rfl) (this.trans ?_))
    rw [prod_congr rfl fun j k => by rw [← hZ j (mem_range.mp k)]]
    simp only [prod_range_succ, prod_range_zero, go, List.getD_cons_succ, List.getD_cons_zero, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]; ring
/-- views with coefficients in GF(2^32) give symbols in GF(2^32) -/
theorem apl_fix {m : ℕ → Q} (h : ∀ i, m i ^ 2 ^ 32 = m i) (x : Q) : Q.apl m x 128 ^ 2 ^ 32 = Q.apl m x 128 := by
  simp only [KL.apl_eq, fr_sum, mul_pow, h, (toK_bit _).pow]
end TowerProofs.ReferenceVerifier.WeightExact
