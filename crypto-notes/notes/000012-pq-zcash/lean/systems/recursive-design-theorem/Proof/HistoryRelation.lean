import Proof.InnerRelationWords
import Validator.HistoryProof
import LedgerRules.ChildInnerRows
/-! The history proof: rows and relation, degrees, lanes. -/
set_option linter.deprecated false
set_option maxRecDepth 20000
namespace ReadStatement.HistoryProof
open ReadStatement.InnerProofs LedgerRules.ChainCircuits LedgerRules.ChainCircuits.ChildWeights List
variable {pk : W4} {x : ℕ → U}
theorem T_d (i a) : Deg 1 fun v => T v i a := T_deg _ _ i a
theorem vals_eq (T) : vals T = wires (fun r x => (ByteBridge.ror x.toUInt32 (.ofNat r)).toUInt64) nodes (#[0] ++ (Array.range 352).map (half T · |>.toUInt64)) := by unfold vals wires; rfl
attribute [local irreducible] Deg T vals wires
theorem st_cg {L M : Tab} (e : L.T = M.T) : ∀ m, L.stSum m = M.stSum m
  | 0 => rfl
  | m + 1 => by rw [Tab.stSum, Tab.stSum, e, st_cg e m]
theorem holds_cg {n T X X' Kp} (e : ∀ i < 54, X i = X' i) (h : Tab.Holds ⟨n, T, X, pk, Kp⟩) : Tab.Holds ⟨n, T, X', pk, Kp⟩ := by
  have s : ∀ i t a q k, Tab.sum ⟨n, T, X', pk, Kp⟩ i (pl t a q k) = Tab.sum ⟨n, T, X, pk, Kp⟩ i (pl t a q k) := fun i _ _ _ _ => foldr_ext _ _ _ fun z m _ => by
    obtain ⟨y, u, rfl⟩ := mem_map.1 m
    have := (by decide +kernel : ∀ e ∈ terms, e.2.src = 3 → e.2.w < 54) y (mem_filter.1 u).1
    have : Tab.word ⟨n, T, X', pk, Kp⟩ i y.2.w y.2.src = Tab.word ⟨n, T, X, pk, Kp⟩ i y.2.w y.2.src := by
      generalize y.2.src = s at this; rcases s with _ | _ | _ | _ | _ | _ | _ <;> first | rfl | exact (e _ (this rfl)).symm
    simp only [Tab.term, this]
  have t : ∀ m ≤ 8, Tab.beW ⟨n, T, X, pk, Kp⟩ m = Tab.beW ⟨n, T, X', pk, Kp⟩ m := fun m => by
    induction m with | zero => exact fun _ => rfl | succ m i => intro u; rw [Tab.beW, Tab.beW, i (by omega), show Tab.be _ m = Tab.be ⟨n, T, X', pk, Kp⟩ m from congrArg (· == 1) (e _ (by omega))]
  exact ⟨fun i a l b q c k d => by have := h.1 i a l b q c k d; unfold Tab.Eqn at *; rwa [s, s, s], (st_cg (L := ⟨n, T, X', pk, Kp⟩) (M := ⟨n, T, X, pk, Kp⟩) rfl n).trans (h.2.trans (t 8 le_rfl)), h.3, h.4⟩
theorem gate (L : Tab) (i) {l q} (a : l < 16) (b : q < 8) (w) : msk (L.sum i (pl 0 l q 0)) &&& w = if L.sum i (pl 0 l q 0) = 1 then w else 0 := by
  have : ∀ s : List Pd, (∀ e ∈ s, e.vw = 1 ∧ e.co = 1) → ∃ b, L.sum i s = bU b := fun s => by
    induction s with | nil => exact fun _ => ⟨false, rfl⟩ | cons e s j => ?_
    intro h; obtain ⟨b, u⟩ := j fun e m => h e (.tail _ m); have := h e (.head _)
    exact ⟨_, (congrArg₂ (· ^^^ ·) (by rw [Tab.term, this.1, this.2, if_neg one_ne_zero]; exact km_1 _) u).trans (bU_xor ..)⟩
  obtain ⟨c, e⟩ := this (pl 0 l q 0) (forall_mem_map.2 fun e m => have := a_bits e (mem_filter.1 m).1 (by have := Nat.eq_of_beq_eq_true (mem_filter.1 m).2; omega); ⟨this.2.1, this.2.2.2⟩)
  rw [e]; cases c <;> simp [msk, bU]
theorem adds_iff {i} : (∀ e ∈ adds, add pk i e x = 0) ↔ Adds ((tab pk x).T i) := by
  unfold add; generalize (tab pk x).T i = T
  have b : ∀ j < 353, (#[0] ++ (Array.range 352).map (half T · |>.toUInt64)).getD j 0 = if j = 0 then 0 else (half T (j - 1)).toUInt64 := fun j h => by
    cases j; simp; simp [Array.getElem?_append_right, Nat.lt_of_succ_lt_succ h]
  obtain ⟨p, q, r⟩ := wires_sp (g := fun r x => (ByteBridge.ror x.toUInt32 (.ofNat r)).toUInt64) nodes (#[0] ++ (Array.range 352).map (half T · |>.toUInt64)) (by rw [show Array.size _ = 353 by simp]; decide +kernel)
  rw [show Array.size _ = 353 by simp, ← vals_eq] at p r; rw [← vals_eq] at q; generalize vals T = a at *
  have e : ∀ s p q : U, ((s ^^^ q) <<< 1 &&& (s ^^^ p) <<< 1 ^^^ (s ^^^ p ^^^ q ^^^ (s ^^^ p ^^^ q) <<< 1)).toUInt32.toUInt64 = 0 ↔ AddRow s.toUInt32 p.toUInt32 q.toUInt32 := fun s p q => by
    rw [show (0 : U) = (0 : UInt32).toUInt64 from rfl, UInt32.toUInt64_inj, UInt64.toUInt32_xor, UInt32.xor_eq_zero_iff]; simp [AddRow, UInt64.toUInt32_shiftLeft _ 1 (by decide)]
  simp only [e]
  refine ⟨fun h => ⟨fun j => (a.getD j 0).toUInt32, congrArg UInt64.toUInt32 ((p 0 (by omega)).trans (b 0 (by omega))), fun j l => (congrArg _ ((p _ (by omega)).trans (b _ (by omega)))).trans (by simp), fun e m => (congrArg _ (q e m)).trans (by simp), h⟩, fun ⟨v, v0, v1, v2, v3⟩ e m => ?_⟩
  have := r (v · |>.toUInt64) (fun j l => (b j l).trans (by cases j; rw [v0]; rfl; rw [v1 _ (by omega)]; rfl)) fun e m => by simp [v2 e m]
  have l := (by decide +kernel : ∀ e ∈ adds, e.1 < 353 + nodes.length ∧ e.2.1 < 353 + nodes.length ∧ e.2.2 < 353 + nodes.length) e m
  simp only [this _ l.1, this _ l.2.1, this _ l.2.2, UInt32.toUInt32_toUInt64]; exact v3 e m
theorem sum_kp (L : Tab) (k i l) : Tab.sum { L with Kp := k } i l = L.sum i l := rfl
attribute [local irreducible] pl Tab.sum Tab.out Tab.stSum Adds adds in
/-- with the lanes' outputs in place, the rows are the relation -/
theorem rows_iff : let Y : Tab := { tab pk x with Kp := QuadByteHash.p12 }; (∀ i < 2 ^ 14, ∀ l < 16, ∀ k < 4, x (3 * (4 * (16 * i + l) + k) + 2) = lim (Y.out i l) k) →
    ((∀ r ∈ rows pk, r x = 0) ↔ (∀ j < 8, Y.X (11 + 6 * j) ≤ 1) ∧ Y.Holds) := fun o => by
  have s : ∀ m, Tab.stSum (tab pk x) m = Tab.stSum { tab pk x with Kp := QuadByteHash.p12 } m := st_cg rfl
  have b : ∀ y : U, y >>> 1 = 0 ↔ y ≤ 1 := fun y => by simp [← UInt64.toNat_inj, UInt64.le_iff_toNat_le, Nat.shiftRight_eq_div_pow]
  have c : ∀ (y : U) w, y ≤ 1 → msk y &&& w = if y == 1 then w else 0 := fun y w h => by
    obtain rfl | rfl : y = 0 ∨ y = 1 := by simp only [← UInt64.toNat_inj, UInt64.le_iff_toNat_le, UInt64.reduceToNat] at *; omega
    all_goals simp [msk]
  have e : ∀ i < 2 ^ 14, ∀ p < 1024, eqn pk i p x = 0 ↔ Tab.Eqn { tab pk x with Kp := QuadByteHash.p12 } i (p / 64) (p / 8 % 8) (p % 8) (pl 0 (p / 64) (p / 8 % 8) 0) (pl 1 (p / 64) (p / 8 % 8) (p % 8)) (pl 2 (p / 64) (p / 8 % 8) (p % 8)) := fun i a p l => by
    rw [eqn, xor0, gate _ _ (by omega) (by omega), Tab.Eqn, sum_kp (tab pk x) QuadByteHash.p12, sum_kp (tab pk x) QuadByteHash.p12, sum_kp (tab pk x) QuadByteHash.p12, show ite (_ ∧ _) _ _ = if p / 8 % 8 ≤ 4 then lim (Tab.out { tab pk x with Kp := QuadByteHash.p12 } i (p / 64)) (p % 8) else 0 from ?_]
    by_cases k : p % 8 < 4; simp only [k, and_true, o i a _ (show p / 64 < 16 by omega) _ k]
    obtain ⟨k, u⟩ := Nat.exists_eq_add_of_le' (not_lt.1 k); simp [u, lim]
  simp only [rows, cons_append, forall_mem_cons, forall_mem_append, forall_mem_map, forall_mem_flatMap, mem_range, xor0, s, b, adds_iff, bor, ← carry]
  rw [and_left_comm]; refine and_congr_right fun h => ?_
  rw [show foldr _ _ (range 8) = Tab.beW { tab pk x with Kp := QuadByteHash.p12 } 8 by
    rw [foldr_ext _ (fun j s => (if (tab pk x).X (11 + 6 * j) == 1 then eb j else 0) ^^^ s) _ fun j m _ => by rw [c _ _ (h j (mem_range.1 m))]]; simp only [Tab.beW, Tab.be, range_succ, range_zero, foldr_append, foldr]; ac_rfl]
  refine ⟨fun ⟨u, v⟩ => ⟨fun i a l p q r k t => ?_, u, fun i a => (v i a).1.2, fun i a l p q r => ?_⟩, fun H => ⟨H.2, fun i a => ⟨⟨fun p l => (e i a p l).2 (H.1 i a _ (by omega) _ (by omega) _ (by omega)), H.3 i a⟩, fun p l => by simpa only [Bor] using H.4 i a (p / 4) (by omega) (p % 4) (by omega)⟩⟩⟩
  · have := (e i a (64 * l + 8 * q + k) (by omega)).1 ((v i a).1.1 _ (by omega)); rw [show (64 * l + 8 * q + k) / 64 = l by omega, show (64 * l + 8 * q + k) / 8 % 8 = q by omega, show (64 * l + 8 * q + k) % 8 = k by omega] at this; exact this
  · have := (v i a).2 (4 * l + q) (by omega); rw [show (4 * l + q) / 4 = l by omega, show (4 * l + q) % 4 = q by omega] at this; exact this
theorem tT (i a) : Deg 1 fun x => (tab pk x).T i a := (T_d i a).re (3 * · + 1)
theorem rows_low : ∀ r ∈ rows pk, Deg 2 r := by
  have m : ReadStatement.Lin msk := lin_bit 0 _
  have w : ∀ i a s, Deg 1 fun x => (tab pk x).word i a s := fun i a s => by
    rcases s with _ | _ | _ | _ | _ | _ | _; exacts [tT .., .ite (i + 1 < 2 ^ 14) (tT ..) (.const _), .const 0, .proj _, .const 1, .const (lim pk a), .const 0]
  have s : ∀ i l, Deg 1 fun x => (tab pk x).sum i l := fun i l => .foldr fun e _ => (Deg.ite _ ((w ..).map (lin_and _)) ((w ..).map (lin_bit _ 1))).map (km_lin _)
  have t : ∀ n, Deg 1 fun x => (tab pk x).stSum n := fun n => by induction n with | zero => exact .const 0 | succ n i => exact (tT ..).xor i
  have v : ∀ i j, Deg 1 fun x => (vals ((tab pk x).T i)).getD j 0 := fun i => by
   simp only [vals_eq]; exact wires_deg nodes 353 _
    (fun e m => lin_ror ((by decide +kernel : ∀ e ∈ nodes, 0 < e.2.2.2 ∧ e.2.2.2 < 32) e m)) (by simp) fun j => by
      cases j; exact .cg (fun _ => by simp) (.const 0)
      simp only [Array.getD_eq_getD_getElem?, Array.getElem?_append_right (xs := #[(0 : U)]) (Nat.le_add_left 1 _), Array.getElem?_map, Array.getElem?_range, apply_ite (Option.map _), apply_ite (fun o : Option U => o.getD 0), half, apply_ite UInt32.toUInt64, Option.map_some, Option.getD_some]
      exact .ite _ (.ite _ ((tT ..).map lin_32) (((tT ..).map (lin_shr _)).map lin_32)) (.const _)
  simp only [rows, cons_append, forall_mem_cons, forall_mem_append, forall_mem_map, forall_mem_flatMap]
  refine ⟨((t (2 ^ 14)).xor (.foldr fun j _ => ((Deg.proj _).map m).map (lin_and _))).succ, fun j _ => ((Deg.proj _).map (lin_shr _)).succ, fun i _ => ⟨⟨fun p _ => (((s ..).map m).and ((s ..).xor (.ite _ (.proj _) (.const _)))).xor (s ..).succ, fun e _ => ?_⟩, fun p _ => ?_⟩⟩
  · have u := ((v i e.1).xor (v i e.2.1)).xor (v i e.2.2)
    exact (((((v ..).xor (v ..)).map (lin_shl _)).and (((v ..).xor (v ..)).map (lin_shl _))).xor (u.xor (u.map (lin_shl _))).succ).map lin_32
  · have u := ((tT (pk := pk) i (408 + 4 * (p / 4) + p % 4)).map (lin_shl 1)).xor ((Deg.ite (p % 4 = 0) (.const 0) (tT (pk := pk) i (407 + 4 * (p / 4) + p % 4))).map (lin_shr 63))
    exact (((tT ..).xor u).and ((tT ..).xor u)).xor ((tT ..).xor (tT ..)).succ
theorem lanes_low : ∀ g ∈ lanes pk, ∀ j, Deg 1 (g j) := have t := T_d
  forall_mem_append.2 ⟨forall_mem_map.2 fun p _ j => by cases inSrc (p % 16) j; exacts [.const 0, t ..],
    forall_mem_map.2 fun _ _ _ => .ite _ (.ite _ (.const _) (.ite _ (.const _) (((t ..).map (lin_and _)).xor (.const _)))) (.ite _ (.ite _ (.const _) (t ..)) (t ..))⟩
theorem lens : (lanes pk).length ≤ 2 ^ 20 ∧ (rows pk).length ≤ 2 ^ 36 := ⟨by simp [lanes], by
  have : adds.length ≤ 999 := by decide +kernel
  simp only [rows, length_cons, length_append, length_map, length_range, length_flatMap, map_const', sum_replicate, smul_eq_mul]; generalize adds.length = n at *; omega⟩
variable (pk) in
def ins (v : List U) : List (List U) := (lanes pk).map fun g => .ofFn (g · (v.getD · 0))
theorem sat_iff (k : KecEq) (y v : List U) : (∀ r ∈ rows pk, r (asg y v (ins pk v)) = 0) ↔ (∀ j < 8, y.getD (54 + 6 * j) 0 ≤ 1) ∧ Tab.Holds ⟨2 ^ 14, T (v.getD · 0), fun j => y.getD (43 + j) 0, pk, QuadByteHash.p12⟩ := by
  have := rows_iff (pk := pk) (x := asg y v (ins pk v)); simp only [tab, asg0, ← Nat.add_assoc] at this
  refine this fun i a l b j c => (asg2 y v c _ _ _ (by rw [ins, getElem?_map, lanes, getElem?_append_left (by simp; omega), getElem?_map, getElem?_range (by omega)]; rfl)).trans ?_
  rw [Tab.out]; dsimp only; rw [← k _ (by simp), show (16 * i + l) / 16 = i by omega, show (16 * i + l) % 16 = l by omega, ofFn_eq_map, ← map_coe_finRange_eq_range, map_map]
  erw [map_congr_left (g := fun j : Fin 21 => (inSrc l j).elim 0 (T (v.getD · 0) i)) (f := _ ∘ _) fun j _ => by dsimp only [Function.comp]; cases inSrc l j <;> rfl]; interval_cases j <;> rfl
attribute [local irreducible] posC in
/-- the calls that the ledger lists for a row are among its last 16 lanes -/
theorem ex_mem (Y : Tab) (n q i) : ∀ c ∈ rowCQuad (opsQuadK n q pk QuadByteHash.p12) 13 (Y.row i), ∃ l < 16, lanesQuad pk c.1 c.2 = (range 21).map (ex pk (Y.T i) l) := by
  have el : Y.e i ≤ 13 := (exit_ok _ 13 0).1
  have ww : ∀ l k, l < 15 → k < 4 → (Y.row i).w (LedgerRules.ChainCircuits.val (opsQuadK n q pk QuadByteHash.p12)) (4*l+(k+1)) = ChildWeights.w4 (Y.T i) (16 * Y.src i l + 4*k) := fun l k h u =>
    (getD_range _ _ (by omega)).trans (by rw [if_neg (by omega), if_neg (by omega), show (4*l+(k+1)-1)/4 = l by omega, show (4*l+(k+1)-1)%4 = k by omega])
  have p : ∀ y : U, posC (y &&& 0xffffff) (y >>> 24 &&& 0xffffff) (y >>> 48 &&& 0xff) = y &&& 0xffffffffffffff ^^^ 0xac00000000000000 := fun y => by
    have e : ∀ {g}, ChildWeights.Lin g → (∀ i < 64, g (eb i &&& 0xffffffffffffff) = g (eb i)) → g 0xac00000000000000 = 0 → g (y &&& 0xffffffffffffff ^^^ 0xac00000000000000) = g y := fun l a b => by
      rw [l, b, UInt64.xor_zero]; exact ChildWeights.ext (l.comp (ChildWeights.and_lin _)) l a y
    rw [← pos_eq (y := _ ^^^ _) ((lin_and _ _ _).trans (by beta_reduce; rw [UInt64.and_assoc]; exact congrArg (· ^^^ _) UInt64.and_zero))]
    exact (congr (congr (congrArg _ (e (ChildWeights.and_lin _) (by decide +kernel) rfl)) (e ((ChildWeights.and_lin _).comp (shr_lin _)) (by decide +kernel) rfl)) (e ((ChildWeights.and_lin _).comp (shr_lin _)) (by decide +kernel) rfl)).symm
  simp only [rowCQuad, forall_mem_cons, forall_mem_map, mem_range, Row.q]
  refine ⟨⟨15, by omega, ?_⟩, fun l a => ⟨Y.src i l, by unfold Tab.src; split <;> omega, ?_⟩⟩ <;> rw [ww _ 0 (by omega) (by omega), ww _ 1 (by omega) (by omega), ww _ 2 (by omega) (by omega), ww _ 3 (by omega) (by omega)]
  · rw [show Y.src i _ = 14 from if_neg (by omega)]; unfold ex; rw [← p, show (Y.row i).w _ 0 = ChildWeights.w4 (Y.T i) 256 from getD_range _ _ (by omega), linkC]; erw [LedgerRules.ChainCircuits.pk_eq n q]; rfl
  · have : Y.src i l < 15 ∧ (Y.src i l = 0 ↔ l = 0) := by unfold Tab.src; split <;> omega
    unfold ex; simp only [this, if_true, Nat.min_eq_left (Nat.le_of_lt_succ this.1)]; cases l <;> rfl
theorem ex_ins (v : List U) {i l} (a : i < 2 ^ 14) (b : l < 16) : (range 21).map (ex pk (T (v.getD · 0) i) l) ∈ ins pk v := mem_map.2 ⟨_, mem_append_right _ (mem_map_of_mem (mem_range.2 (show 16 * i + l < _ by omega))), by
  rw [show (16 * i + l) / 16 = i by omega, show (16 * i + l) % 16 = l by omega, ofFn_eq_map, ← map_coe_finRange_eq_range, map_map]; rfl⟩
end ReadStatement.HistoryProof
