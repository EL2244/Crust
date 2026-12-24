import TowerZeroKnowledge.MaskedFormatInstances
/-! For the small program of MaskedInstance, an honest table that holds true calls of the cipher on a nonzero input, for a statement that the table 0 does not meet. -/
set_option maxRecDepth 100000
namespace TowerProofs.ReferenceVerifier.MaskedInstance
open SlotProgramsModel IndexMaps Rows Finset
open SlotProgramsModel.Rgs (dK0)
/-- The gate tables of a call read its first 128 wires only. -/
theorem gT_cut {M} [Add M] [Zero M] [Mul M] {w w' : ℕ → Pl M} (e : ∀ x < 128, w x = w' x) (c d l) : gT w c d l = gT w' c d l := by
  have b : ∀ h < 14, b0 w h = b0 w' h := fun h m => by
    funext k q; have := k.2; unfold b0; split_ifs <;> rw [e _ (by first | omega | (unfold xl; split <;> omega))]
  have lay : ∀ l cc cd (u u' : ℕ → Pl M), (∀ g < 112, u g = u' g) → gA w l cc cd u = gA w' l cc cd u' ∧ gB w l cc cd u = gB w' l cc cd u' ∧ gC w l cc cd u = gC w' l cc cd u' := fun l cc cd u u' eu => by
    have i : Rows.io l ≤ 42 := by unfold Rows.io; split_ifs <;> omega
    have m : ∀ a y, y < 2 → msg w l a y = msg w' l a y := fun a y hy => funext fun _ => funext fun c => by
      have : mi a c y < 16 := sched_lt _ _ (by omega)
      rw [msg, msg, e _ (by omega)]
    have hh : ∀ a < 14, ∀ s x y, Rows.half a s (fun j => u (8 * a + j)) x y = Rows.half a s (fun j => u' (8 * a + j)) x y := fun a la s x y => by
      have v := fun j (lj : j < 7) => eu (8 * a + j) (by omega)
      simp only [Rows.half, v 0 (by omega), v 1 (by omega), v 2 (by omega), v 3 (by omega), v 4 (by omega), v 5 (by omega), v 6 (by omega)]
    have s : ∀ a ≤ 14, st w l cc cd u a = st w' l cc cd u' a := fun a la => by
      induction a with
      | zero => rw [st, st, e _ (by omega), e (Rows.io l + 1) (by omega)]
      | succ a ih => rw [st, st, ih (by omega), hh a (by omega), m _ 0 (by omega), m _ 1 (by omega)]
    have f : ∀ a < 14, Rows.hf w l cc cd u a = Rows.hf w' l cc cd u' a := fun a la => by rw [Rows.hf, Rows.hf, s a (by omega), hh a la, m _ 0 (by omega), m _ 1 (by omega)]
    refine ⟨?_, ?_, ?_⟩ <;> funext g k q <;> simp only [gA, gB, gC] <;> split_ifs <;>
      first | with_reducible rfl | rw [f _ (by omega), eu g (by omega)] | rw [eu g (by omega), e (xl _) (by unfold xl; split <;> omega)] | rw [eu g (by omega)] | rw [f _ (by omega), b _ (by omega)] | rw [f _ (by omega)] | rw [s 14 le_rfl, e _ (by omega)]
  induction l with
  | zero =>
    have := lay 0 (c 0) (d 0) (wire0 w) (wire0 w') fun g lg => by
      unfold wire0; split; exacts [b _ (by omega), by rw [e _ (by unfold xl; split <;> omega)]]
    simp only [gT, this]
  | succ l ih => have := lay (l + 1) (c (l + 1)) (d (l + 1)) _ _ fun g _ => congrFun ih g; simp only [gT, this]
/-- The converse of n4_join. -/
theorem n4_of {ne pl ct nJ} {W : T2 Q} (hW : ∀ J u, Bit (W J u)) (h : ∀ i < 4, ∀ d < 128, ∀ e, ∀ p < 2, NPlaneb (calB nJ W (pl i d e) p) (ct d e p)) : (n4 ne pl ct).Rows nJ W 3 := by
  have x : ∀ x < 2 ^ 13, ∃ g < 128, ∃ p < 2, ∃ k c, x = brev 7 g + 128 * brev 6 (zi p k c) := fun x l => by
    have := brev_lt 6 (x / 128)
    refine ⟨brev 7 (x % 128), brev_lt .., brev 6 (x / 128) / 32, by omega, .ofNat 8 (brev 6 (x / 128) / 4), .ofNat 4 (brev 6 (x / 128)), ?_⟩
    rw [show zi _ _ _ = brev 6 (x / 128) by simp only [zi, Fin.val_ofNat]; omega, brev_brev (by omega), brev_brev (by omega)]; omega
  refine ⟨?_, ?_⟩
  · rintro ⟨i, li, d, ld, e, -, y, ly, n⟩; obtain ⟨g, lg, p, lp, k, c, rfl⟩ := x y ly
    rw [n4_low hW i d e lp 3 (by omega) g lg] at n; exact n ((congrArg toK ((h i li d ld e p lp).1 g lg k c)).trans rfl)
  · rintro (_ | l) hl ⟨i, li, d, ld, e, -, y, ly, n⟩; · simp [Sys.outs, Sys.low] at n
    obtain ⟨g, lg, p, lp, k, c, rfl⟩ := x y ly; have a := brev_lt 7 g
    unfold Sys.outs at n; split at n; swap; exact n rfl
    rename_i o; simp only [n4, show (brev 7 g + 128 * brev 6 (zi p k c)) % 128 = brev 7 g by omega, brev_brev (show g < 2 ^ 7 by omega), decide_eq_true_eq] at o
    obtain ⟨j, rfl⟩ : ∃ j, g = 112 + j := ⟨g - 112, by omega⟩
    rw [n4_low hW i d e lp l (by omega) _ lg] at n; exact n ((congrArg toK ((h i li d ld e p lp).2 l (by omega) j (by omega) k c)).trans rfl)
theorem pack_fix (b : ℕ → Bool) : (∑ c ∈ range 32, tfQ c * toK (b c)) ^ 2 ^ 32 = ∑ c ∈ range 32, tfQ c * toK (b c) := by
  rw [sum_pow_char_pow]; exact sum_congr rfl fun c _ => by rw [mul_pow, tfQ_fix, (toK_bit _).pow]
theorem cd_pack (b : ℕ → Bool) {c} (l : c < 32) : Coin.cdQ (∑ c ∈ range 32, tfQ c * toK (b c)) c = toK (b c) := by_contra fun n => by
  have a := Coin.cdQ_ok.2 _ (pack_fix b); generalize hx : ∑ c ∈ range 32, tfQ c * toK (b c) = x at a n
  obtain ⟨j, -, e⟩ := moore tfQ_indep (e := fun c => Coin.cdQ x c + toK (b c)) ⟨c, l, mt CharTwo.add_eq_zero.1 n⟩
  simp only [add_pow_char_pow, (Coin.cdQ_ok.1 _ _).pow, (toK_bit _).pow, mul_add, sum_add_distrib, ← a, hx] at e; exact e (CharTwo.add_self_eq_zero x)
/-- the place in its block of bit c of symbol g -/
def pos (g c : ℕ) : ℕ := brev 11 (brev 3 (g / 8) + 8 * brev 2 (c / 8) + 32 * brev 3 (g % 8) + 256 * brev 3 (c % 8))
theorem pos_eq : ∀ v < 2048, pos (ug (brev 11 v)) (uc (brev 11 v)) = v ∧ ug (brev 11 v) < 64 ∧ uc (brev 11 v) < 32 := by decide +kernel
variable (w : ℕ → Pl Bool)
/-- the table in which every call has the wires w, and every other word is 0 -/
noncomputable def tbl (i : ℕ) : Q := ∑ c ∈ range 32, tfQ c * toK (let v := pos (i % 64) c; (2048 ≤ i / 64 ∧ i / 64 < 4096) && w ((i / 64 - 2048) / 512 * 32 + v / 64) (.ofNat 8 (v / 4)) (.ofNat 4 v))
noncomputable def bitsOf : T2 Q := shW 18 fun J u => Coin.cdQ (tbl w (ug u + 64 * J)) (uc u)
def cut (x : ℕ) : Pl Bool := fun k c => x < 128 && w x k c
theorem bits_bit (J u) : Bit (bitsOf w J u) := by unfold bitsOf shW; exact rd_bit (fun _ _ => Coin.cdQ_ok.1 _ _) _ _
theorem rd_bits (J) {v} (l : v < 2048) : TowerProofs.rd 18 (bitsOf w) (some J) (brev 11 v) = toK (J < 2048 && w (J / 512 * 32 + v / 64) (.ofNat 8 (v / 4)) (.ofNat 4 v)) := by
  obtain ⟨a, b, c⟩ := pos_eq v l
  simp only [TowerProofs.rd, bitsOf, shW, tbl, cd_pack _ c, show ∀ J, (ug (brev 11 v) + 64 * J) % 64 = ug (brev 11 v) by omega, show ∀ J, (ug (brev 11 v) + 64 * J) / 64 = J by omega, a, Nat.add_sub_cancel]
  by_cases j : J < 2048
  · rw [if_pos (by omega), if_pos (by omega), decide_eq_true j, decide_eq_true (by omega)]
  · rw [decide_eq_false j, decide_eq_false (by omega)]; simp [toK]
theorem cal_eq {a p} (l : a < 512) (m : p < 2) : calB 18 (bitsOf w) (fun s => some (blk 0 a 0 s)) p = cut w := by
  funext x k c; obtain ⟨-, e1, e2, e3⟩ := zi_eq m k c (x % 32); rw [mul_comm] at e1 e2
  by_cases y : x < 128; swap; · simp [calB, cut, y]
  simp only [calB, cut]; rw [rd_bits w _ (by omega), e1, e2, decide_eq_true (show blk _ _ _ _ < _ by unfold blk; omega), show blk 0 a 0 (x / 32) / 512 * 32 + (x % 32 * 64 + zi p k c) / 64 = x by unfold blk; omega]
  cases w x k c <;> simp [toK]
theorem sys_rows (h : NPlaneb w ⟨0, 0, 0, 0⟩) : ((kl fmt).sys prog).Rows 18 (bitsOf w) 3 := by
  have t : ∀ n, prog.ct.getD n ⟨0, 0, 0, 0⟩ = ⟨0, 0, 0, 0⟩ := fun n => by cases n <;> simp [prog]
  have z : ((kl fmt).sys prog).Rows 18 0 3 := by
    have y : ∀ l, ((kl fmt).sys prog).low 18 0 l = 0 := low_zero
    exact ⟨by simp [y, Sys.Nz], fun l _ => by simp [y, Sys.Nz, Sys.outs]⟩
  refine n4_of (bits_bit w) fun i li d ld e p lp => ?_
  rw [t]; by_cases a : eN (kl fmt).ne e / 2 ^ (kl fmt).g < (kl fmt).C
  · have a0 : eN (kl fmt).ne e = 0 := by change _ / 1 < 1 at a; omega
    simp only [if_pos a]; simp only [a0, Nat.zero_div, Nat.zero_mod, mul_zero, zero_add]
    rw [show (kl fmt).g = 0 from rfl, cal_eq w (by omega) lp]
    unfold NPlaneb NPlane at h ⊢; rwa [show @gT _ addB zeroB (cut w) mulB _ _ = @gT _ addB zeroB w mulB _ _ from funext (@gT_cut _ addB zeroB mulB _ _ (fun x l => by funext k c; simp [cut, l]) _ _)]
  · have := n4_join (fun _ _ => .inl rfl) z (i := 0) (d := 0) (e := 0) (p := 0) (by omega) (by omega) (by positivity) (by omega)
    have r : ∀ o u, TowerProofs.rd 18 (0 : T2 Q) o u = 0 := fun o u => by cases o <;> simp [TowerProofs.rd]
    have c : ∀ (W : T2 Q) pl p, (∀ o u, TowerProofs.rd 18 W (pl o) u = 0) → calB 18 W pl p = fun _ _ _ => false := fun W pl p h => by funext x k c; simp [calB, h]
    rw [t] at this; simp only [if_neg a]; rw [c _ _ _ fun _ _ => rfl]; exact c 0 _ _ (fun _ => r _) ▸ this
theorem val_at (pub k) {p} (l : p < 2 ^ 12) : ((kl fmt).slot prog).val (((kl fmt).slot prog).env ((kl fmt).x pub) 18 (bitsOf w) 0) k (brev 12 p) =
    let i := (KL.sel prog k).getD p 0; if 0 < i ∧ i < 312 then wd ((kl fmt).cl (bitsOf w) 0) (pub 0) ((term i).headD 0).1 else 0 :=
  (KL.val_eq pub (good 0).1.ok.2.1 (bits_bit w) (al := 0) (by decide) k l).trans (tsum_form ..)
theorem pad_zero (pub) {j} (l : j < 512) : wd ((kl fmt).cl (bitsOf w) 0) pub (word j) = 0 := by
  have h : ((kl fmt).cl (bitsOf w) 0).hnt (word j) = fun _ => false := by
    funext z; refine decide_eq_false ?_
    simp only [KL.place, show word j / 4096 / 512 = 1 by unfold word; omega, unit]
    rw [if_neg (by show ¬ _ < 2 * 1; omega)]; split
    · refine fun e => zero_ne_one (((rd_bits w _ (Nat.mod_lt _ (by omega))).trans ?_).symm.trans e)
      rw [decide_eq_false (by show ¬ blk 0 _ 0 (4 * 1 + _) < 2048; unfold blk; omega)]; rfl
    · exact zero_ne_one
  refine (if_neg (by unfold word; omega)).trans ((if_pos (by unfold word; omega)).trans ?_)
  rw [h]; decide +kernel
theorem pub_eq (a b : Q) : WeightExact.pubV fmt (words dK0 fmt (fl [a, b])) 0 1 = a ∧ WeightExact.pubV fmt (words dK0 fmt (fl [a, b])) 0 2 = b := by
  have : dK0 (fl [a, b]) = ([a, b].getD · 0) := by have := toQ_fl [a, b] []; rw [List.append_nil] at this; funext i; simp only [dK0, this]; simp [toQ]
  rw [words, this]; exact ⟨rfl, rfl⟩
theorem val_pub (pb) : ((kl fmt).slot prog).val (((kl fmt).slot prog).env ((kl fmt).x pb) 18 (bitsOf w) 0) 2 (brev 12 0) = pb 0 1 := (val_at w pb 2 (by omega)).trans rfl
theorem val_x (pb) {s} (l : s < 7) : ((kl fmt).slot prog).val (((kl fmt).slot prog).env ((kl fmt).x pb) 18 (bitsOf w) 0) 3 (brev 12 s) =
    if s = 6 then pb 0 2 else wd ((kl fmt).cl (bitsOf w) 0) 0 (20 + s) := by
  refine (val_at w pb 3 (by omega)).trans ?_
  rw [show (KL.sel prog 3).getD s 0 = xslot s from (get_map ..).trans (if_pos (by omega))]
  generalize (kl fmt).cl (bitsOf w) 0 = C; interval_cases s <;> rfl
theorem holds (TB) {d d' : ℕ → Q} (h : ∀ s < 6, d (brev 12 s) = d' (brev 12 s)) : let A := WeightExact.clms fmt TB
    d (brev 12 6) = TowerProofs.ip (A.off 8) (A.Tb 0) (A.tens (A.vec 12 d' 0) 8) → A.Holds 12 d := fun e c (m : c < 1) => by
  obtain rfl : c = 0 := by omega
  have : (WeightExact.clms fmt TB).vec 12 d 0 = (WeightExact.clms fmt TB).vec 12 d' 0 := by
    funext i t; unfold Clms.vec; cases (WeightExact.clms fmt TB).fa 0 i; rfl
    rename_i m; show rd1 12 _ (if _ then some (brev 12 _) else _) = rd1 12 _ (if _ then some (brev 12 _) else _)
    split; swap; rfl
    rename_i o; have : (fmt.fac.getD m 0).2.1 ≤ 4 ∧ 2 ^ lg (fmt.fac.getD m 0).2.2 ≤ 2 := by
      rcases m with _ | _ | _ | m; iterate 3 decide
      show (0 : ℕ) ≤ 4 ∧ 2 ^ lg 0 ≤ 2; decide
    exact (if_pos (brev_lt ..)).trans ((h _ (by omega)).trans (if_pos (brev_lt ..)).symm)
  rw [this]; exact (show rd1 12 d (some (brev 12 6)) = d (brev 12 6) by simp only [rd1, TowerProofs.rd, brev_lt, if_true]).trans e
theorem first (pb) : wd ((kl fmt).cl (bitsOf w) 0) pb 0 = SlotProgramsModel.q2 (Rows.word w 0) (Rows.word w 1) := by
  have c : ((kl fmt).cl (bitsOf w) 0).cal 0 = cut w := by
    rw [← cal_eq w (a := 0) (p := 0) (by omega) (by omega)]; show calB 18 (bitsOf w) (fun s => some (blk 0 0 0 (0 + s))) 0 = _; simp only [zero_add]
  have k : ∀ j < 2, Rows.word (cut w) j = Rows.word w j := fun j l => congrArg (mk 64) (funext fun i => by
    have : Rows.io (i % 4) ≤ 42 := by unfold Rows.io; split_ifs <;> omega
    simp only [wbit, cut]; rw [decide_eq_true (by omega), Bool.true_and])
  show SlotProgramsModel.q2 (Rows.word (((kl fmt).cl (bitsOf w) 0).cal 0) 0) (Rows.word (((kl fmt).cl (bitsOf w) 0).cal 0) 1) = _
  rw [c, k 0 (by omega), k 1 (by omega)]
/-- Slot 0 holds the square of the first word plus public word 1; the other slots hold 0. -/
theorem term_eq (pb) {s} (m : s < 2 ^ 12) : let V := ((kl fmt).slot prog).val (((kl fmt).slot prog).env ((kl fmt).x pb) 18 (bitsOf w) 0); let u := SlotProgramsModel.q2 (Rows.word w 0) (Rows.word w 1)
    V 0 s * V 1 s + V 2 s = if s = 0 then u * u + pb 0 1 else 0 := by
  intro V u
  obtain ⟨p, lp, rfl⟩ : ∃ p < 2 ^ 12, s = brev 12 p := ⟨brev 12 s, brev_lt .., (brev_brev m).symm⟩
  have z : ∀ k, (KL.sel prog k).getD p 0 = 0 ∨ 10 ≤ (KL.sel prog k).getD p 0 → V k (brev 12 p) = 0 := fun k o => by
    refine (val_at w _ k lp).trans ?_; generalize (KL.sel prog k).getD p 0 = i at o
    refine ite_eq_right_iff.2 fun l => ?_
    rw [term, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]; exact pad_zero w _ (by omega)
  obtain rfl | n := p.eq_zero_or_pos
  · rw [show V 0 _ = u from (val_at w _ 0 lp).trans (first w (pb 0)), show V 1 _ = u from (val_at w _ 1 lp).trans (first w (pb 0)), show V 2 _ = _ from val_pub w pb, if_pos (KL.brev_zero 12)]
  · have t : ∀ p < 4096, 0 < p → ∀ k ∈ [0, 2], (KL.sel prog k).getD p 0 = 0 ∨ 10 ≤ (KL.sel prog k).getD p 0 := by decide +kernel
    rw [z 0 (t p lp n _ (by simp)), z 2 (t p lp n _ (by simp)), zero_mul, add_zero, if_neg fun e => by have := brev_brev lp; rw [e, KL.brev_zero] at this; omega]
theorem zero_row {pb} (h : pb 0 1 = 1) : ((kl fmt).slot prog).err (((kl fmt).slot prog).val (((kl fmt).slot prog).env ((kl fmt).x pb) 18 (bitsOf fun _ _ _ => false) 0)) 0 ≠ 0 := fun r => by
  have u : ((kl fmt).slot prog).us 0 = true := by decide +kernel
  rw [Slot.err, sum_eq_single 0 ?_ (fun n => (n (mem_range.2 (Nat.two_pow_pos _))).elim), if_pos ⟨u, rfl⟩, term_eq _ pb (by omega), if_pos rfl, h] at r
  swap; · exact fun s m n => ite_eq_right_iff.2 fun _ => (term_eq _ pb (mem_range.1 m)).trans (if_neg n)
  exact absurd r (by decide +kernel)
/-- For any tables, there is a statement with an honest table in which the first word of call 0 is 1, and for which the table 0 is not honest.
The padded tables that hides compares exist for it. -/
theorem honest_call (TB ky) : let Z := mkV (coin0 1024) fmt prog TB pads
    let N := (coin0 1024).core fmt.X dK0 (shY ((kl fmt).sys prog)) (fmt.LN + 10) (lvM (coin0 1024) (unK dK0 ky) fmt q0 lvlP[12]) ([] : List (LvX Q _ (List TowerField.K)))
    let pub := fun x => WeightExact.pubV fmt (words dK0 fmt x); let Hon := Z.g.Hon N (fun x => (kl fmt).x (pub x)) Z.Rel (Z.Y N)
    ∃ x g, Hon x g ∧ ¬ Hon x 0 ∧ wd ((kl fmt).cl (shW N.nJ (N.bits g)) 0) (pub x 0) 0 = 1 ∧
      ∃ W, Z.g.Bd N (fun x => (kl fmt).x (pub x)) Z.Rel (Z.Y N) x (fix Q 32) (brev fmt.sp 7) W := by
  intro Z N pub Hon
  obtain ⟨w, a, b⟩ := GateComplete.n4_full (fun j => if j = 0 then 1 else 0) ⟨0, 0, 0, 0⟩
  let V := fun w pb => ((kl fmt).slot prog).val (((kl fmt).slot prog).env ((kl fmt).x pb) 18 (bitsOf w) 0)
  let A := WeightExact.clms fmt TB
  let x := fl [1, TowerProofs.ip (A.off 8) (A.Tb 0) (A.tens (A.vec 12 (V w 0 3) 0) 8)]
  have p1 : pub x 0 1 = 1 := (pub_eq ..).1
  have u0 : SlotProgramsModel.q2 (Rows.word w 0) (Rows.word w 1) = 1 := by rw [b 0 (by omega), b 1 (by omega)]; decide +kernel
  have v : ∀ w, (shS ((kl fmt).slot prog)).val ((shS ((kl fmt).slot prog)).env ((kl fmt).x (pub x)) N.nJ (N.bits (tbl w)) 0) = V w (pub x) := fun w => val_sh ..
  have H : Hon x (tbl w) := by
    refine honM dK0 _ (good TB).1 _ x (tbl w) (fun _ => pack_fix _) ?_
    change N.Y.Rows N.nJ (N.bits (tbl w)) 3 ∧ (shS _).Rows _ N.nJ (N.bits (tbl w)) ∧ ∀ j < 1, Clms.Holds _ _ ((shS _).val ((shS _).env _ N.nJ (N.bits (tbl w)) j) 3)
    have y : ∀ l, N.Y.low N.nJ (N.bits (tbl w)) l = ((kl fmt).sys prog).low 18 (bitsOf w) l := fun l => low_sh ..
    refine ⟨⟨y _ ▸ (sys_rows w a).1, fun l m => y _ ▸ (sys_rows w a).2 l m⟩, fun j (l : j < 1) q _ => ?_, fun j l => ?_⟩ <;> obtain rfl : j = 0 := by omega
    · rw [v]; refine sum_eq_zero fun s m => ite_eq_right_iff.2 fun _ => (term_eq w _ (mem_range.1 m)).trans ?_
      rw [u0, p1, one_mul, CharTwo.add_self_eq_zero, ite_self]
    · rw [v]; exact holds TB (d' := V w 0 3) (fun s l => (val_x w _ (by omega)).trans ((if_neg (by omega)).trans ((val_x w _ (by omega)).trans (if_neg (by omega))).symm)) ((val_x w _ (by omega)).trans ((if_pos rfl).trans (pub_eq ..).2))
  have k : ∀ i, 128 * lvlP[12].k ≤ i → tbl w i = 0 := fun i l => sum_eq_zero fun c _ => by
    have : 2048 ≤ lvlP[12].k := by decide
    dsimp only; rw [decide_eq_false (by omega)]; exact mul_zero _
  refine ⟨x, tbl w, H, fun G => ?_, (first w _).trans u0, ((hidden TB ky).1 x _ H k).imp fun _ h => h.1⟩
  rw [show (0 : ℕ → Q) = tbl fun _ _ _ => false by funext i; simp [tbl, toK]] at G
  have r := (Mk.g_row (Z := Z) 0 _).symm.trans (G.top.1 0 Nat.one_pos 0 (Nat.two_pow_pos _))
  rw [v] at r; exact zero_row p1 r
#print axioms honest_call
end TowerProofs.ReferenceVerifier.MaskedInstance
