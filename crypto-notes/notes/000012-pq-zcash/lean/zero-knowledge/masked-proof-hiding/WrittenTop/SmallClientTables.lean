import WrittenTop.SmallClientChecks
/-! A list with one item, and two valid tables of the small program for it: wallet proof 0 of client 0 is live in one, and wallet proof 2
in the other.  No table that vanishes off the mask and product words is valid. -/
open Finset Classical
namespace TowerProofs.ReferenceVerifier.SmallClient
open IndexMaps SlotProgramsModel Fmt WeightExact
attribute [local irreducible] instFintypeQ
/-- the row segment that holds data word 939 + b of client 0 -/
noncomputable def seg (g : ℕ) (b : Bool) : ℕ := blk g (KL.in9 (8107 + b.toNat)) 0 58 + shO (fmt g)
noncomputable def table (g : ℕ) (b : Bool) (i : ℕ) : Q := if i = 64 * seg g b then tfQ 0 else 0
/-- the list with the one item (1, 0) -/
def oneItem {Msg : Type} (_ : Msg) (i : ℕ) : Q × Q := if i = 0 then (1, 0) else (0, 0)
/-- bit b of symbol i belongs to a mask or product word -/
def Free (g i b : ℕ) : Prop := ∃ w : {n // PadCensus.fw 14 29 adv n = true}, ∃ k < 128, ∃ j < 2 ^ g,
  (soS (shO (fmt g)) ((kl (fmt g)).slot prog.z12)).pl j ((kl (fmt g)).cidx (w.1 / 4096) ((w.1 % 4096 - 20) / 16)) = some (i / 64) ∧
    ug (brev 11 (ppos (w.1 % 4096) k % 2048)) = i % 64 ∧ uc (brev 11 (ppos (w.1 % 4096) k % 2048)) = b
theorem table_fix (g b i) : table g b i ∈ fix Q 32 := by unfold table; split_ifs; exacts [tfQ_fix 0, zero_mem _]
theorem seg_lt : ∀ g < 7, ∀ b, 64 * seg g b < 128 * (cert0 g 0).k ∧ seg g b < 2 ^ ((fmt g).LN + 10) := by decide +kernel
theorem in9_lt (o) : KL.in9 o < 512 := by unfold KL.in9; omega
theorem ug64 (u) : ug u < 64 := by have := brev_lt 3 (u / 32 % 8); have := brev_lt 3 (u % 8); unfold ug; omega
theorem uc32 (u) : uc u < 32 := by have := brev_lt 3 (u / 256); have := brev_lt 2 (u / 8 % 4); unfold uc; omega
theorem parity {α β : Type} (m : ℕ) (φ : ℕ → α) (x z : β) {J0 : ℕ} (j0 : J0 < 2 ^ m) : (range (2 ^ (m + 1))).val.map (fun i => (φ (i % 2), if i = 0 then x else z))
    = (range (2 ^ (m + 1))).val.map fun J => (φ (J / 2 ^ m), if J = J0 then x else z) := by
  have p : 0 < 2 ^ m := by positivity
  rw [pow_succ]
  generalize 2 ^ m = M at p j0
  let σ := fun n => if n = 0 then J0 else if n = J0 then 0 else n
  refine Multiset.map_eq_map_of_bij_of_nodup _ _ (range _).nodup (range _).nodup (fun a _ => σ (a / 2 + M * (a % 2))) (fun a l => ?_) (fun a l b l' e => ?_) (fun b l => ?_) fun a l => ?_
  · have := mem_range.mp l; refine mem_range.mpr ?_; rcases Nat.mod_two_eq_zero_or_one a with x | x <;> simp only [x, σ] <;> split_ifs <;> omega
  · have := mem_range.mp l; have := mem_range.mp l'
    rcases Nat.mod_two_eq_zero_or_one a with x | x <;> rcases Nat.mod_two_eq_zero_or_one b with y | y <;> simp only [x, y, σ] at e <;> split_ifs at e <;> omega
  · have := mem_range.mp l
    by_cases c : b < M
    · refine ⟨2 * σ b, mem_range.mpr (by simp only [σ]; split_ifs <;> omega), ?_⟩
      rw [show 2 * σ b / 2 + M * (2 * σ b % 2) = σ b by simp]; simp only [σ]; split_ifs <;> omega
    · refine ⟨2 * (b - M) + 1, mem_range.mpr (by omega), ?_⟩
      rw [show (2 * (b - M) + 1) / 2 + M * ((2 * (b - M) + 1) % 2) = b by simp [Nat.add_mod]; omega]; simp only [σ]; split_ifs <;> omega
  · have := mem_range.mp l
    have d : (a / 2 + M * (a % 2)) / M = a % 2 := by rw [Nat.add_mul_div_left _ _ p, Nat.div_eq_of_lt (by omega), zero_add]
    refine Prod.ext (congrArg φ ?_) (if_congr ?_ rfl rfl)
    · simp only [σ]; split_ifs with e e'
      · rw [← d, e, Nat.div_eq_of_lt j0, Nat.zero_div]
      · rw [← d, e', Nat.div_eq_of_lt j0, Nat.zero_div]
      · exact d.symm
    · rcases Nat.mod_two_eq_zero_or_one a with x | x <;> simp only [x, σ] <;> split_ifs <;> omega
/-- no mask or product word lies in the segments of the data words -/
theorem not_free {g al s u b} (a : al < 2 ^ g) (e : s = 939 ∨ s = 940) (l : u < 64) : ¬ Free g (u + 64 * (blk g (KL.in9 (7168 + s)) al 58 + shO (fmt g))) b := by
  rintro ⟨⟨w, f⟩, k, -, j, -, e', -⟩
  simp only [PadCensus.fw, adv, Bool.and_eq_true, decide_eq_true_eq] at f
  have u : (kl (fmt g)).ub = 5 := (by decide : lg 30 = 5)
  simp only [soS, KL.slot, plK, (kl (fmt g)).cidx_dec, brev_brev (show w / 4096 / 512 < 2 ^ (kl (fmt g)).ub by rw [u]; omega), brev_brev (n := 9) (in9_lt (w / 4096)), unit,
    show (kl (fmt g)).C = 14 from rfl, show (kl (fmt g)).H = 29 from rfl, show (kl (fmt g)).g = g from rfl] at e'
  rw [if_neg (by omega), if_pos (by omega), Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt l, zero_add] at e'
  have := blk_inj (in9_lt _) (in9_lt _) (brev_lt g j) a (Nat.add_right_cancel (Option.some.inj e'))
  unfold KL.in9 at this; omega
theorem weight_zero (g q p) (l : brev 20 p < 4096) : (kl (fmt g)).MT prog q p = 0 := by
  have r : ∀ s, row (prog.z12.cls.getD · 0) s 12 = if s < 8192 then s / 4096 * 4096 else s := fun s => by
    simp only [row, cls_eq, Nat.reduceLT, if_true]
    by_cases e : s < 8192
    · simp only [if_pos e]
    · simp only [if_neg e]
  simp only [KL.MT, KL.slot, r, show (kl (fmt g)).n = 20 from rfl, show prog.z12.ns = 33823 from rfl, show prog.cls.getD 12 0 = 8192 by decide +kernel, decide_eq_true_eq]
  rw [if_congr (Q := brev 20 p < 8192 ∧ brev 20 q / 2 ^ 12 = brev 20 p / 2 ^ 12) (by split_ifs <;> omega) rfl rfl, sub_self]
variable {Msg Cell : Type} [Fintype Cell] [Nonempty Cell] {c : Coin Cell} (dK un : Msg → ℕ → Q) {g : ℕ} (l : g < 7) (m : 4096 ≤ c.n)
include l m
theorem cd_of (a : Q) (β : ℕ → Q) (h : a ∈ fix Q 32) (b : ∀ c, Bit (β c)) (e : a = ∑ c ∈ range 32, tfQ c * β c) : ∀ k < 32, Coin.cdQ a k = β k :=
  MkG.cd_eq (sz (c := c) (Y := ⟨fun _ => .ret fun _ => ⟨[], 0, 0⟩, [], _, fun _ _ => True⟩) (fun (_ : Unit) _ => 0) (fun _ _ => 0) (good l 0) m (sides l).2.1.1 rfl) h b e
theorem table_cd (b i) : ∀ k < 32, Coin.cdQ (table g b i) k = if i = 64 * seg g b ∧ k = 0 then 1 else 0 :=
  cd_of l m _ _ (table_fix g b i) (fun k => by split_ifs; exacts [.inr rfl, .inl rfl]) (by
    by_cases a : i = 64 * seg g b
    · simp [table, a]
    · rw [table, if_neg a]; exact (sum_eq_zero fun k _ => by rw [if_neg fun e => a e.1, mul_zero]).symm)
omit m in
/-- the forms read hint words, and a hint word is read off 128 bits of the table -/
theorem forms_read (enc) (pub : Msg → ℕ → ℕ → Q) (L T x) (f : ℕ → Q) :
    let a := built c dK un enc (fmt g) prog ((fmt g).padsT 32768) 11 13 (level (cert0 g 0)) (cert0 g 0) (brev 20 33820) (fun x => (kl (fmt g)).x (pub x)) L T x
    ∀ j < 2 ^ g, ∀ k < 4, ∀ p, a.P.val (a.P.env (a.dX a.x) a.N.nJ (a.N.bits f) j) k p = if 0 < reads k (brev 20 p) ∧ reads k (brev 20 p) < 942 then
      ∑ i ∈ range 128, Q.of (2 ^ i) * rd ((fmt g).LN + 10) (soW (shO (fmt g)) ((fmt g).LN + 10) (a.N.bits f))
        (some (blk g (KL.in9 (7168 + (reads k (brev 20 p) - 1))) (brev g j) (28 + 2 * ((7168 + (reads k (brev 20 p) - 1)) / 512)))) (brev 11 i) else 0 := by
  intro a j x' k y p
  let W' := soW (shO (fmt g)) ((fmt g).LN + 10) (a.N.bits f)
  have hr : ∀ J u, Bit (rd ((fmt g).LN + 10) (a.N.bits f) (some J) u) := fun J u => by
    simp only [rd]; split_ifs; exacts [Coin.cdQ_ok.1 _ _, .inl rfl]
  have hW : ∀ J u, Bit (W' J u) := fun J u => hr _ _
  let w := fun al s => wd ((kl (fmt g)).cl W' al) (pub x al) (place s)
  have wb : ∀ al s, s < 941 → ∀ i < 128, (w al s).bit i = decide (rd ((fmt g).LN + 10) W' (some (blk g (KL.in9 (7168 + s)) al (28 + 2 * ((7168 + s) / 512)))) (brev 11 i) = 1) := fun al s a i k => by
    have p1 : place s % 4096 = 20 := by unfold place; omega
    have p2 : place s / 4096 = 7168 + s := by unfold place; omega
    have : ∀ i < 128, ((kl (fmt g)).cl W' al).hnt (place s) i = decide (rd ((fmt g).LN + 10) W' (some (blk g (KL.in9 (7168 + s)) al (28 + 2 * ((7168 + s) / 512)))) (brev 11 i) = 1) := fun i k => by
      simp only [KL.cl, KL.place, unit, ppos, p1, p2, kl, fmt, Nat.lt_irrefl, if_false, Nat.sub_self, zero_mul, zero_add, Nat.div_eq_of_lt (show i < 2048 by omega), Nat.mod_eq_of_lt (show i < 2048 by omega)]
      rw [if_neg (by omega), if_pos (by omega), Option.map_some]; congr 5; omega
    simp only [w, wd, p1, Nat.lt_irrefl, if_false, show 20 < 52 by omega, if_true, KL.q2_bit, Rows.mk_get]
    split_ifs with e
    · rw [decide_eq_true e, Bool.true_and, this i k]
    · rw [decide_eq_true (show i - 64 < 64 by omega), Bool.true_and, show 64 + (i - 64) = i by omega, this i k]
  have := KL.val_eq (pub x) (prog_ok g 0) hW (brev_lt g j) k (brev_lt 20 p)
  rw [show brev (kl (fmt g)).g (brev g j) = j from brev_brev x', Prog.fv, sel_eq y, form_eq, formAt] at this
  refine (congrFun (congrFun (val_so _ _ _ _ _ _) k) p).trans (Eq.trans ?_ (this.trans ?_))
  · simp only [Slot.val_eq, KL.slot, kl, fmt, brev_brev (brev_lt 20 p)]; rfl
  · split_ifs with e; swap; rfl
    simp only [SlotProgramsModel.tsum, one_mul, add_zero, ap]
    refine (KL.apl_eq _ _ 128).trans (sum_congr rfl fun i k => ?_)
    rw [view_eq i (mem_range.mp k), show (wd _ _ _).bit i = _ from wb _ _ (by omega) i (mem_range.mp k)]
    have b : ∀ J u, toK (decide (rd ((fmt g).LN + 10) W' (some J) u = 1)) = rd ((fmt g).LN + 10) W' (some J) u := fun J u => by
      have : Bit (rd ((fmt g).LN + 10) W' (some J) u) := by simp only [rd]; split_ifs; exacts [hW _ _, .inl rfl]
      rcases this with b | b <;> rw [b] <;> simp [toK]
    rw [b]
theorem table_hon (enc) (pub : Msg → ℕ → ℕ → Q) (x b) :
    let a := built c dK un enc (fmt g) prog ((fmt g).padsT 32768) 11 13 (level (cert0 g 0)) (cert0 g 0) (brev 20 33820) (fun x => (kl (fmt g)).x (pub x)) oneItem 0 x
    a.Z.Hon a.N a.dX a.Rel a.Y a.x (table g b) := by
  intro a
  let W := a.N.bits (table g b)
  have b1 := Bool.toNat_le b
  have bt : ∀ J u, W J u = if ug u + 64 * J = 64 * seg g b ∧ uc u = 0 then 1 else 0 := fun J u => table_cd l m b _ _ (uc32 u)
  let W' := soW (shO (fmt g)) ((fmt g).LN + 10) W
  have off : ∀ n a al U u, a < 512 → al < 2 ^ g → (a = KL.in9 (8107 + b.toNat) → al = 0 → U ≠ 58) → rd n W' (some (blk g a al U)) u = 0 := fun n a al U u x y z => by
    simp only [rd, W', soW, bt]
    split_ifs with _ _ e <;> try rfl
    have e' : blk g a al U = blk g (KL.in9 (8107 + b.toNat)) 0 58 := by have := ug64 u; have := e.1; unfold seg at this; omega
    obtain ⟨rfl, rfl⟩ := blk_inj x (in9_lt _) y (Nat.two_pow_pos g) e'
    exact (z rfl (by unfold blk at e'; omega) rfl).elim
  let V := fun j => a.P.val (a.P.env (a.dX a.x) a.N.nJ W j)
  have ve : ∀ j < 2 ^ g, ∀ k < 4, ∀ p, V j k p = if j = 0 ∧ reads k (brev 20 p) = 940 + b.toNat then 1 else 0 := fun j x' k y p => by
    refine (forms_read dK un l enc pub oneItem 0 x (table g b) j x' k y p).trans ?_
    generalize reads k (brev 20 p) = r
    by_cases e : j = 0 ∧ r = 940 + b.toNat
    · obtain ⟨rfl, rfl⟩ := e
      rw [if_pos (by omega), if_pos ⟨rfl, rfl⟩, KL.brev_zero, show 7168 + (940 + b.toNat - 1) = 8107 + b.toNat by omega, show 28 + 2 * ((8107 + b.toNat) / 512) = 58 by omega]
      have s : blk g _ 0 58 + shO (fmt g) < _ := (seg_lt g l b).2
      refine (sum_eq_single_of_mem 0 (by simp) fun i k n => ?_).trans ?_
      · have u : ¬ (ug (brev 11 i) = 0 ∧ uc (brev 11 i) = 0) := (by decide +kernel : ∀ i < 128, i ≠ 0 → ¬ (ug (brev 11 i) = 0 ∧ uc (brev 11 i) = 0)) i (mem_range.mp k) n
        refine mul_eq_zero_of_right _ ?_
        change rd _ W' _ _ = _
        simp only [rd, W', soW, bt]
        rw [if_pos s, if_neg fun r : _ ∧ _ => u ⟨by have := r.1; unfold seg at this; omega, r.2⟩, ite_self]
      · change _ * rd _ W' _ _ = _
        simp only [rd, W', soW, bt]
        rw [if_pos (lt_of_le_of_lt (Nat.le_add_right _ _) s), if_pos s, if_pos ⟨(zero_add _), rfl⟩]; exact mul_one _
    · rw [if_neg e]; split_ifs with a; swap; rfl
      refine sum_eq_zero fun i _ => mul_eq_zero_of_right _ (off _ _ _ _ _ (in9_lt _) (brev_lt _ _) fun u v w => e ⟨?_, by unfold KL.in9 at u; omega⟩)
      rw [← brev_brev x', v, KL.brev_zero]
  have vg : ∀ j < 2 ^ g, ∀ p, Slot.G (V j) p = if j = 0 ∧ brev 20 p = 8 * b.toNat then 1 else 0 := fun j x p => by
    rw [Slot.G, ve j x 0 (by omega), ve j x 1 (by omega), ve j x 2 (by omega)]
    generalize brev 20 p = s
    by_cases e : j = 0; swap; · simp [e]
    simp only [e, true_and, reads, show (0 : ℕ) ≠ 3 by omega, show (1 : ℕ) ≠ 3 by omega, show (2 : ℕ) ≠ 3 by omega, show (0 : ℕ) ≠ 2 by omega, show (1 : ℕ) ≠ 2 by omega, if_false, if_true]
    split_ifs <;> first | omega | simp [CharTwo.add_self_eq_zero]
  have br : ∀ p < 2 ^ 20, brev 20 p = 8 * b.toNat ↔ p = 2 ^ 16 * b.toNat := fun p x =>
    have : brev 20 (2 ^ 16 * b.toNat) = 8 * b.toNat := by cases b <;> decide
    ⟨fun e => brev_inj x (by omega) (e.trans this.symm), fun e => e ▸ this⟩
  have lo : ∀ n i d e, i + 4 * d < 512 → a.N.Y.low a.N.nJ W n i d e = 0 := fun n i d e x => by
    show (soY _ _).low _ _ _ _ _ _ = _
    rw [low_so]
    induction n with
    | zero => rfl
    | succ n ih =>
      have v : ((kl (fmt g)).sys prog).wv ((fmt g).LN + 10) W' n i d e = 0 := funext fun y => by
        simp only [Sys.wv, KL.sys, n4]
        split_ifs with r; swap; rfl
        have := (brev_lt (ns n) (y % 2 ^ ns n)).trans_le (Nat.pow_le_pow_right two_pos (ns_le n))
        exact off _ _ _ _ _ x (Nat.mod_lt _ (by positivity)) fun _ _ => by have : _ < 14 := r; omega
      have t : ((kl (fmt g)).sys prog).ct n i d e = 0 := funext fun y => by simp [KL.sys, n4, prog, Rows.plane, toK]
      funext y
      have ih : ((kl (fmt g)).sys prog).low ((fmt g).LN + 10) W' n i d e = 0 := ih
      show _ * _ + _ = _
      simp only [Sys.form]
      erw [v, t, ih]; simp [TowerProofs.ip]
  have fi : ∀ I, (a.Z.fi I).1 + 4 * (a.Z.fi I).2.1 < 512 := fun I => by
    simp only [a, built, mkS, mkT, fiP]
    generalize tau _ _ = t
    have := brev_lt 3 (t % 8); have := brev_lt 6 (t / 2 ^ (9 + (fmt g).NT - 6)); omega
  have md := fun J => Nat.mod_lt J (Nat.two_pow_pos g)
  have nz : ∀ J y, 2048 ≤ y → y < 8192 → Slot.G (V (J % 2 ^ g)) (2 ^ 7 * y) = 0 := fun J y u v =>
    (vg _ (md J) _).trans (if_neg fun e => by have := (br (2 ^ 7 * y) (by omega)).mp e.2; omega)
  have dv : ∀ J < 2 ^ (g + 11), J / 2 ^ g < 2048 := fun J x => Nat.div_lt_of_lt_mul (by rwa [pow_add] at x)
  refine ⟨⟨fun y _ => congrFun (lo _ _ _ _ (fi _)) _, fun j _ y _ => ?_⟩, ⟨fun j x q _ => sum_eq_zero fun p _ => ?_, ?_, fun J x => ?_⟩,
    fun j x i mi => ?_, fun i => Coin.cdQ_ok.2 _ (table_fix g b i)⟩
  · simp only [Sys.fT, Sys.outs]; rw [lo _ _ _ _ (fi _)]; simp
  · by_cases e : brev 20 p < 4096
    · exact mul_eq_zero_of_left (weight_zero g q p e) _
    · exact mul_eq_zero_of_right _ ((vg j x p).trans (if_neg (by omega)))
  · refine (parity (g + 10) (fun n => (n : Q)) ((1, 0) : Q × Q) (0, 0) (J0 := 2 ^ g * (512 * b.toNat)) (by
      rw [pow_add]; exact Nat.mul_lt_mul_of_pos_left (by omega) (by positivity))).trans (Multiset.map_congr rfl fun J x => ?_)
    have := dv J (mem_range.mp x)
    have e : (J % 2 ^ g = 0 ∧ brev 20 (2 ^ 7 * (J / 2 ^ g)) = 8 * b.toNat) ↔ J = 2 ^ g * (512 * b.toNat) := by
      rw [br _ (by omega)]
      refine ⟨fun e => by rw [← Nat.div_add_mod J (2 ^ g), e.1, show J / 2 ^ g = 512 * b.toNat by omega, add_zero], fun e => ?_⟩
      rw [e, Nat.mul_mod_right, Nat.mul_div_cancel_left _ (by positivity)]; omega
    refine Prod.ext rfl (Prod.ext ?_ ?_)
    · refine Eq.trans ?_ ((vg _ (md J) _).trans (if_congr e rfl rfl)).symm
      split_ifs <;> rfl
    · refine Eq.trans ?_ (nz J (J / 2 ^ g + 2 ^ 12) (le_add_left (by omega)) (by omega)).symm
      split_ifs <;> rfl
  · have := dv J x
    have e : (J + 2 ^ (g + 11)) / 2 ^ g = J / 2 ^ g + 2048 := by rw [pow_add, Nat.add_mul_div_left _ _ (by positivity)]; rfl
    refine (Prod.ext (nz (J + 2 ^ (g + 11)) ((J + 2 ^ (g + 11)) / 2 ^ g) (e ▸ le_add_left le_rfl) (by omega))
      (nz (J + 2 ^ (g + 11)) ((J + 2 ^ (g + 11)) / 2 ^ g + 2 ^ 12) (le_add_left (by omega)) (by omega)) : _ = ((0, 0) : Q × Q)).trans ?_
    simp [Slot.anc, mle_eq, TowerProofs.ip, a, built]
  · have u : ((fmt g).padsT 32768).lw i ∈ used g := by rw [used, tT_eq]; exact List.mem_map_of_mem mi
    obtain ⟨u1, u2, -⟩ := (used_ok g l).2 _ u
    have z : ∀ j < 2 ^ g, V j 3 (brev 20 (((fmt g).padsT 32768).lw i)) = 0 := fun j x => by
      rw [ve j x 3 (by omega), brev_brev (by omega), if_neg]
      rw [reads, if_pos rfl, if_pos ⟨u1, u2⟩]; omega
    have k : ∀ n (sw : ℕ → ℕ) (d d' : ℕ → Q), d (sw i) = d' (sw i) → pa n sw d i = pa n sw d' i := fun n sw d d' e => by rw [pa, pa, trunc, trunc, e]
    exact k _ _ (V j 3) (V 0 3) ((z j x).trans (z 0 (Nat.two_pow_pos g)).symm)
theorem zero_not_hon (enc) (pub : Msg → ℕ → ℕ → Q) (T x) (f : ℕ → Q) (h : ∀ i, ∀ b < 32, Coin.cdQ (f i) b = Coin.cdQ 0 b ∨ Free g i b) :
    let a := built c dK un enc (fmt g) prog ((fmt g).padsT 32768) 11 13 (level (cert0 g 0)) (cert0 g 0) (brev 20 33820) (fun x => (kl (fmt g)).x (pub x)) oneItem T x
    ¬ a.Z.Hon a.N a.dX a.Rel a.Y a.x f := by
  intro a H
  obtain ⟨J, x', e⟩ := Multiset.mem_map.mp (H.top.2.1 ▸ Multiset.mem_map_of_mem _ (mem_range.mpr (Nat.two_pow_pos _)))
  have x' : J / 2 ^ g < 2048 := Nat.div_lt_of_lt_mul (by have := mem_range.mp x'; rwa [pow_add] at this)
  have s : brev 20 (2 ^ 7 * (J / 2 ^ g)) < 8192 := by
    rw [show 20 = 7 + 13 from rfl, ProgramTables.brev_add, Nat.mul_mod_right, KL.brev_zero]; simpa using brev_lt 13 _
  have z : ∀ k < 3, a.P.val (a.P.env (a.dX a.x) a.N.nJ (a.N.bits f) (J % 2 ^ g)) k (2 ^ 7 * (J / 2 ^ g)) = 0 := fun k y => by
    rw [forms_read dK un l enc pub oneItem T x f _ (Nat.mod_lt _ (by positivity)) k (by omega)]
    have r : ∀ s < 8192, 0 < reads k s → reads k s - 1 = 939 ∨ reads k s - 1 = 940 := fun s a => by simp only [reads]; split_ifs <;> omega
    split_ifs with u; swap; rfl
    have r := r _ s u.1
    generalize reads k _ - 1 = n at r
    refine sum_eq_zero fun i _ => mul_eq_zero_of_right _ ?_
    rw [show 28 + 2 * ((7168 + n) / 512) = 58 by omega]
    simp only [rd, soW]
    split_ifs <;> try rfl
    exact ((h _ _ (uc32 _)).resolve_right (not_free (brev_lt _ _) r (ug64 _))).trans (cd_of l m 0 0 (zero_mem _) (fun _ => .inl rfl) (by simp) _ (uc32 _))
  have : Slot.G (a.P.val (a.P.env (a.dX a.x) a.N.nJ (a.N.bits f) (J % 2 ^ g))) (2 ^ 7 * (J / 2 ^ g)) = 1 := congrArg (·.2.1) e
  rw [Slot.G, z 0 (by omega), z 2 (by omega), zero_mul, zero_add] at this
  exact zero_ne_one this
end TowerProofs.ReferenceVerifier.SmallClient
