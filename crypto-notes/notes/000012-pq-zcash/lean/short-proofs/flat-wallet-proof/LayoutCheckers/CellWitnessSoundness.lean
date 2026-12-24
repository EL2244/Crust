import LayoutCheckers.BaseLayoutChecker
import LayoutCheckers.InstanceGateSpec
import LedgerRules.LoadedFileRows
import LedgerRules.LeafTableOneString
/-! Soundness side: cells that meet the rows of the proof system give a witness of the circuit. -/
set_option linter.deprecated false
namespace LayoutChecks
open TowerField RowChecker CompiledCircuits Leaf Bits
theorem bkt_get {α} (n) (k : α → Nat) (j) (h : j < n) : ∀ l, (bkt n k l)[j]? = some (l.filter fun q => k q = j)
  | [] => by simp [bkt, h]
  | q :: l => by
    have := bkt_get n k j h l
    unfold bkt at this ⊢
    rw [List.foldr_cons, Array.getElem?_modify, this, List.filter_cons]
    by_cases c : k q = j <;> simp [c]
theorem Wl_dI (d : Dp) (Cn) {I} (h : I < d.NB) (u) : Wl (dI d (bkt d.NB (· % 65536) d.RF) (bkt d.NB (·.1 % 65536) d.CN) I) Cn I u = Wl d Cn I u := by
  simp only [Wl, dI, Array.getD_eq_getD_getElem?, bkt_get _ _ _ h, Option.getD_some, List.filter_filter]
  congr 2 <;> exact List.filter_congr fun x _ => by simp; tauto
theorem lookF {kb n k sl I} (l) (a : I < n) (b : k < 3) (c : sl < 44) : ((buckets kb (132 * n) l).getD (CompiledCircuits.key kb k sl I) []).flatMap (atF kb k sl I) = l.flatMap (atF kb k sl I) := by
  have : I / 2 ^ kb ≤ I := Nat.div_le_self _ _
  rw [Array.getD_eq_getD_getElem?, buckets_get _ _ _ (by unfold CompiledCircuits.key; omega), Option.getD_some]
  induction l with
  | nil => rfl
  | cons q l ih =>
    rw [List.filter_cons, List.flatMap_cons, ← ih]; split
    · rfl
    · next h =>
      rw [atF, if_neg, List.nil_append]
      rintro ⟨rfl, rfl, e⟩; refine h (decide_eq_true ?_); unfold CompiledCircuits.key; split at e <;> rw [e]
theorem instF_congr {G G' : Nat → Nat → Nat → Lc} {I} (h : ∀ k < 3, ∀ s < 44, G k s I = G' k s I) : instF G I = instF G' I := by
  have e : ∀ a n, a + n ≤ 44 → ∀ s ∈ List.range' a n, G 0 s I = G' 0 s I ∧ G 1 s I = G' 1 s I ∧ G 2 s I = G' 2 s I := fun a n u s m => by
    have := (List.mem_range'_1.1 m).2; exact ⟨h _ (by omega) _ (by omega), h _ (by omega) _ (by omega), h _ (by omega) _ (by omega)⟩
  unfold instF; congr 1
  · refine List.map_congr_left fun j m => ?_
    have := List.mem_range.1 m; congr 1
    · exact List.map_congr_left fun s m => by simp only [e _ _ (by omega) s m]
    · exact List.flatMap_congr fun s m => (e _ _ (by omega) s m).2.2
  · exact List.map_congr_left fun s m => by simp only [e _ _ (by omega) s m]
theorem has_ok {d : Dp} {v i} (h : ∀ I < 2 ^ d.NI, ∀ r ∈ instF (G d) I, r.Holds v) (r) (e : hasR (tabF d) i r = true) : r.Holds v := by
  refine (parts_iff v r).1 fun s m => ?_
  have := Array.mem_of_getElem? (of_decide_eq_true (List.all_eq_true.1 e s m))
  simp only [tabF, List.mem_toArray, List.mem_cons, List.mem_flatMap, List.mem_range] at this
  obtain rfl | ⟨I, a, r, b, c⟩ := this
  · rfl
  · rw [instF_congr (G' := G d) fun k p s q => lookF _ a p q] at b
    exact (parts_iff v r).2 (h I a r b) s c
theorem lcv_congr {v w : Nat → K} : ∀ l : Lc, (∀ e ∈ l, v e.1 = w e.1) → lcv v l = lcv w l
  | [], _ => rfl
  | e :: l, h => by rw [lcv_cons, lcv_cons, h e (by simp), lcv_congr l fun f m => h f (by simp [m])]
theorem kl_kT (v) : ∀ l, lcv v (kl l) = kT (lcv v (kl l)).c0
  | [] => rfl
  | e :: l => by
    have : lcv v (kl (e :: l)) = kT (kmul e.2 (v e.1) ^^^ (lcv v (kl l)).c0) := by rw [← kT_add, ← kT_mul, ← kl_kT v l]; rfl
    rw [this]; rfl
def alu (a b : K) (j : Nat) : K := if j = 190 then a ^^^ b ^^^ (a + b) else if j = 191 then (if a.toNat + b.toNat ≥ 2 ^ 64 then 1#64 else 0#64) else a &&& b
theorem alu_ok (a b : K) : a ^^^ b ^^^ alu a b 190 = a + b + (BitVec.ofBool ((alu a b 191).getLsbD 1)).setWidth 64 ∧
    (alu a b 191).getLsbD 0 = decide (a.toNat + b.toNat + ((alu a b 191).getLsbD 1).toNat ≥ 2 ^ 64) ∧ (∀ i, 2 ≤ i → (alu a b 191).getLsbD i = false) ∧ alu a b 192 = a &&& b := by
  have e : ∀ i, (alu a b 191).getLsbD i = (decide (i = 0) && decide (a.toNat + b.toNat ≥ 2 ^ 64)) := fun i => by
    rw [alu, if_neg (by omega), if_pos rfl]; split
    · next h => rw [decide_eq_true h]; simp
    · next h => rw [decide_eq_false h]; simp
  refine ⟨?_, by rw [e, e]; rfl, fun i h => by rw [e, decide_eq_false (by omega)]; rfl, rfl⟩
  rw [e, alu, if_pos rfl, ← BitVec.xor_assoc]; simp
variable (D : Nat → List (Nat × K)) (H : Nat → HB) (v : Nat → K)
def dv (x : Nat) : K := (lcv v (kl (D x))).c0
/-- the witness -/
def wit (x : Nat) : K := if free H x then alu (dv D v (256 * (x / 256) + 188)) (dv D v (256 * (x / 256) + 189)) (x % 256) else dv D v x
theorem sub_ok : ∀ l, nofree H l = true → lcv (wit D H v) l = lcv v (sub D l)
  | [], _ => rfl
  | e :: l, h => by
    simp only [nofree, List.all_cons, Bool.and_eq_true, Bool.not_eq_true'] at h
    rw [sub, List.flatMap_cons, lcv_append, lcv_scale, kl_kT, lcv_cons, sub_ok l h.2, wit, h.1]; rfl
theorem dot_ok : ∀ ps : List (Lc × Lc), ps.all (fun p => nofree H p.1 && nofree H p.2) = true →
    dotv (wit D H v) ps = dotv v (ps.map fun p => (sub D p.1, sub D p.2))
  | [], _ => rfl
  | p :: l, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    rw [List.map_cons, dotv, dotv, dot_ok l h.2, sub_ok D H v _ h.1.1, sub_ok D H v _ h.1.2]

theorem halves_congr {z z' : Nat → K} {a n} (h : ∀ j, a ≤ j → j < a + n → z j = z' j) : halves z (2 * a) (2 * n) = halves z' (2 * a) (2 * n) :=
  List.map_congr_left fun q m => by have := List.mem_range'_1.1 m; rw [half, half, h _ (by omega) (by omega)]
theorem lf_congr {a b : K} (h : a &&& msk = b &&& msk) : (∀ i, i < 57 ∨ i = 63 → a.getLsbD i = b.getLsbD i) ∧
    ∀ o, o ≤ 32 → a.extractLsb' o 32 &&& 0xff#32 = b.extractLsb' o 32 &&& 0xff#32 := by
  have m : ∀ i < 64, i < 57 ∨ i = 63 → msk.getLsbD i = true := by decide +kernel
  have f : ∀ i < 32, 8 ≤ i → (0xff#32).getLsbD i = false := by decide +kernel
  have k : ∀ i, i < 57 ∨ i = 63 → a.getLsbD i = b.getLsbD i := fun i e => by
    simpa only [BitVec.getLsbD_and, m i (by omega) e, Bool.and_true] using congrArg (·.getLsbD i) h
  refine ⟨k, fun o e => BitVec.eq_of_getLsbD_eq fun i l => ?_⟩
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_extractLsb']
  by_cases c : 8 ≤ i
  · simp only [f i l c, Bool.and_false]
  · rw [k _ (by omega)]
section
variable {z z' : Nat → K} (a : z 166 = z' 166) (l : z 167 &&& msk = z' 167 &&& msk) (m : ∀ j, 168 ≤ j → j < 180 → z j = z' j)
include a l m
theorem hash_congr (o : ∀ j, 184 ≤ j → j < 188 → z j = z' j) (h : Block.HashRel z') : Block.HashRel z := by
  unfold Block.HashRel Block.iv Block.oneBit at *
  rw [halves_congr (a := 184) (n := 4) o, halves_congr (a := 176) (n := 4) fun j p q => m j (by omega) q,
    halves_congr (a := 168) (n := 8) fun j p q => m j p (by omega), a, (lf_congr l).1 56 (by omega)]
  exact h.trans (congrArg₂ _ ((lf_congr l).2 0 (by omega)).symm ((lf_congr l).2 32 (by omega)).symm)
theorem hi_congr (o : (z 167).getLsbD 63 = true → ∀ j, 180 ≤ j → j < 184 → z j = z' j) (h : Cell.HiRel z') : Cell.HiRel z := fun p q => by
  rw [halves_congr (a := 180) (n := 4) (o q), halves_congr (a := 176) (n := 4) fun j p q => m j (by omega) q,
    halves_congr (a := 168) (n := 8) fun j p q => m j p (by omega), a, show half z 334 &&& _ = half z' 334 &&& _ from (lf_congr l).2 0 (by omega),
    show half z 335 &&& _ = half z' 335 &&& _ from (lf_congr l).2 32 (by omega)]
  exact h ((lf_congr l).1 56 (by omega) ▸ p) ((lf_congr l).1 63 (by omega) ▸ q)
end

theorem blk_ok {Cn sel I} {has : Row → Bool} {W : Nat → Lc} {o : Nat → K} (hh : ∀ r, has r = true → r.Holds v) (h1 : v (1024 * Cn) = 1#64)
    (ho : ∀ t < 8, v (OV I t) = o t) (gs : GateSpec sel (fun u => (lcv v (W u)).c0) o) (h : blkOk Cn D H sel has W I = true) :
    BK RealLg (blk (wit D H v) I) := by
  have E : ∀ {a b}, has ⟨[], a ++ b⟩ = true → (lcv v a).c0 = (lcv v b).c0 := fun e => congrArg _ ((holds_eq v _ _).1 (hh _ e))
  generalize hz : blk (wit D H v) I = z
  have z0 : ∀ j < 256, z j = if !(H I).ad && decide (190 ≤ j ∧ j < 193) then alu (dv D v (256 * I + 188)) (dv D v (256 * I + 189)) j else dv D v (256 * I + j) := fun j e => by
    rw [← hz, blk, wit, free, show (256 * I + j) / 256 = I by omega, show (256 * I + j) % 256 = j by omega]
  have z1 : ∀ j < 190, (lcv v (kl (D (256 * I + j)))).c0 = z j := fun j e => by rw [z0 j (by omega), if_neg (by simp; omega)]; rfl
  have z2 : ∀ j < 190, lcv v (kl (D (256 * I + j))) = kT (z j) := fun j e => by rw [kl_kT, z1 j e]
  have V : ∀ t < 8, (lcv v (var (OV I t))).c0 = o t := fun t e => by rw [lcv_var, ho t e]; rfl
  have cst : ∀ c l, lcv v ((1024 * Cn, kT c) :: l) = fadd (kT c) (lcv v l) := fun c l => by rw [lcv_cons, h1]; exact congrArg (fadd · _) (fmul_one _)
  obtain ⟨g1, g2, g3, g4⟩ := gs
  generalize hW : (fun u => (lcv v (W u)).c0) = Wk at *
  have rd : ∀ {a n}, ((List.range' a n).all fun j => has ⟨[], kl (D (256 * I + j)) ++ W (vwd (j - 122))⟩) = true →
      ∀ j, a ≤ j → j < a + n → dv D v (256 * I + j) = Wk (vwd (j - 122)) := fun e j p q =>
    (E (List.all_eq_true.1 e j (List.mem_range'_1.2 ⟨p, q⟩))).trans (congrFun hW _)
  have rd' : ∀ {a n}, ((List.range' a n).all fun j => has ⟨[], kl (D (256 * I + j)) ++ W (vwd (j - 122))⟩) = true → a + n ≤ 184 →
      ∀ j, a ≤ j → j < a + n → z j = zOf Wk o j := fun e s j p q => by rw [← z1 j (by omega), zOf, if_neg (by omega)]; exact rd e j p q
  rw [blkOk, Bool.and_eq_true] at h
  obtain ⟨ha, h⟩ := h
  have al : Block.AluRel z := by
    cases c : (H I).ad
    · unfold Block.AluRel Block.cin
      rw [z0 188, z0 189, z0 190, z0 191, z0 192, c] <;> try omega
      exact alu_ok _ _
    · have e : ∀ j, 188 ≤ j → j < 193 → z j = zOf Wk o j := fun j p q => by
        rw [z0 j (by omega), c, zOf, if_neg (by simp), if_neg (by omega)]; exact rd (n := 5) (by rw [c] at ha; exact ha) j p q
      unfold Block.AluRel Block.cin; rw [e 188, e 189, e 190, e 191, e 192]; exact g2; all_goals omega
  split at h
  · have : z 167 = 0#64 := (z1 167 (by omega)).symm.trans (E h)
    exact ⟨fun p => by simp [this] at p, fun u _ p => by simp [this] at p, al⟩
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨r1, r2⟩, r3⟩, h⟩ := h
  have a := rd' r1 (by omega) 166 (by omega) (by omega)
  have m := rd' r2 (by omega)
  have oo : ∀ j, 184 ≤ j → j < 188 → z j = zOf Wk o j := fun j p q => by
    have := E (List.all_eq_true.1 r3 (j - 184) (List.mem_range.2 (by omega)))
    rw [z1 _ (by omega), V _ (by omega), show 184 + (j - 184) = j by omega] at this
    rw [this, zOf, if_pos ⟨p, q⟩]
  have hi : ∀ j, j < 180 → zOf Wk o j = zHi sel Wk o j := fun j e => by rw [zHi, if_neg (by omega)]
  have fin : z 167 &&& msk = zOf Wk o 167 &&& msk → Block.SelRel z → ((z 167).getLsbD 63 = true → ∀ t < 4, z (180 + t) = o (4 + t) ^^^ if sel then Wk (64 + t) else 0#64) → BK RealLg z :=
    fun l s c => rel_bk (hash_congr a l m oo g1) s al (hi_congr (z' := zHi sel Wk o) a l (fun j p q => (m j p q).trans (hi j q)) (fun p j q r => by
      obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le q
      rw [c p t (by omega), zHi, if_pos (And.intro q r), show 180 + t - 176 = 4 + t by omega, show 180 + t - 116 = 64 + t by omega]) g4)
  split at h <;> simp only [Bool.and_eq_true] at h
  · obtain ⟨⟨⟨rfl, s1⟩, s2⟩, s3⟩ := h
    have l := rd' s1 (by omega) 167 (by omega) (by omega)
    have c := rd' s2 (by omega)
    refine fin (by rw [l]) (fun u p q => ?_) fun _ t p => ?_
    · rw [c _ (by omega) (by omega), m _ (by unfold Block.inW; split <;> omega) (by unfold Block.inW; split <;> omega)]; exact g3 rfl u p (l ▸ q)
    · have := E (List.all_eq_true.1 s3 t (List.mem_range.2 p))
      have w : ∀ t < 4, vwd (180 + t - 122) = 64 + t := by decide
      rw [V _ (by omega)] at this
      rw [this, c _ (by omega) (by omega), zOf, if_neg (by omega), w t p]; exact (BitVec.zero_xor).symm
  obtain ⟨⟨⟨⟨⟨⟨⟨s1, s2⟩, s3⟩, s4⟩, s5⟩, s6⟩, s7⟩, s8⟩ := h
  generalize H I = h at *
  obtain ⟨β, hb⟩ : ∃ β, lcv v (kl h.be) = kT β := ⟨_, kl_kT v _⟩
  have s1 := E s1
  rw [z1 _ (by omega), cst, lcv_scale, hb, kT_mul, kT_add] at s1
  have s2 : Wk 57 = h.l0 &&& msk := (congrFun hW _).symm.trans ((E s2).trans (by rw [cst]; exact BitVec.xor_zero))
  have bb : β = 0#64 ∨ β = 1#64 := by
    have := (holds_mul v _ _ _).1 (hh _ s6)
    simp only [lcv_append, lcv_scale, hb, lcv_var, h1, apply_ite (lcv v), kT_mul, kT_add] at this
    have k : kmul (kmul h.al β) (kmul h.bt (β ^^^ 1#64)) = 0#64 := by
      split at this
      · rw [kT_add, kT_mul] at this
        have := kT_inj this
        rw [kmul_xor] at this; simpa using this
      · exact kT_inj ((kT_mul _ _).symm.trans ((congrArg _ (fadd_zero _).symm).trans this))
    simp only [kmul_eq_zero] at k
    simpa [of_decide_eq_true s4, of_decide_eq_true s5] using k
  have lf : β = 0#64 ∧ z 167 = h.l0 ∨ β = 1#64 ∧ z 167 = h.l0 ^^^ h.dl := bb.imp (fun e => ⟨e, by simpa [e, kT] using s1⟩) fun e => ⟨e, by simpa [e, kT] using s1⟩
  have l : z 167 &&& msk = h.l0 &&& msk := by
    rcases lf with ⟨-, e⟩ | ⟨-, e⟩ <;> rw [e]
    refine BitVec.eq_of_getLsbD_eq fun i _ => ?_
    have := congrArg (·.getLsbD i) (of_decide_eq_true s3)
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor, BitVec.getLsbD_zero] at this ⊢
    rw [Bool.and_xor_distrib_right, this, Bool.xor_false]
  refine fin (l.trans (by rw [show zOf Wk o 167 = Wk 57 from rfl, s2, BitVec.and_assoc, BitVec.and_self])) (fun u p q => ?_) fun q t p => ?_
  · have := List.all_eq_true.1 s8 u (List.mem_range.2 p)
    have iw : ∀ u < 12, inW u < 190 := by decide
    have mx : ∀ p < 12, ∀ q < 12, has ⟨[(kl h.be, kl (D (256 * I + inW p)) ++ kl (D (256 * I + inW q)))], kl (D (256 * I + inW p)) ++ kl (D (256 * I + (180 + u % 4)))⟩ = true →
        kmul β (z (inW p) ^^^ z (inW q)) = z (inW p) ^^^ z (180 + u % 4) := fun p a q b e => by
      have := (holds_mul v _ _ _).1 (hh _ e)
      rw [lcv_append, lcv_append, hb, z2 _ (iw p a), z2 _ (iw q b), z2 _ (by omega), kT_add, kT_add, kT_mul] at this
      exact kT_inj this
    show _ = z (inW u)
    simp only [Bool.or_eq_true, Bool.and_eq_true, List.any_eq_true, List.mem_range, Bool.not_eq_true', Bool.or_eq_false_iff] at this
    rcases this with (k | k) | k
    · rcases lf with ⟨-, e⟩ | ⟨-, e⟩ <;> rw [e] at q <;> simp only [q] at k <;> simp at k
    · exact (z1 _ (by omega)).symm.trans ((E k).trans (z1 _ (iw u p)))
    · rcases lf with ⟨rfl, e⟩ | ⟨rfl, e⟩ <;> rw [e] at q
      · obtain ⟨j, a, b⟩ := k.1.resolve_left (by rw [q]; simp)
        have := mx _ p _ (by omega) b
        exact (BitVec.xor_eq_zero_iff.1 (this.symm.trans (by simp))).symm
      · obtain ⟨j, a, b⟩ := k.2.resolve_left (by rw [q]; simp)
        have := mx _ (by omega) _ p b
        simpa [eq_comm] using this
  · have := List.all_eq_true.1 s7 t (List.mem_range.2 p)
    rw [(lf_congr l).1 63 (by omega)] at q
    simp only [q, Bool.not_true, Bool.false_or, Bool.and_eq_true] at this
    rw [← z1 _ (by omega), E this.2, V _ (by omega)]
    cases sel
    · exact BitVec.xor_zero.symm
    · rw [if_pos rfl, ← hW]; dsimp only; rw [E this.1]; exact BitVec.xor_zero.symm

variable {D H} {c b : ByteArray} {Cn id : Nat} {sel : Bool} {cell x : Nat → K} (h : leOk Cn D H c b sel id = true)
  (g : ∀ W, Gates b (parse b) sel W → GateSpec sel W (out b (parse b) sel W)) (R : Rel b (parse b) sel Cn cell x)
include h g R
/-- **Cells to witness**: w is an explicit function of the cells and the hints -/
theorem le_sound : let w := wit D H (ext b (parse b) sel Cn cell)
    w 168 = 1#64 ∧ (∀ I, wd c 1 + I < wd c 2 → BK RealLg (blk w I)) ∧ (glueC c).Sat w ∧ (∀ i < 4, w (169 + i) = x i) ∧ w 173 = .ofNat 64 id := by
  intro w
  simp only [leOk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨-, nb⟩, wf⟩, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩ := h
  obtain ⟨w1, w2, w3, -, -, w4, -⟩ := of_decide_eq_true wf
  have hh := has_ok (i := index (tabF (parse b))) R.glue
  have lo : ∀ j < 2 ^ 40, ext b (parse b) sel Cn cell j = cell j := fun j e => if_pos e
  have o1 := (lo _ (by omega)).trans R.one
  have E : ∀ {j l}, j < 190 → hasR _ _ ⟨[], kl (D j) ++ l⟩ = true → w j = (lcv (ext b (parse b) sel Cn cell) l).c0 := fun p e =>
    (if_neg (by simp [free]; omega)).trans (congrArg T.c0 ((holds_eq _ _ _).1 (hh _ e)))
  refine ⟨by rw [E (by omega) h1, lcv_var]; exact o1, fun I e => ?_, (rowsG_iff _ _).1 fun r m => ?_, fun i e => ?_,
    by rw [E (by omega) h2, lcv_cons, o1]; exact congrArg T.c0 ((fadd_zero _).trans (fmul_one _))⟩
  · refine blk_ok D H _ hh o1 (o := out b (parse b) sel (Wv (parse b) Cn cell I)) (fun t p => ?_) ?_ (List.all_eq_true.1 h5 I (List.mem_range.2 (by omega)))
    · rw [ext, OV, if_neg (by omega), show (2 ^ 40 + 8 * I + t - 2 ^ 40) / 8 = I by omega, show (2 ^ 40 + 8 * I + t - 2 ^ 40) % 8 = t by omega]
    · convert g _ (R.gates I (by omega)) using 2 with u
      rw [Wl_dI _ _ (by omega), Wv]
      refine congrArg _ (lcv_congr _ fun e m => lo _ ?_)
      simp only [Wl, List.mem_append, List.mem_map, List.mem_filter] at m
      rcases m with ⟨y, ⟨p, -⟩, rfl⟩ | ⟨y, -, rfl⟩
      · have := (of_decide_eq_true (List.all_eq_true.1 w4 y p)).1; dsimp only; omega
      · dsimp only; omega
  · have := List.all_eq_true.1 h4 r m
    simp only [Bool.and_eq_true] at this
    exact (dot_ok D H _ _ this.1.1).trans ((hh _ this.2).trans (sub_ok D H _ _ this.1.2).symm)
  · have := List.all_eq_true.1 h3 i (List.mem_range.2 e)
    rw [Bool.and_eq_true] at this
    rw [E (by omega) this.1, lcv_congr _ fun e m => lo _ (of_decide_eq_true (List.all_eq_true.1 this.2 e m)), R.pub i e]; rfl
/-- the join with the results on OnTab: X = the expanded circuit of the same circuit bytes -/
theorem le_onTab {X : Xp} {n} (l : loads c X n = true) :
    OnTab (table X n) X.NB id (d4 x 0) (wit D H (ext b (parse b) sel Cn cell)) := by
  obtain ⟨a1, a2, a3, a4, a5⟩ := le_sound h g R
  have : wd c 2 = wd c 1 + X.NB := by simp only [loads, Bool.and_eq_true, decide_eq_true_eq] at l; exact l.1.1.2
  exact ⟨a1, fun I e => a2 I (by omega), (loads_iff l _).1 a3, by rw [d4, d4, a4 0, a4 1, a4 2, a4 3] <;> omega, a5⟩
end LayoutChecks
#print axioms LayoutChecks.le_onTab
