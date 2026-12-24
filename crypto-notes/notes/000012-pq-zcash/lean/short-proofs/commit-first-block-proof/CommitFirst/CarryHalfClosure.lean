import CommitFirst.CarryHalfCheck
import CommitFirst.CarryExtension
import CommitFirst.FileWitnessBackward
/-! The carry half, and the whole statement that a witness of the file gives cells meeting the circuit's rows. -/
set_option autoImplicit false
set_option linter.deprecated false
namespace CommitFirst
open TowerField RowChecker CompiledCircuits LayoutChecks Back
variable {b : ByteArray} {d : Dp} {W W' : Nat → K} {e e' : Nat → Bool}
theorem node_congr (h : ∀ j < 17152, bitF b d W j = bitF b d W' j) (c) : nodeF b d W c = nodeF b d W' c := by
  induction c using Nat.strong_induction_on with | _ c ih =>
  rw [nodeF.eq_1 b d W, nodeF.eq_1 b d W']; split; rfl; split; exact h _ (by omega)
  have : ∀ y, (if y < c then nodeF b d W y else false) = if y < c then nodeF b d W' y else false := fun y => by split; exact ih y ‹_›; rfl
  simp only [this]
theorem bit_congr (p : ∀ u, 44 ≤ u → u < 63 → W u = W' u) (q : ∀ i < 10432, wd b (d.o + i) < 10752 → (W (cw (i / 64))).getLsbD (i % 64) = (W' (cw (i / 64))).getLsbD (i % 64)) : ∀ j < 17152, bitF b d W j = bitF b d W' j := fun j l => by
  have vw : ∀ k < 71, 44 ≤ k → 44 ≤ vwd k ∧ vwd k ≠ 63 := by decide +kernel
  unfold bitF; refine congrArg₂ xor (congrArg xr (List.map_congr_left fun i m => ?_)) ?_
  · by_cases c : 6400 + wd b (d.o + i) = j
    · rw [q i (List.mem_range.1 m) (by omega)]
    · simp only [c, decide_false, Bool.false_and]
  · by_cases u : 44 ≤ j / 64 ∧ j / 64 < 71 ∧ vwd (j / 64) < 64
    · have := vw _ u.2.1 u.1; rw [p _ this.1 (by omega)]
    · simp only [decide_eq_false u, Bool.false_and]
theorem sub_ext (a : LayoutChecks.Ad e) (a' : LayoutChecks.Ad e') {S N} (s : S >>> N = 0) (h : ∀ j < N, S.testBit j = true → e (2 ^ j) = e' (2 ^ j)) (m) (p : m &&& S = m) : e m = e' m := by
  rw [← p]
  exact ad_ext (e := fun m => e (m &&& S)) (e' := fun m => e' (m &&& S)) (fun x y => by simp only []; rw [Nat.and_xor_distrib_right, a]) (fun x y => by simp only []; rw [Nat.and_xor_distrib_right, a']) N
    (fun j l => by
      rw [Nat.two_pow_and]; cases s : S.testBit j
      · simp [a.z, a'.z]
      · simpa using h j l s) m (by rw [Nat.shiftRight_eq_div_pow, Nat.div_eq_zero_iff_lt (Nat.two_pow_pos _)] at s; exact p ▸ Nat.and_le_right.trans_lt s)
theorem tri_uniq (a : LayoutChecks.Ad e) (a' : LayoutChecks.Ad e') : ∀ L D, tri L D = true → (∀ q ∈ L, Hd e q.1 ∧ Hd e' q.1) → (∀ m, m &&& D = m → e m = e' m) → ∀ q ∈ L, e (2 ^ q.2) = e' (2 ^ q.2)
  | [], _, _, _, _ => nofun
  | (f, j) :: L, D, h, r, k => by
    simp only [tri, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨h1, h2, h3, -, h5⟩, h⟩ := h
    have s : ∀ m, m &&& (D ||| 2 ^ j) = m → m.testBit j = true → (e m ^^ e (2 ^ j)) = (e' m ^^ e' (2 ^ j)) := fun m p t => by
      rw [← a, ← a']; refine k _ (sub_iff.2 fun i q => ?_)
      have := sub_iff.1 p i
      rw [Nat.testBit_xor, Nat.testBit_two_pow] at q; rw [Nat.testBit_or, Nat.testBit_two_pow] at this
      by_cases c : j = i <;> simp_all
    have z : e (2 ^ j) = e' (2 ^ j) := by
      have := s _ h3 h5; obtain ⟨x, y⟩ := r _ (.head _)
      rw [← x, ← y, k _ h1, k _ h2] at this; simpa using this
    refine List.forall_mem_cons.2 ⟨z, tri_uniq a a' L _ h (fun q m => r q (.tail _ m)) fun m p => ?_⟩
    cases t : m.testBit j
    · refine k _ (sub_iff.2 fun i q => ?_)
      have := sub_iff.1 p i q
      rw [Nat.testBit_or, Nat.testBit_two_pow] at this
      by_cases c : j = i <;> simp_all
    · simpa [z] using s m p t
theorem sd_nil : Sd e #[] := fun _ _ c => by simp at c
theorem fold_state_ok (a : LayoutChecks.Ad e) {n L P} (h : ∀ q ∈ L, Hd e q.1) (p : ∀ x ∈ P, ∀ i < 64, e (LayoutChecks.io x.1 i) = x.2.getLsbD i) : Sd e (propF n L P) := by
  refine foldl_inv _ _ (foldl_inv _ _ (fun j v c => ?_) fun k s x m => s.set ?_) fun k s q m => stepK_ok a s (h q m)
  · rw [Array.getD_eq_getD_getElem?, Array.getElem?_replicate] at c; split at c <;> simp at c
  · simp only [List.mem_flatMap, List.mem_map, List.mem_range] at m
    obtain ⟨y, c, i, l, rfl⟩ := m; exact p y c i l
section
variable (V : Val b d W e) {n : Nat} (h : ∀ k < 4, ∀ p < 11584, dg b d 0 k p ≤ 21248 + n)
include V
theorem val_io {j i} (a1 : 166 ≤ j) (a2 : j < 193) (a3 : i < 64) (a4 : j < 180 ∨ 188 ≤ j) : e (LayoutChecks.io j i) = (W (vwd (j - 122))).getLsbD i := by
  have := V.b (c := 64 * (j - 122) + i + 4097) (by omega) (by omega)
  rw [if_pos (by omega), Nat.add_sub_cancel] at this
  rw [LayoutChecks.io.eq_1, this, bitF_io a1 a2 a3 a4]
theorem val_car (g : carOk b d = true) {i} (l : i < 10432) (p : wd b (d.o + i) < 10752) : e (2 ^ (22784 + wd b (d.o + i))) = (W (cw (i / 64))).getLsbD (i % 64) := by
  simp only [carOk, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at g
  have g := g.1.1.2
  generalize invT _ _ = iv at g
  have := V.b (c := wd b (d.o + i) + 10497) (by omega) (by omega)
  rw [if_neg (by omega), show wd b (d.o + i) + 10497 + 12287 = 22784 + wd b (d.o + i) by omega] at this
  rw [this, bitF, xr_one (i := i) _ fun k u q => by
    rw [decide_eq_false fun z => q (by rw [← g k u (by omega), ← g i l p, show wd b (d.o + k) = wd b (d.o + i) by omega, g i l p])]; rfl,
    decide_eq_true l, decide_eq_true (by omega), decide_eq_false (p := 44 ≤ _ ∧ _) (by omega)]
  simp
include h
theorem val_fm {k p} (q : k < 4) (c : p < 11584) : e (fm b d (masksF b d n) k p) = frm b d W k p := by
  rw [fm, V.x, (masksF_ok V _).2, (masksF_ok V _).2, if_pos (by have := h k q p c; omega), if_pos (by have := h 3 (by omega) p c; omega), frm]
theorem hd_iff {p} (r : isRow p = true) : Hd e (factF b d (masksF b d n) p) ↔ rowF b d W p = false := by
  have c : p < 11584 := (of_decide_eq_true r).1
  rw [factF, if_pos r, rowF, ← val_fm V h (k := 0) (by omega) c, ← val_fm V h (k := 1) (by omega) c, ← val_fm V h (k := 2) (by omega) c]; exact bne_eq_false_iff_eq.symm
end
theorem out_zero {t} (h : ∀ z < 64, rowF b d W (OPF t z) = false) : outF b d W t = 0#64 := BitVec.eq_of_getLsbD_eq fun z l => by rw [outF_bit t l, h z l]; simp
theorem car_ok {B Cn car own P pa} (g : gateF b B.d = true) (c : carOk b B.d = true) (k : cgOk b car own B Cn P pa = true) : Car b B Cn car := fun v0 o1 al => by
  choose Wk w1 w2 using fun I => carry_ex g c (WF B Cn v0 I)
  choose E V using fun W => val_ex b B.d W
  simp only [gateF, cgOk, grOk, Bool.and_eq_true, List.all_eq_true, List.mem_range, List.mem_range'_1, decide_eq_true_eq, Bool.not_eq_true'] at g k
  replace g := g.1
  obtain ⟨⟨k0, ⟨k1, ⟨k2, s1⟩, s2⟩, ⟨⟨k3, d1⟩, d2⟩, k4⟩, k5⟩ := k
  generalize min _ 100000 = n, span 0 4224 + span 22784 10752 = S, span 3456 256 = D, 40000 = N at *
  have hd : ∀ I, ∀ l ⊆ adders, ∀ q ∈ fcs b B.d (masksF b B.d n) l, Hd (E (Wk I)) q.1 := fun I l s => List.forall_mem_map.2 fun p m =>
    have := List.mem_range.1 (List.mem_filter.1 (s m)).1; (hd_iff (V _) g (decide_eq_true (by omega))).2 (w2 I p this)
  let v : Nat → K := fun x => if car x then Wk (own x).1 (own x).2 else v0 x
  have e0 : ∀ x, car x = false → v x = v0 x := fun x p => if_neg (by simp [p])
  refine ⟨v, e0, fun I l => ?_⟩
  have k := k5 I l
  have sd : ∀ r : List (Nat × K) × Kn, r = (P.map fun p => (p, propF 33536 (fcs b B.d (masksF b B.d n) adders) p)).getD (pa I) ([], #[]) → (∀ x ∈ r.1, ∀ i < 64, E (Wk I) (LayoutChecks.io x.1 i) = x.2.getLsbD i) → Sd (E (Wk I)) r.2 := fun r q p => by
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_map] at q
    have hd := hd I _ (List.Subset.refl _)
    generalize fcs .. = L, 33536 = m at q hd
    cases y : P[pa I]? <;> rw [y] at q <;> subst q; exacts [sd_nil, fold_state_ok (V _).x hd p]
  replace sd := sd _ rfl
  generalize Array.getD _ (pa I) _ = r at k sd
  simp only [blkG, wb I l, Bool.and_eq_true, List.all_eq_true, List.mem_range'_1, Bool.not_eq_true'] at k
  obtain ⟨a0, k⟩ := k
  have i0 : ∀ u, 44 ≤ u → u < 63 → WF B Cn v I u = WF B Cn v0 I u := fun u p q => congrArg T.c0 (lcv_congr _ fun x m => e0 _ (a0 u ⟨p, q⟩ x m))
  have U := V (WF B Cn v I)
  generalize E (WF B Cn v I) = e at U
  suffices s : (∀ p < 10752, rowF b B.d (WF B Cn v I) p = false) ∧ (WB B Cn I 57 = [] → ∀ t < 8, outF b B.d (WF B Cn v I) t = 0#64) by
    refine ⟨fun p r => ?_, fun x t q => out_zero fun z y => ?_, fun x => s.2 (x 57 (by omega) (by omega))⟩
    · by_cases u : p < 10752; exact s.1 p u
      have io' : ∀ j i, 188 ≤ j → j < 193 → i < 64 → e (LayoutChecks.io j i) = (zOf (WF B Cn v0 I) 0 j).getLsbD i := fun j i a c d => by
        have := (by decide +kernel : ∀ j < 193, 188 ≤ j → 44 ≤ vwd (j - 122) ∧ vwd (j - 122) < 63) j c a
        rw [val_io U (by omega) c d (.inr a), i0 _ this.1 this.2, zOf, if_neg (by omega)]
      have al := al I l
      generalize zOf _ _ = z at al io'
      have ab := alu_bits al (c := fun i => e (LayoutChecks.io 190 i)) (fun i l => io' _ _ (by omega) (by omega) l)
        (by rw [← io' 191 0 (by omega) (by omega) (by omega)]; exact congrArg (fun x => e (2 ^ x)) rfl)
      have x := Nat.mod_lt p (show 0 < 64 by omega)
      obtain ⟨⟨t1, t2, t3, t4, t5⟩, -⟩ := k1 _ x
      have r' := of_decide_eq_true r
      rw [← hd_iff U g r, ← Nat.div_add_mod p 64, Hd]
      obtain q | q | q | q | q : p / 64 = 172 ∨ p / 64 = 173 ∨ p / 64 = 174 ∨ p / 64 = 175 ∨ p / 64 = 180 := by omega
      all_goals rw [q]
      · rw [t1]; dsimp only; rw [U.x, U.x, U.x, io' 188 _ (by omega) (by omega) x, io' 189 _ (by omega) (by omega) x]; exact ab.2 _ x
      · rw [t2]; dsimp only; rw [io' _ _ (by omega) (by omega) x, io' _ _ (by omega) (by omega) x, io' _ _ (by omega) (by omega) x, al.2.2.2, BitVec.getLsbD_and]
      · rw [t3]; simp [U.z]
      · rw [t4]; simp [U.z]
      · rw [t5]; dsimp only; rw [U.z]; split; exact U.z.symm; split
        · rw [U.x, ab.1, io' _ _ (by omega) (by omega) (by omega)]; exact (Bool.xor_self _).symm
        · rw [io' _ _ (by omega) (by omega) x, al.2.2.1 _ (by omega)]; rfl
    · have c : OPF (4 + t) z < 11584 := by unfold OPF; split <;> omega
      obtain ⟨p, q⟩ := (k1 z y).2 t q
      rw [rowF, ← val_fm U g (k := 0) (by omega) c, ← val_fm U g (k := 2) (by omega) c, p, q, U.z, val_io U (by omega) (by omega) (by omega) (by omega), show vwd _ = 57 from rfl, x]; rfl
  split at k <;> simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at k
  · have z : ∀ u < 247, u < 58 ∨ 128 ≤ u → WF B Cn v I u = 0#64 := fun u p q => by rw [WF, (k u p).resolve_left (by omega)]; rfl
    have bz : ∀ j, j < 4224 ∨ 6400 ≤ j → bitF b B.d (WF B Cn v I) j = false := fun j p => by
      rw [bitF, xr_false _ (List.forall_mem_map.2 fun i m => by
        have := List.mem_range.1 m; rw [z _ (by unfold cw; split <;> omega) (by unfold cw; split <;> omega)]; simp), Bool.false_xor]
      by_cases u : 44 ≤ j / 64 ∧ j / 64 < 71 ∧ vwd (j / 64) < 64
      · have := (by decide +kernel : ∀ k < 66, vwd k < 64 → vwd k < 58) (j / 64) (by omega) u.2.2; rw [z _ (by omega) (.inl this)]; simp
      · simp only [decide_eq_false u, Bool.false_and]
    have ez := sub_ext (e' := fun _ => false) U.x (fun _ _ => rfl) s1 fun j p q => by
      rcases s2 j p q with a | a
      · have := U.b (c := j + 4097) (by omega) (by omega); rw [if_pos (by omega), Nat.add_sub_cancel] at this; exact this.trans (bz _ (.inl a))
      · have := U.b (c := j - 12287) (by omega) (by omega); rw [if_neg (by omega), Nat.sub_add_cancel (by omega)] at this; exact this.trans (bz _ (by omega))
    have rz : ∀ p < 11520, p / 256 ≠ 43 → rowF b B.d (WF B Cn v I) p = false := fun p a q => by
      have := (k2 p a).resolve_left q
      rw [rowF, ← val_fm U g (k := 0) (by omega) (by omega), ← val_fm U g (k := 2) (by omega) (by omega), ez _ this.1, ez _ this.2]; rfl
    exact ⟨fun p a => rz p (by omega) (by omega), fun _ t a => out_zero fun z y => rz _ (by unfold OPF; split <;> omega) (by unfold OPF; split <;> omega)⟩
  refine ⟨fun p a => ?_, fun x => absurd x ‹_›⟩
  have cs : ∀ (u : Nat → K) {l a}, u (1024 * Cn) = 1#64 → RowChecker.norm (l ++ [(1024 * Cn, kT a)]) = [] → (lcv u l).c0 = a := fun u l a p q => by
    rw [nz q, lcv_cons, p, kT_mul, kmul_one, lcv_nil, fadd_zero]; rfl
  have vw : ∀ j < 180, 166 ≤ j → 44 ≤ vwd (j - 122) ∧ vwd (j - 122) < 128 := by decide +kernel
  replace sd := sd fun x m i q => by
    obtain ⟨y, z⟩ := k.1 x m
    rw [val_io (V _) y.1 (by omega) q (.inl y.2), w1 _ _ (vw _ y.2 y.1).1 (vw _ y.2 y.1).2, WF, cs v0 o1 z]
  have := node_congr (bit_congr (b := b) (d := B.d) (fun u p q => (i0 u p q).trans (w1 I u p (by omega)).symm) fun i x y => by
    have k := k.2 (i / 64) (by omega)
    generalize (WB B Cn I (cw (i / 64))).headD _ = c' at k
    rw [← val_car (V (Wk I)) c x y]
    split at k <;> replace k := of_decide_eq_true k
    · next u =>
      rw [WF, k.1, show lcv v [(c'.1, one)] = _ from lcv_var v c'.1, show (kT (v c'.1)).c0 = Wk (own c'.1).1 (own c'.1).2 from if_pos u, k.2.1, ← val_car (V _) c x y]
      obtain q | ⟨q1, q2, q3⟩ := k.2.2; · rw [q]
      obtain ⟨p1, p2⟩ := k4 i (by omega) y
      have := tri_uniq (V (Wk (own c'.1).1)).x (V (Wk I)).x _ _ k3 (fun q m => ⟨hd _ _ List.filter_sublist.subset q m, hd _ _ List.filter_sublist.subset q m⟩) (sub_ext (V _).x (V _).x d1 fun j p q => by
        have := d2 j p q
        have t := (by decide +kernel : ∀ k < 58, 54 ≤ k → vwd (k + 122 - 122) ∈ [52, 53, 54, 55]) (j / 64) (by omega) (by omega)
        have y := vw (j / 64 + 122) (by omega) (by omega)
        rw [show 2 ^ j = LayoutChecks.io (j / 64 + 122) (j % 64) from congrArg (2 ^ ·) (by omega), val_io (V _) (by omega) (by omega) (by omega) (by omega), val_io (V _) (by omega) (by omega) (by omega) (by omega),
          w1 _ _ y.1 y.2, w1 _ _ y.1 y.2, WF, WF, nz (q3 _ t), wb _ q2]) _ (List.mem_map_of_mem p2)
      rwa [show 22785 + (wd b (B.d.o + i) - 1) = 22784 + wd b (B.d.o + i) by omega] at this
    · have := k.2 (i % 64) (Nat.mod_lt _ (by decide))
      rw [Nat.div_add_mod] at this
      rw [WF, cs v ((e0 _ k0).trans o1) k.1, sd _ _ (this y)])
  rw [← w2 I p a]; simp only [rowF, frm, this]
/-- **a witness of file c with id and rank gives cells that meet the circuit's rows on its four public words** -/
theorem le_back {h : Back.Ad} {B Cn c id rk own P pa w y} (g : gateF b B.d = true) (a : carOk b B.d = true) (k : cgOk b h.car own B Cn P pa = true) (l : backOk h id rk b B Cn c = true) (s : Seal c id rk y w) :
    ∃ v, RelF b B Cn v fun j => w (169 + j) := back_ok l g (car_ok g a k) s.one s.bk s.rows ⟨s.id, s.rank, s.m7⟩
end CommitFirst
#print axioms CommitFirst.le_back
