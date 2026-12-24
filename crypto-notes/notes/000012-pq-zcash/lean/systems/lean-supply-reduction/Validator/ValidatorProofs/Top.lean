import Validator.ValidatorProofs.InnerSound
import Validator.ValidatorProofs.ClosingLevel
import Validator.ValidatorProofs.Stage
import Validator.ValidatorProofs.BackIface
import Seal.EntryCertificate
/-! All levels of an entry and the switch; the seal names a table whose calls meet the rows. -/
open Finset Module Polynomial BlockRowFolds
open scoped Classical NNReal
set_option linter.deprecated false
set_option maxRecDepth 100000
namespace ByteValidator.SealLevels
open XP _root_.Seal
theorem head_eq (top : Lv) (l : List (Lv × AdI)) : (l.map fun v => toX v.1).headD (toX top) = toX (low l top) := by cases l <;> rfl
theorem runs_levels {top : Lv} {d} (H : (top.last d).Holds) (g : top.gf = 10 ∧ top.gg = 10) (ft : Fine top) : ∀ l, Seal.Chain top l →
    (∀ v ∈ l, (v.1.inner v.2).Holds ∧ Fine v.1 ∧ 257 * v.1.n * v.1.k < 256 * v.1.a ^ 2) → ∃ (X : Type) (_ : Fintype X) (R : ℕ)
      (κ : X ≃ Fin (2 ^ R) × Fin (low l top).k) (S : Stage F X), (low l top).w ≤ 2 ^ R ∧ Tower B32 F X S ∧
      Runs κ (low l top) (XL.levels (toX top) (l.map fun v => toX v.1)) S
  | [], _, _ => by
    have n32 : top.n ≤ 2 ^ 32 := ft.n.2.trans (by norm_num)
    obtain ⟨a, b, c, e, t, h1, h2, h3, h4⟩ := last_errs card32 F.card (draw top.n) H (lastL top ft) rfl (lastL top ft).hk rfl rfl rfl ZZ_card (Dom top.n)
      (card_Dom n32) (draw_near (Nat.zero_lt_of_lt ft.n.1) n32)
    exact ⟨_, inferInstance, _, lastκ top, _, le_lg _, t, runs_last top ft H.shape.2.2.2.2.2.2.1 (g.1 ▸ h1) h2 (g.2 ▸ h3) h4⟩
  | v :: l, ch, hs => by
    obtain ⟨X, _, R, κ, S, w, t, r⟩ := runs_levels H g ft l ch.2 fun v m => hs v (.tail _ m)
    obtain ⟨Hv, f, near⟩ := hs v (.head _)
    have n32 : v.1.n ≤ 2 ^ 32 := f.n.2.trans (by norm_num)
    obtain ⟨a, b, c, e, q, t', h1, h2, h3, h4⟩ := inner_errs card32 F.card (draw v.1.n) Hv (lvl v.1 f) rfl rfl rfl rfl
      (congrArg (v.1.lm + ·) (if_neg (by have := f.H; omega))) (card_Dom n32) ZZ_card (draw_near (Nat.zero_lt_of_lt f.n.1) n32) x4
      (fun j => THS[j.1]!) (fun j j' => by convert x4_dual j j') (bas v.1 κ) (bas_deg κ) t
    refine ⟨_, inferInstance, 4, innκ v.1, _, ch.1.2.1, t', ?_⟩
    have := runs_inner (h := f) κ h1 h2 h3 h4 ch.1.2.1 (by
      have := ch.1.2.2.2; have := Nat.mul_le_mul_right (low l top).k w; rw [Nat.mul_comm, nw]; omega) near r
    rw [← head_eq] at this
    exact this
def toE (E : Ent) : XE := ⟨E.J, E.P, E.g, E.ins.map fun v => toX v.1, toX E.top⟩
theorem xents_eq : xents = ents.map toE := by decide +kernel
instance (v : Lv) : Decidable (Fine v) := decidable_of_iff ((2 ≤ v.w ∧ v.w ≤ 64) ∧ 2 ≤ v.H ∧ 2 ≤ v.lm ∧ v.k < v.n ∧ v.n ≤ 2 ^ 26)
  ⟨fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩, fun h => ⟨h.1, h.2, h.3, h.4⟩⟩
theorem ents_fine : ∀ E ∈ ents, Fine E.top ∧ Fine E.lv0 ∧ ∀ v ∈ E.ins, Fine v.1 ∧ 257 * v.1.n * v.1.k < 256 * v.1.a ^ 2 := by decide +kernel
variable (E : Ent)
/-- Row, coefficient and bit of the table that hold bit n of site s. -/
def cel (s n : ℕ) : ℕ := 200 * (s / 16 / (E.lv0.k / 2 ^ E.g)) + n / 8
def rho (s n : ℕ) : ℕ := cel E s n / 2 ^ E.g
def ion (s n : ℕ) : ℕ := 2 ^ E.g * (s / 16 % (E.lv0.k / 2 ^ E.g)) + cel E s n % 2 ^ E.g
def jno (s n : ℕ) : Fin 128 := ⟨8 * (s % 16) + n % 8, by omega⟩
variable {E}
theorem place_lt (h : E.Shape) {s n} (hs : s < E.J) (hn : n < 1600) : rho E s n < E.lv0.w ∧ ion E s n < E.lv0.k := by
  obtain ⟨⟨j, -⟩, ⟨a, -, b, c⟩, -⟩ := h
  obtain ⟨p, e⟩ : 2 ^ E.g ∣ E.lv0.k := (pow_dvd_pow 2 b).mul_right _
  have G := Nat.two_pow_pos E.g
  rw [e, Nat.mul_left_comm, Nat.mul_comm] at c
  have c := Nat.le_of_mul_le_mul_left c G
  have l : s / 16 < p * E.P := by rw [Nat.mul_comm]; omega
  have := Nat.div_lt_of_lt_mul l
  have := Nat.mul_le_mul_left (2 ^ E.g) (Nat.succ_le_of_lt (Nat.mod_lt (s / 16) (Nat.pos_of_mul_pos_right (Nat.zero_lt_of_lt l))))
  have := Nat.mod_lt (200 * (s / 16 / p) + n / 8) G
  rw [rho, ion, cel, e, Nat.mul_div_cancel_left _ G, Nat.div_lt_iff_lt_mul G]
  rw [Nat.mul_succ] at *
  omega
variable {X : Type} [Fintype X] {R : ℕ} (κ : X ≃ Fin (2 ^ R) × Fin E.lv0.k)
noncomputable def wsite (φ : X → F) (s : ℕ) (n : KN) : F2 :=
  if s < E.J then tfB.repr (tabN κ φ (rho E s (eno n)) (ion E s (eno n))) (jno s (eno n)) else 0
noncomputable def inp (φ : X → F) (s : ℕ) : St := bitsE.symm (kp.In 3 (wsite κ φ s))
noncomputable def dg (φ : Dual F M2) (n : ℕ) : F := if h : n < 1600 then wts (φ ∘ₗ (eL + eR)) (enE.symm ⟨n, h⟩) else 0
theorem dg_eno (φ m) : dg φ (eno m) = wts (φ ∘ₗ (eL + eR)) m := (dif_pos (eno_lt m)).trans (congrArg _ (enE.symm_apply_apply m))
noncomputable def psi (W : ℕ × ℕ → F) (j : Fin 128) (x : X) : F := ∑ z ∈ range E.J ×ˢ range 1600,
  if ((κ x).1 = rho E z.1 z.2 ∧ (κ x).2 = ion E z.1 z.2) ∧ j = jno z.1 z.2 then W z else 0
variable (h : E.Shape) (w : E.lv0.w ≤ 2 ^ R)
include h w
theorem collapse (f : F →+* F) (W) (G : Fin 128 → ℕ → ℕ → F) : ∑ j, ∑ x, f (psi κ W j x) * G j (κ x).1 (κ x).2 =
    ∑ s ∈ range E.J, ∑ n ∈ range 1600, f (W (s, n)) * G (jno s n) (rho E s n) (ion E s n) := by
  rw [← Fintype.sum_prod_type', ← sum_product']
  simp only [psi, map_sum, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun z m => ?_
  have p := place_lt h (mem_range.1 (mem_product.1 m).1) (mem_range.1 (mem_product.1 m).2)
  rw [sum_eq_single (jno z.1 z.2, κ.symm (⟨_, p.1.trans_le w⟩, ⟨_, p.2⟩)) (fun y _ n => by
    rw [if_neg fun u => n (Prod.ext u.2 (κ.eq_symm_apply.2 (Prod.ext (Fin.ext u.1.1) (Fin.ext u.1.2)))), map_zero, zero_mul]) (by simp)]
  simp
omit h w in
noncomputable def wgt (s : (Fin (lg E.J) → F) × Dual F M2) (z : ℕ × ℕ) : F := eqN ((Array.ofFn s.1)[·]!) (lg E.J) z.1 * dg s.2 z.2
theorem psi_eq (s : (Fin (lg E.J) → F) × Dual F M2) (φ : X → F) : ∑ j, ∑ x, psi κ (wgt s) j x * algebraMap F2 F (tfB.repr (φ x) j) =
    s.2 (mle (fun c => Seal.up F (Sum.elim (wsite κ φ (Nat.ofBits c)) (wsite κ φ (Nat.ofBits c)))) s.1) := by
  have := collapse κ h w (.id F) (wgt s) fun j r I => algebraMap F2 F (tfB.repr (tabN κ φ r I) j)
  simp only [tabN_κ, RingHom.id_apply] at this
  have u : ∀ a : KN → F2, s.2 (Seal.up F (Sum.elim a a)) = ip (wts (s.2 ∘ₗ (eL + eR))) (Seal.up F a) := fun a =>
    (congrArg s.2 (Eq.trans (by ext (n | n) <;> rfl) (elim_eq (Seal.up F a) (Seal.up F a)))).trans (wts_ip (s.2 ∘ₗ (eL + eR)) _).symm
  simp only [this, mle, map_sum, map_smul, u, eqw_A s.1, smul_eq_mul]
  refine Eq.trans ?_ (sum_ofBits _ fun c => eqN _ _ c * ip _ (Seal.up F (wsite κ φ c))).symm
  refine Eq.trans (sum_congr rfl fun c m => ?_) (sum_subset (range_subset_range.2 (le_lg _)) fun c _ n => ?_)
  · rw [sum_vec, ip, mul_sum]
    exact sum_congr rfl fun n _ => by rw [wgt, dg_eno, Seal.up, wsite, if_pos (mem_range.1 m), mul_assoc]
  · rw [show wsite κ φ c = 0 from funext fun _ => if_neg (by simpa using n), up_zero, ip_zero, mul_zero]
omit h w in
/-- The rest of the protocol, after the front. -/
noncomputable def rest (o : Prop × ((Fin (lg E.J) → F) × Dual F M2) × F) : PolyMultLevels.Proto (Prop × Dual F (X → F) × F) :=
  (Seal.tower LA' LB' 4 o.2.1 o.2.2).bind fun t => (BlockRowFolds.switch 7 (Fintype.card F2) (firstW (Fintype.card F2) (finrank F2 F) (fun j : Fin 128 => DB[j.1]!)
    (psi κ (wgt t.1))) (t.2 - t.1.2 (eL (Seal.up F (kp.RC 3))))).bind fun c => .done (o.1, c)
theorem rest_sound (φ : X → F) (o) (x : o.1 → o.2.2 ≠ o.2.1.2 (mle (fun c => Seal.up F (ioB (inp κ φ (Nat.ofBits c)))) o.2.1.1)) :
    (rest κ o).RBR fun c => c.1 → c.2.1 φ ≠ c.2.2 := by
  refine (PolyMultLevels.Proto.rbr_bind _ _).2 ?_
  by_cases p : o.1
  swap
  · exact PolyMultLevels.Proto.rbr_of_forall (fun _ => (PolyMultLevels.Proto.rbr_bind _ _).2 (PolyMultLevels.Proto.rbr_of_forall (fun _ y => absurd y p) _)) _
  refine ((red_tower LA' LB' (fun c => eL (Seal.up F (kp.RC 3)) + Seal.up F (Sum.elim (wsite κ φ (Nat.ofBits c)) (wsite κ φ (Nat.ofBits c)))) 4 o.2.1).1 _ ?_).mono
    fun t y => (PolyMultLevels.Proto.rbr_bind _ _).2 ((BlockRowProofs.switch_sound (m := 7) rankF _ _ φ fun e => y ?_).mono fun _ y _ => y)
  · simpa only [gates', ioB, bits_perm, inp, show ∀ u, bits (bitsE.symm u) = u from bitsE.apply_symm_apply] using x p
  have := BlockRowProofs.switch_identity tfB (fun j => DB[j.1]!) (fun j j' => by convert tfB_dual j j') (psi κ (wgt t.1)) fun j x => tfB.repr (φ x) j
  simp only [tfB.sum_repr] at this
  rw [psi_eq κ h w, show tot _ (finrank F2 F) = tot _ (2 ^ 7) by rw [rankF]; rfl, ← e] at this
  have one : ∑ c, PolyMultLevels.eqw t.1.1 c = 1 := by
    simp only [eqw_A t.1.1]; exact (sum_ofBits _ _).trans ((sum_ten _ _ _).trans (by simp))
  rw [mle] at this
  simp only [mle, smul_add, sum_add_distrib, ← sum_smul, one, one_smul, map_add, this, add_sub_cancel]
theorem sim_first (a : Front) (o) (r : o.1 ∧ a.Is o.2) : Sim (first (toE E) a) (rest κ o) (CR κ E.lv0.lm) := by
  rw [first, show (toE E).ins.headD (toE E).top = toX E.lv0 from head_eq _ _]
  refine (sim_tower 4 a _ _ (.of r.2)).bind ?_
  rintro a t ⟨h1, h2, h3⟩
  refine (sim_switch 7 1 _ _ _ _ (ZMod.card 2) ?_).bind fun s c e => .pure ⟨r.1, e.1, fun eY y g => ?_⟩
  · rw [h3, h1, CharTwo.sub_eq_add, urc_eq]
    exact congrArg _ (add_eq_left.2 (ip_zero _)).symm
  refine Eq.trans ?_ (ev1_eq h.1.1 (by have := h.1.2.1; omega : 0 < E.J) h.2.1.2.2.1 h.2.1.2.2.2 _ _ _ _ _ _ (tab_size _ _)).symm
  show c.1 _ = _
  rw [e.2, firstW_sum, rankF, ZMod.card]
  refine sum_congr rfl fun i _ => congrArg _ ?_
  have := collapse κ h w (iterateFrobenius F 2 (128 - i)) (wgt t.1) fun j r I => DB[j.1]! * cellT E.lv0.lm eY y g r I
  rw [sum_comm] at this
  refine (sum_congr rfl fun x _ => ?_).trans (this.trans (sum_congr rfl fun s _ => sum_congr rfl fun n m => ?_))
  · rw [sum_mul]; exact sum_congr rfl fun j _ => by rw [iterateFrobenius_def]; ring
  · obtain ⟨n, rfl⟩ : ∃ m, eno m = n := ⟨enE.symm ⟨n, mem_range.1 m⟩, congrArg Fin.val (enE.apply_symm_apply _)⟩
    have u : wts (t.1.2 ∘ₗ (eL + eR)) = vec a.UF + vec a.UB := wts_of fun x => (congrArg t.1.2 (elim_eq x x).symm).trans ((h3 _).trans (by
      simp only [ip, Pi.add_apply, add_mul, sum_add_distrib]; rfl))
    rw [iterateFrobenius_def, wgt, dg_eno, u, ← h2, tab_get _ (eno_lt n), mul_left_comm, ← mul_assoc]
    rfl
omit h w
noncomputable def tfi (x : F) : ℕ := ((Equiv.ofBijective tf tf_bij).symm x).toNat
theorem sp_tfi (x : F) : sp TF.toList (tfi x) = x := by
  rw [sp_tf, tfi, ← linMap_span]; exact (Equiv.ofBijective tf tf_bij).apply_symm_apply x
theorem tfi_bit (x : F) (j : Fin 128) : b2 ((tfi x).testBit j) = tfB.repr x j := by
  rw [tfi, F.bit_toNat, ← tfB_repr]; exact congrArg (tfB.repr · j) ((Equiv.ofBijective tf tf_bij).apply_symm_apply x)
theorem word_sp {Y} (M : Mods Y) (z : Seal) (u r) : z.word (mkV M) u r = word z.w u r := by
  refine (sp_tf _).trans (Eq.trans ?_ (linMap_span _ _).symm)
  rw [F.toNat_ofNat, Nat.mod_eq_of_lt ((val_lt _).trans_eq (by simp))]
end ByteValidator.SealLevels
namespace ByteValidator
open XP SealLevels _root_.Seal
/-- **BACK.** -/
theorem back_safe : Back := by
  intro Y M hp sites front Rows hf
  unfold back
  split
  · trivial
  rename_i E' e
  have ls := List.find?_some e
  obtain ⟨E, m, rfl⟩ := List.mem_map.1 (xents_eq ▸ List.mem_of_find?_eq_some e)
  have ls : sites ≤ E.J := of_decide_eq_true ls
  have H := ents_hold E m
  obtain ⟨ft, f0, fi⟩ := ents_fine E m
  obtain ⟨X, _, R, κ, S, w, t, r⟩ := runs_levels H.last ⟨H.shape.2.2.1.1, H.shape.2.2.1.2.1⟩ ft E.ins H.shape.2.2.2 fun v m => ⟨H.inner v m, fi v m⟩
  obtain ⟨π, s, hπ⟩ := hf (lg E.J) ((Nat.pow_lt_pow_iff_right one_lt_two).1 (H.shape.1.2.1.trans_le (le_lg _) : 2 ^ 7 < _)) (ls.trans (le_lg _))
  refine (safe_bind _ _ _).2 ((r [] _ _ (fun U => s.bind (sim_first κ H.shape w) _) _ (BlockRowProofs.tower_sound t _ (fun φ => Rows (inp κ φ)) fun φ n =>
    (PolyMultLevels.Proto.rbr_bind _ _).2 ((hπ _ n).mono (rest_sound κ H.shape w φ)))).mono ?_)
  rintro a _ ⟨o, ⟨U, ⟨Us, rfl⟩, o1, nm⟩, g⟩
  obtain ⟨φ, o2, g⟩ := g o1
  rw [show (toE E).ins.headD (toE E).top = toX E.lv0 from head_eq _ _]
  have k32 : E.lv0.k ≤ 2 ^ 32 := f0.n.1.le.trans (f0.n.2.trans (by norm_num))
  have pe : ∀ r, poly TF.toList E.lv0.k (fun I => tfi (tabN κ φ r I)) = nv E.lv0.k (tabN κ φ r) := fun r => by simp only [poly_eq _ k32, sp_tfi, nv]
  have so : ∀ q ∈ range E.lv0.n, sp (mkV M).om q = om q := fun q m => sp_om ((mem_range.1 m).trans_le f0.n.2)
  refine ⟨_, g, fun c l => ⟨f0.n.2, f0.w.2, fun r I => tfi (tabN κ φ r I), ?_,
    c / 16, by have := H.shape.1.2.2; omega, c % 16, by omega, fun n ln => ?_⟩⟩
  · rcases nm φ o2 with x | x
    · refine .inl (x.trans_le (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (card_le_card fun q m => ?_) _)))
      simp only [mem_filter] at m ⊢
      refine ⟨m.1, fun r lt => ?_⟩
      rw [word_sp, so q m.1]
      exact (congrArg _ (pe r)).trans (m.2 r lt)
    refine .inr fun r lt => ?_
    obtain ⟨b, D, P, x1, x2, x3, x4, x5, x6⟩ := x r lt
    have ps : ∀ q u, (mkV M).pass ⟨[], (toX E.lv0).N, (toX E.lv0).w, (toX E.lv0).lm, (toX E.lv0).H, (toE E).g, a.toList⟩ q u =
        passA E.lv0.w E.lv0.lm E.lv0.H a q u := fun q u => congrFun (congrFun (congrFun hp _) q) u
    simp only [ps]
    refine ⟨b, D, P, x1, x2, x3, x4, fun q m => ?_, (pe r).trans (x6.trans ?_)⟩
    · dsimp only
      rw [word_sp, so q (mem_filter.1 m).1]; exact x5 q m
    · exact congrArg (P / D % · ^ E.lv0.H) (nov_eq (lt_of_le_of_lt (Nat.le_mul_of_pos_right _ (by have := f0.H; omega : 0 < E.lv0.H))
        (f0.n.1.trans_le (f0.n.2.trans (by norm_num))))).symm
  · have p := place_lt H.shape (l.trans_le ls) ln
    refine ⟨p.1, p.2, b2_inj (Eq.trans ?_ (tfi_bit _ (jno c n)).symm)⟩
    obtain ⟨n, rfl⟩ : ∃ m, eno m = n := ⟨enE.symm ⟨n, ln⟩, congrArg Fin.val (enE.apply_symm_apply _)⟩
    have := mid_In (bitsE.symm (wsite κ φ c)) 3
    rw [← bitsE_apply, Equiv.apply_symm_apply] at this
    unfold inp
    rw [this, St.bit, show eno n / 64 = lno n by unfold eno; omega, show eno n % 64 = n.2.2 by unfold eno; omega]
    exact (congrFun (bitsE.apply_symm_apply _) n).trans (if_pos (l.trans_le ls))
end ByteValidator
#print axioms ByteValidator.back_safe
