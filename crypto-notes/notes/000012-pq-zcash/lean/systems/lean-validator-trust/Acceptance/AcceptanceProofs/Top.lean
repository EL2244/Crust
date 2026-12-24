import Acceptance.AcceptanceProofs.InnerLevel
import Acceptance.AcceptanceProofs.BackInterface
import Acceptance.AcceptanceProofs.Frame
import Validator.ValidatorProofs.Top
/-! The fourth and fifth steps accept; the closer. -/
open Finset Module Polynomial BlockRowFolds
open scoped Classical NNReal
set_option linter.deprecated false
set_option maxRecDepth 100000
namespace ByteValidator.SealLevels
open XP _root_.Seal
theorem levels_done {top : Lv} (ft : Fine top) (s : Small top) (s' : top.gg ≤ 24 ∧ top.np + 2 ^ top.lm < 1022 ∧ top.k ≤ 8192 ∧ top.t ≤ 20) : ∀ l, Seal.Chain top l →
    (∀ v ∈ l, Fine v.1 ∧ Small v.1) → ∃ (X : Type) (_ : Fintype X) (R : ℕ) (κ : X ≃ Fin (2 ^ R) × Fin (low l top).k), (low l top).w ≤ 2 ^ R ∧
      RunsC (low l top) κ (XL.levels (toX top) (l.map fun v => toX v.1)) (7000 * (l.length + 1))
  | [], _, _ => ⟨_, inferInstance, _, lastκ top, le_lg _, last_done top ft s s'⟩
  | v :: l, ch, hs => by
    obtain ⟨X, _, R, κ, w, r⟩ := levels_done ft s s' l ch.2 fun v m => hs v (.tail _ m)
    have := inner_done κ (hs v (.head _)).2 ch.1.2.1 w ch.1.2.2.2 (hs v (.head _)).1 r
    rw [← head_eq] at this
    exact ⟨_, inferInstance, 4, innκ v.1, ch.1.2.1, this⟩
instance (v : Lv) : Decidable (Small v) := decidable_of_iff ((v.gf ≤ 24 ∧ v.gz ≤ 24 ∧ v.gq ≤ 24) ∧ 2 * v.np < 1022 ∧ v.t ≤ 50 ∧ v.t3 ≤ 20 ∧ v.lm ≤ 20 ∧ v.H ≤ 256)
  ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.1, h.2⟩⟩
theorem ents_small : ∀ E ∈ ents, Small E.top ∧ (E.top.gg ≤ 24 ∧ E.top.np + 2 ^ E.top.lm < 1022 ∧ E.top.k ≤ 8192 ∧ E.top.t ≤ 20) ∧ (E.ins.length ≤ 2 ∧ Fine E.lv0) ∧
    ∀ v ∈ E.ins, Small v.1 := by decide +kernel
theorem ents_top : ∃ E ∈ xents, E.J = 2 ^ 21 := by decide +kernel
section
variable {v : Lv} (f : Fine v) {S : Finset ℕ} {T u : ℕ → F} {p : F[X]} (s : ∀ q ∈ S, q < v.n ∧ u q = (nv v.k T).eval (om q))
include f s
theorem pts_ok : Set.InjOn (sp (CB.toList.take 26)) S ∧ ∀ q ∈ S, u q = (nv v.k T).eval (sp (CB.toList.take 26) q) :=
  have so := fun q m => sp_om ((s q m).1.trans_le f.n.2)
  ⟨fun p a q b e => om_inj (by have := s p a; have := f.n; omega) (by have := s q b; have := f.n; omega) ((so p a).symm.trans (e.trans (so q b))),
    fun q m => so q m ▸ (s q m).2⟩
theorem frac_hon (c : Frac (v.k - 1) S (sp (CB.toList.take 26)) u (nov (2 ^ v.lm) ^ v.H) p) : p = nv v.k T := by
  have ⟨b, _, _, _, _, _, l, _⟩ := c
  have := f.k
  have := f.n
  refine c.uniq (pts_ok f s).1 ⟨0, 1, nv v.k T, one_ne_zero, natDegree_one.le, natDegree_le_of_degree_le (Order.le_of_lt_succ ((nv_deg _ _).trans_eq ?_)),
    by omega, fun q m => by rw [eval_one, one_mul]; exact (pts_ok f s).2 q m, ?_⟩
  · exact (congrArg Nat.cast (by show _ = v.k - 1 + 1; omega)).trans rfl
  · have o : 2 ^ v.lm < 2 ^ 32 := lt_of_le_of_lt (Nat.le_mul_of_pos_right _ (by have := f.H; omega : 0 < v.H)) (by show v.k < _; omega)
    rw [EuclideanDomain.div_one, eq_comm, nov_eq o, mod_eq_self_iff (((Xp_monic _).1.map _).pow _).ne_zero, degree_pow, Xp_deg]
    exact (nv_deg _ _).trans_eq (by simp [Lv.k, mul_comm])
omit s in
theorem bit_hon {ψ} (e : poly TF.toList v.k ψ = nv v.k T) {I} (l : I < v.k) (j : Fin 128) : b2 ((ψ I).testBit j) = tfB.repr (T I) j :=
  (congrArg _ (span_bit tf_li ((sp_tf _).symm.trans ((poly_cf _ (by have := f.n; omega) _ l).symm.trans ((congrArg _ e).trans ((cf_sum _ _ _).trans
    ((if_pos l).trans ((sp_tfi _).symm.trans (sp_tf _))))))) j.2)).trans (tfi_bit _ j)
end
theorem bit_eno (a : St) (m) : b2 (a.bit (eno m)) = bits a m := by
  rw [St.bit, show eno m / 64 = lno m by unfold eno; omega, show eno m % 64 = m.2.2 by unfold eno; omega]; rfl
variable {E : Ent} {X : Type} [Fintype X] {R : ℕ} (κ : X ≃ Fin (2 ^ R) × Fin E.lv0.k) (h : E.Shape) (w : E.lv0.w ≤ 2 ^ R)
include h w
theorem rest_done (φ : X → F) (o) (x : o.2.2 = o.2.1.2 (mle (fun c => Seal.up F (ioB (inp κ φ (Nat.ofBits c)))) o.2.1.1)) :
    (rest κ o).Complete fun c => c.2.1 φ = c.2.2 := by
  have k := (red_tower LA' LB' (fun c => eL (Seal.up F (kp.RC 3)) + Seal.up F (Sum.elim (wsite κ φ (Nat.ofBits c)) (wsite κ φ (Nat.ofBits c)))) 4 o.2.1).2
  simp only [ioB, bits_perm, inp, show ∀ u, bits (bitsE.symm u) = u from bitsE.apply_symm_apply] at x
  simp only [gates', ← x] at k
  refine (PolyMultLevels.Proto.complete_bind _ _).2 (k.mono fun t y => (PolyMultLevels.Proto.complete_bind _ _).2 ?_)
  have := BlockRowProofs.switch_identity tfB (fun j => DB[j.1]!) (fun j j' => by convert tfB_dual j j') (psi κ (wgt t.1)) fun j x => tfB.repr (φ x) j
  simp only [tfB.sum_repr] at this
  rw [psi_eq κ h w, show BlockRowFolds.tot _ (finrank F2 F) = BlockRowFolds.tot _ (2 ^ 7) by rw [rankF]; rfl, mle] at this
  have one : ∑ c, PolyMultLevels.eqw t.1.1 c = 1 := by
    simp only [eqw_A t.1.1]; exact (sum_ofBits _ _).trans ((sum_ten _ _ _).trans (by simp))
  simp only [mle, smul_add, sum_add_distrib, ← sum_smul, one, one_smul, map_add, this] at y
  rw [y, add_sub_cancel_left]
  exact BlockRowProofs.switch_complete (m := 7) rankF _ φ
theorem cs_first (a : Front) (o) (r : o.1 ∧ a.Is o.2) : Cs (first (toE E) a) (4 * (36 * lg E.J + 364) + (17 * 7 + 0)) (rest κ o) (CR κ E.lv0.lm) := by
  rw [first, show (toE E).ins.headD (toE E).top = toX E.lv0 from head_eq _ _]
  refine (cs_tower 4 a _ _ (.of r.2)).bind ?_
  rintro a t ⟨h1, h2, h3⟩
  refine (cs_switch 7 1 _ _ _ _ (ZMod.card 2) ?_).bind fun s c e => .pure ⟨r.1, e.1, fun eY y g => ?_⟩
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
omit [Fintype X] in
theorem table_ex (In : ℕ → St) (p : ∀ s, E.J ≤ s → In s = padIn) : ∃ φ : X → F, (∀ y, E.lv0.w ≤ (κ y).1 → φ y = 0) ∧ inp κ φ = In ∧ ∀ s n, rho E s (eno n) < E.lv0.w ∧
    ion E s (eno n) < E.lv0.k → tfB.repr (tabN κ φ (rho E s (eno n)) (ion E s (eno n))) (jno s (eno n)) = bits (mid (In s) 3) n := by
  let B : ℕ → ℕ → F2 := fun s n => if l : n < 1600 then bits (mid (In s) 3) (enE.symm ⟨n, l⟩) else 0
  let T : ℕ → ℕ → F := fun r I => if r < E.lv0.w then ∑ j : Fin 128, B (16 * (E.lv0.k / 2 ^ E.g * ((2 ^ E.g * r + I % 2 ^ E.g) / 200) + I / 2 ^ E.g) + j / 8)
    (8 * ((2 ^ E.g * r + I % 2 ^ E.g) % 200) + j % 8) • tfB j else 0
  refine ⟨fun y => T (κ y).1 (κ y).2, fun y u => if_neg u.not_gt, (and_iff_right_of_imp fun k => funext fun s => ?_).2 fun s n q => ?_⟩
  · by_cases l : s < E.J
    · exact (Equiv.symm_apply_eq _).2 ((congrArg _ (funext fun n => (if_pos l).trans (k s n (place_lt h l (eno_lt n))))).trans (In_mid _ _))
    · rw [p s (not_lt.1 l), inp, show wsite κ _ s = 0 from funext fun _ => if_neg l]; rfl
  have u := eno_lt n
  have g := Nat.mod_lt (cel E s (eno n)) (Nat.two_pow_pos E.g)
  rw [tabN, dif_pos ⟨q.1.trans_le w, q.2⟩, Equiv.apply_symm_apply]
  simp only [T, if_pos q.1, Basis.repr_sum_self]
  rw [ion, mod_of g, div_of g, rho, Nat.div_add_mod, cel, div_of (by omega), mod_of (by omega), Nat.div_add_mod,
    show 16 * (s / 16) + (jno s (eno n)).1 / 8 = s by simp only [jno]; omega, show 8 * (eno n / 8) + (jno s (eno n)).1 % 8 = eno n by simp only [jno]; omega]
  exact (dif_pos u).trans (congrArg _ (enE.symm_apply_apply n))
omit [Fintype X] w in
/-- Honest columns name the honest table alone. -/
theorem holds_in (f : Fine E.lv0) {φ : X → F} {In : ℕ → St} (p : ∀ s, E.J ≤ s → In s = padIn) (k : ∀ s n, rho E s (eno n) < E.lv0.w ∧ ion E s (eno n) < E.lv0.k →
    tfB.repr (tabN κ φ (rho E s (eno n)) (ion E s (eno n))) (jno s (eno n)) = bits (mid (In s) 3) n) {t} (ht : Hon E.lv0 κ φ t) {V : Validator}
    (v1 : V.tf = TF.toList) (v2 : V.om = CB.toList.take 26) {rs ts cx a} {U : ℕ → ℕ → Str} (u : ∀ q < E.lv0.n, U 0 q = t.at q)
    (x : Seal.Holds V ⟨⟨E.lv0.n, E.lv0.w, E.lv0.lm, E.lv0.H, cx⟩ :: ts, rs, E.g⟩ U a) : ∃ i, a = mid (In i) 3 := by
  obtain ⟨-, ψ, ⟨-, -, b, _, -, c⟩, _, ⟨⟩, y, -, z, lz, e⟩ := x
  have pe : ∀ r < E.lv0.w, poly TF.toList E.lv0.k (fun I => ψ (E.lv0.k * r + I)) = nv E.lv0.k (tabN κ φ r) := fun r l => by
    have c := c r l
    rw [v2] at c
    refine v1 ▸ frac_hon (c := c) f fun q m => ⟨mem_range.1 (mem_filter.1 m).1, ?_⟩
    rw [← ht.2 q r l, ← u q (mem_range.1 (mem_filter.1 m).1), Tree.word, v1]
    refine (sp_tf _).trans (Eq.trans ?_ (linMap_span _ _).symm)
    rw [F.toNat_ofNat, Nat.mod_eq_of_lt ((val_lt _).trans_eq (by simp))]
  refine ⟨16 * y + z, bits_inj (funext fun m => ?_)⟩
  have e3 : a.bit (eno m) = (ψ (E.lv0.k * rho E (16 * y + z) (eno m) + ion E (16 * y + z) (eno m))).testBit (jno (16 * y + z) (eno m)) := by
    simp only [rho, ion, cel, jno, div_of lz, mod_of lz]; exact e _ (eno_lt m)
  generalize 16 * y + z = s at e3
  rw [← bit_eno, e3]
  by_cases l : rho E s (eno m) < E.lv0.w
  · have i : ion E s (eno m) < E.lv0.k := by
      obtain ⟨n, e⟩ : 2 ^ E.g ∣ E.lv0.k := (pow_dvd_pow 2 h.2.1.2.2.1).mul_right _
      have := Nat.mul_le_mul_left (2 ^ E.g) (Nat.succ_le_of_lt (Nat.mod_lt (s / 16) (Nat.pos_of_mul_pos_left (e ▸ f.k.trans_lt' two_pos : 0 < 2 ^ E.g * n))))
      have := Nat.mod_lt (cel E s (eno m)) (Nat.two_pow_pos E.g)
      rw [ion, e, Nat.mul_div_cancel_left _ (Nat.two_pow_pos _)]
      rw [Nat.mul_succ] at *
      omega
    exact (bit_hon f (pe _ l) i _).trans (k s m ⟨l, i⟩)
  · have := (b (E.lv0.k * rho E s (eno m) + ion E s (eno m))).trans_eq (if_neg ((Nat.mul_le_mul_left _ (not_lt.1 l)).trans (Nat.le_add_right _ _)).not_gt)
    rw [Nat.lt_one_iff.1 this, Nat.zero_testBit, p s (not_lt.1 fun j => l (place_lt h j (eno_lt m)).1),
      (kp.In 3).injective ((In_mid padIn 3).trans (bitsE.apply_symm_apply _))]
    rfl
end ByteValidator.SealLevels
namespace ByteValidator
open XP SealLevels _root_.Seal
/-- Only the states of the calls In are read from the first tree. -/
def Only (In : ℕ → St) (z : ByteValidator.Seal) (Us : List Tr) : Prop := ∃ t Os y ts, (Us = t :: Os ∧ z.trees = y :: ts ∧ ts.length = Os.length ∧ t.N = y.n ∧ t.nb = 16 * y.w) ∧
  ∀ V : Validator, V.tf = TF.toList → V.om = CB.toList.take 26 → ∀ rs (U : ℕ → ℕ → Str) a, (∀ q < y.n, U 0 q = t.at q) → Seal.Holds V {z with roots := rs} U a → ∃ i, a = mid (In i) 3
theorem back_full {sites front In} (l : sites ≤ 2 ^ 21) (p : ∀ s, sites ≤ s → In s = padIn) (hf : FrontC sites front In) :
    (back sites front).Comp (fun z Us σ _ => σ = 0 ∧ Only In z Us) [] 1 65535 := by
  unfold back
  split
  · rename_i e
    obtain ⟨E, m, u⟩ := ents_top
    exact absurd (decide_eq_true (l.trans u.ge)) (List.find?_eq_none.1 e E m)
  rename_i E' e
  have ls := List.find?_some e
  obtain ⟨E, m, rfl⟩ := List.mem_map.1 (xents_eq ▸ List.mem_of_find?_eq_some e)
  have ls : sites ≤ E.J := of_decide_eq_true ls
  have H := (ents_hold E m).shape
  obtain ⟨ft, -, fi⟩ := ents_fine E m
  obtain ⟨s1, s2, ⟨s3, f0⟩, s4⟩ := ents_small E m
  obtain ⟨X, _, R, κ, w, r⟩ := levels_done ft s1 s2 E.ins H.2.2.2 fun v m => ⟨fi v m, s4 v m⟩
  obtain ⟨φ, z, rfl, k⟩ := table_ex κ H w In fun s u => p s (ls.trans u)
  have j : lg E.J ≤ 21 := lg_le' H.1.2.2
  exact (comp_bind _ _ _ _ _).2 (r [] _ φ _ 1 (fun l => Only (inp κ φ) ⟨l, [], E.g⟩) (fun t Os _ ts x u => ⟨t, Os, _, ts, ⟨rfl, rfl, u, x.1⟩,
    fun _ v1 v2 _ _ _ => holds_in κ H f0 (fun s u => p s (ls.trans u)) k x v1 v2⟩) z
    (fun t => (hf (lg E.J) ((Nat.pow_lt_pow_iff_right one_lt_two).1 (H.1.2.1.trans_le (le_lg _) : 2 ^ 7 < _)) j (ls.trans (le_lg _))).bind
    (fun a ⟨o, x, y⟩ => cs_first κ H w a (True, o) ⟨trivial, x⟩ _ (rest_done κ H w φ _ y)) _) le_rfl _ _ (by omega) fun _ _ _ x => ⟨rfl, x⟩)
/-- **BACK, honest side.** -/
theorem back_comp : BackC := fun _ _ _ l p f => (back_full l p f).mono fun _ _ _ _ => .imp_right fun ⟨_, _, _, _, e, _⟩ => e.1 ▸ nofun
/-- The seal is taken; on every larger log, the states read under its roots are those of In. -/
def Closed (sites : ℕ) (front : ℕ → XP Front) (In : ℕ → St) (sid : Str) (h : Log) : Prop := ∃ s r, s.length ≤ 2 ^ 20 ∧ (back sites front).verify h sid s = some r ∧
  r.1.trees.length ≤ r.2.1.length ∧ ∀ V : Validator, V.tf = TF.toList → V.om = CB.toList.take 26 → ∀ h' a, h.Le h' → Seal.Read V {r.1 with roots := r.2.1} h' a → ∃ i, a = mid (In i) 3
theorem gave' {g d p} : Gave g d p ↔ ∃ k : Lab, k.1 = d ∧ gr g p k :=
  ⟨fun ⟨a, e, h⟩ => ⟨labW a, h, a, e, rfl⟩, by rintro ⟨_, rfl, a, e, rfl⟩; exact ⟨a, e, rfl⟩⟩
theorem pth' {g} : ∀ {os d s}, Path (Gave g) 32 os d s ↔ Pth (gr g) os d s
  | [], _, _ => gave'
  | _ :: _, _, _ => exists_congr fun _ => and_congr gave' pth'
theorem closed_of {sites front In sid h} : (∃ s r, s.length ≤ 16 * 65535 + 3 ∧ (back sites front).verify h sid s = some r ∧
    ∃ Us, Only In r.1 Us ∧ List.Forall₂ (fun t r => t.Ok ∧ Built h sid t r) Us r.2.1) → Closed sites front In sid h := by
  rintro ⟨s, r, a, b, _, ⟨t, _, y0, _, ⟨rfl, e0, e3, e1, e2⟩, o⟩, q⟩
  obtain ⟨rt, _, ⟨q1, q2⟩, -, e⟩ := List.forall₂_cons_left_iff.1 q
  refine ⟨s, r, by omega, b, by rw [e0, ← q.length_eq]; exact Nat.succ_le_succ e3.le, fun V v1 v2 g x l ⟨n, U, u, y⟩ => o V v1 v2 _ U x (fun p m => ?_) y⟩
  have bj : Bij (gr g) := ⟨fun _ _ _ ⟨_, a, b⟩ ⟨_, c, d⟩ => by rw [← b, ← d, Option.some.inj (a.symm.trans c)],
    fun _ _ k a b => n k.1 _ _ (gave'.2 ⟨k, rfl, a⟩) (gave'.2 ⟨k, rfl, b⟩)⟩
  have f : ∀ c, y0.Found g (r.2.1.getD 0 []) p c ↔ Col (gr g) (dirs (lg t.N) p) ((t.nb + 87) / 88) rt c := fun c => by
    simp only [Tree.Found, pth', lg_eq, e1, e2, e]; rfl
  obtain ⟨_, -, z⟩ := open_ex q1 (q2.mono l) (qs := [p]) (by simpa [e1])
  obtain ⟨c, -⟩ := List.forall₂_cons.1 (openc_ok (z []))
  exact (u 0 p y0 (congrArg (·[0]?) e0)).elim (fun d => ((f _).1 d).uniq bj c) fun d => absurd ((f _).2 c) (d.2 _)
/-- **The seal closes**, on any number of sites that an entry holds. -/
theorem seal_full {sites front In sid g} (l : sites ≤ 2 ^ 21) (p : ∀ s, sites ≤ s → In s = padIn) (f : FrontC sites front In) (hs : List.length sid = 32)
    (nw : New (fun p => 32 ≤ p[0]! ∧ p[5]! = 2) g) : Reach (fun p => 32 ≤ p[0]!) (Closed sites front In sid) (2 ^ 43) g (1 / 2 ^ 12) :=
  ((frame_full (by norm_num) (back_full l p f) hs fun q x => nw q ⟨x.1, x.2.1⟩).imp fun _ _ => closed_of).le (by norm_num) (by norm_num)
end ByteValidator
#print axioms ByteValidator.seal_full
