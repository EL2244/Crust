import TowerProofs.NodeLayout
/-! Keccak-f[1600] as an ideal permutation under the leaf's calls, both modes: classes by position tags (weight 1), seeds as second part of a cell. -/
open Finset Classical
attribute [-instance] instDecidableEqProd Fintype.decidablePiFintype instDecidableEqSum
namespace TowerProofs.FamilyFormats
open TowerField Rows BlakeCipher
attribute [-instance] instDecidableEqD FinEnum.decEq
abbrev St := Fin 25 → K
theorem card_S : Fintype.card St = 2 ^ 1600 := by rw [Fintype.card_fun, card_K, Fintype.card_fin, ← pow_mul]
def ln (x : St) (i : ℕ) : K := x (Fin.ofNat 25 i)
def d4 (x : St) (o : ℕ) : D := ⟨ln x o, ln x (o + 1), ln x (o + 2), ln x (o + 3)⟩
/-- kf = true: feed-forward; kf = false: every call is SHAKE128 of 167 bytes; J + 1 seed calls; C0 = the values cid -/
structure Par where
  kf : Bool
  J : ℕ
  C0 : Finset D
  /-- 32-byte units before the first top (x and the key) -/
  hd : ℕ
variable (π : Par)
def TL : Fin 25 := if π.kf then 24 else 20
def kind (x : St) : ℕ := (x (TL π)).toNat / 2 ^ 32 % 2 ^ 8
def jj (x : St) : ℕ := (x (TL π)).toNat / 2 ^ 40 % 2 ^ 16
def ii (x : St) : ℕ := (x (TL π)).toNat % 2 ^ 32
/-- 32-byte places in the message of a step -/
def ns : ℕ := if π.kf then 5 else 4
def Wf (x : St) : Prop := (1 ≤ kind π x ∧ kind π x ≤ 3) ∧ (π.kf = false → d4 x 21 = ⟨0, 0, 0, 0⟩)
def dig (x y : St) : D := if π.kf then dx (d4 y 0) (d4 x 0) else d4 y 0
theorem dx_comm (a b : D) : dx a b = dx b a := by simp [dx, BitVec.xor_comm]
abbrev Bn := Fin (π.J + 1) → St
abbrev Cell := Bn π × Bn π
/-- the place (in 32-byte units) at which z names the class (kind, j, i) -/
def off (z : St) (c : ℕ × ℕ × ℕ) : Option ℕ :=
  if (kind π z = 1 ∧ c.1 = 1 ∧ c.2.1 + 1 = jj π z) ∨ (kind π z = 2 ∧ c.1 = 2 ∧ c.2.1 + 1 = jj π z) ∨ (kind π z = 4 ∧ c.1 = 1) then some 0
  else if kind π z = 1 ∧ (c.1 = 2 ∨ c.1 = 3) then some (1 + (c.2.2 + π.hd) % ns π)
  else if kind π z = 3 ∧ (c.1 = 2 ∨ c.1 = 3 ∧ c.2.1 + 1 = jj π z) then some (c.2.2 % 4) else none
def cl (z : St) : ℕ × ℕ × ℕ := (kind π z, jj π z, if kind π z = 1 then 0 else ii π z)
@[reducible] noncomputable def sig : Sig St (Cell π) where
  C := ℕ × ℕ × ℕ ⊕ St
  Dg := D
  cls z := if Wf π z then .inl (cl π z) else .inr z
  dg e := dig π e.1 (e.2.1 0)
  win z c := c.elim (fun c => ((off π z c).map fun o => d4 z (4 * o)).toFinset) fun _ => ∅
theorem win_own (z) : (sig π).win z ((sig π).cls z) = ∅ := by
  simp only; split
  · have : off π z (cl π z) = none := by unfold off cl; simp only; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    simp [this]
  · rfl
theorem win_card (z c) : #((sig π).win z c) ≤ 1 := by
  cases c with
  | inl c => simp only [Sum.elim_inl]; cases off π z c <;> simp
  | inr => exact Nat.zero_le _
theorem lanes (g : Fin 5 → Fin 25) (hg : Function.Injective g) (S : Finset D) (U : Finset K) :
    (#{x : St | (⟨x (g 0), x (g 1), x (g 2), x (g 3)⟩ : D) ∈ S ∧ x (g 4) ∈ U} : ℝ) ≤ #S * #U / 2 ^ 320 * Fintype.card St := by
  have := (bal_restrict (V := K) g hg).equiv (A' := St) (C' := Fin 5 → K) (.refl _) (.refl _) ((S ×ˢ U).image fun p => ![p.1.a, p.1.b, p.1.c, p.1.d, p.2])
  rw [Fintype.card_fun, card_K, Fintype.card_fin, ← pow_mul, one_mul] at this
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  refine le_trans (mul_le_mul (Nat.cast_le.mpr (card_le_card fun x m => ?_)) (by rw [Nat.cast_pow]; rfl) (by positivity) (by positivity)) (this.trans ?_)
  · exact mf.mpr ⟨mem_univ _, mem_image.mpr ⟨(_, _), mem_product.mpr (mf.mp m).2, funext fun i => by fin_cases i <;> rfl⟩⟩
  · convert mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_image_le.trans (card_product S U).le)) (Nat.cast_nonneg (α := ℝ) _); push_cast; rfl
theorem d4_density (o : Bool) (d) : (#{x : St | d4 x (if o then 21 else 0) = d} : ℝ) ≤ 1 / 2 ^ 256 * Fintype.card St := by
  have := lanes (if o then ![21, 22, 23, 24, 0] else ![0, 1, 2, 3, 24]) (by cases o <;> decide) {d} univ
  rw [card_singleton, card_univ, card_K] at this
  refine le_trans (Fmt.card_mono fun x h => ⟨mem_singleton.mpr (by cases o <;> exact h), mem_univ _⟩) (this.trans (le_of_eq ?_))
  rw [show 320 = 256 + 64 from rfl, pow_add]; push_cast; field_simp; norm_num
theorem kf_density (S : Finset D) : (#{x : St | d4 x 0 ∈ S ∧ (x 24).toNat / 2 ^ 32 % 2 ^ 8 ≤ 3} : ℝ) ≤ #S / 64 / 2 ^ 256 * Fintype.card St := by
  have c : #{t : K | t.toNat / 2 ^ 32 % 2 ^ 8 ≤ 3} ≤ #(range (2 ^ 34) ×ˢ range (2 ^ 24)) := by
    refine card_le_card_of_injOn (fun t => (t.toNat % 2 ^ 34, t.toNat / 2 ^ 40)) (fun t _ => ?_) fun t m t' m' e => ?_
    · have := t.isLt
      rw [mem_coe, mem_product, mem_range, mem_range]; constructor <;> (simp only; omega)
    · have a := (mf.mp m).2; have b := (mf.mp m').2
      simp only [Prod.mk.injEq] at e; exact BitVec.eq_of_toNat_eq (by omega)
  rw [card_product, card_range, card_range] at c
  have c : (#{t : K | t.toNat / 2 ^ 32 % 2 ^ 8 ≤ 3} : ℝ) ≤ 2 ^ 58 := by exact_mod_cast c
  refine le_trans (Fmt.card_mono fun x h => ⟨h.1, mf.mpr ⟨mem_univ _, h.2⟩⟩) ((lanes ![0, 1, 2, 3, 24] (by decide) S {t : K | t.toNat / 2 ^ 32 % 2 ^ 8 ≤ 3}).trans ?_)
  refine mul_le_mul_of_nonneg_right ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left c (by positivity)) (by positivity)).trans (le_of_eq ?_)) (by positivity)
  rw [show 320 = 256 + 64 from rfl, pow_add]; field_simp; norm_num
theorem wt : (sig π).Wt (1 / 2 ^ 256) 1 0 where
  p0 := by positivity
  hp x d := by
    have : ({c : Cell π | dig π x (c.1 0) = d} : Finset _) = ({c : Bn π | dig π x (c 0) = d} : Finset _) ×ˢ univ := by ext; simp
    refine le_trans (le_of_eq (by congr)) (le_trans (le_of_eq (congrArg (fun s => (#s : ℝ)) this)) ?_)
    rw [card_product, card_univ, Fintype.card_prod, Nat.cast_mul, Nat.cast_mul, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    convert cell_density 0 (dig π x · = d) (le_trans (Fmt.card_mono fun y h => ?_) (d4_density false (if π.kf then dx d (d4 x 0) else d)))
    subst h; unfold dig; cases π.kf; exacts [rfl, (dx_dx _ _).symm]
  hw c e := by
    unfold Sig.forb; split
    · next h => rw [← h, win_own]; simp
    · simpa using win_card π _ _
  h0 x := by rw [win_own]; rfl
def setJ (z : St) (j : ℕ) : St := Function.update z (TL π) (.ofNat 64 ((z (TL π)).toNat - jj π z * 2 ^ 40 + j * 2 ^ 40))
theorem setJ_tag (z) {j} (h : j < 2 ^ 16) : (setJ π z j (TL π)).toNat = (z (TL π)).toNat - jj π z * 2 ^ 40 + j * 2 ^ 40 := by
  have := (z (TL π)).isLt
  rw [setJ, Function.update_self, BitVec.toNat_ofNat]; unfold jj; omega
theorem setJ_spec (z) {j} (h : j < 2 ^ 16) : kind π (setJ π z j) = kind π z ∧ jj π (setJ π z j) = j := by
  have := setJ_tag π z h; unfold kind jj at *; omega
theorem setJ_setJ (z) {j} (h : j < 2 ^ 16) (k) : setJ π (setJ π z j) k = setJ π z k := by
  rw [setJ, setJ_tag π z h, (setJ_spec π z h).2, Nat.add_sub_cancel]; exact Function.update_idem ..
theorem setJ_self (z) : setJ π z (jj π z) = z := by
  rw [setJ, Nat.sub_add_cancel (by unfold jj; omega), BitVec.ofNat_toNat, BitVec.setWidth_eq, Function.update_eq_self]
/-- seeds on one state form a bundle -/
def own (z : St) : St × Fin (π.J + 1) := if h : kind π z = 4 ∧ jj π z < π.J + 1 then (setJ π z 0, ⟨_, h.2⟩) else (z, 0)
theorem own_plain {z} (h : kind π z ≠ 4) : own π z = (z, 0) := dif_neg fun g => h g.1
theorem own_inj : Function.Injective (own π) := by
  refine Function.LeftInverse.injective (g := fun p => if kind π p.1 = 4 ∧ jj π p.1 = 0 then setJ π p.1 p.2 else p.1) fun z => ?_
  unfold own; split_ifs with a
  · have := setJ_spec π z (j := 0) (by omega)
    exact (if_pos ⟨this.1.trans a.1, this.2⟩).trans ((setJ_setJ π z (by omega) _).trans (setJ_self π z))
  · exact if_neg fun g => a ⟨g.1, by have := g.2; simp only at this; omega⟩
theorem own_wf {z} (h : Wf π (own π z).1) : own π z = (z, 0) := own_plain π fun g => by
  have := h.1.2; unfold own at this; split_ifs at this
  · rw [(setJ_spec π z (by omega)).1] at this; omega
  · simp only at this; omega
noncomputable def bun : Bun (Option ((St ⊕ St) × Fin (π.J + 1))) St (St ⊕ St) (π.J + 1) where
  pt z j := if h : ∃ p, (Sum.inl (own π p).1, (own π p).2) = (z, j) then (none, h.choose) else (some (z, j), default)
  inj {z j z' j'} e := by
    split_ifs at e with h h' h' <;> replace e := Prod.mk.inj e
    · exact Prod.mk.inj (h.choose_spec.symm.trans ((congrArg (fun p => ((Sum.inl (own π p).1 : St ⊕ St), (own π p).2)) e.2).trans h'.choose_spec))
    · cases e.1
    · cases e.1
    · exact Prod.mk.inj (Option.some.inj e.1)
  Real k := k = none
  own p := (.inl (own π p.2).1, (own π p.2).2)
  own_pt k x r := by
    subst r
    have h : ∃ p, ((Sum.inl (own π p).1 : St ⊕ St), (own π p).2) = (.inl (own π x).1, (own π x).2) := ⟨_, rfl⟩
    have e := Prod.mk.inj h.choose_spec
    exact (dif_pos h).trans (congrArg (none, ·) (own_inj π (Prod.ext (Sum.inl.inj e.1) e.2)))
/-- seed call j on the state d -/
def seed (d : D) (j : ℕ) : St := fun i => if i = TL π then .ofNat 64 ((if π.kf then 0 else 0x9f * 2 ^ 56) + 4 * 2 ^ 32 + j * 2 ^ 40) else d.l.getD i 0
theorem seed_spec (d) {j} (h : j < 2 ^ 16) : kind π (seed π d j) = 4 ∧ jj π (seed π d j) = j ∧ d4 (seed π d j) 0 = d ∧ setJ π (seed π d j) 0 = seed π d 0 := by
  have t : (seed π d j (TL π)).toNat = (if π.kf then 0 else 0x9f * 2 ^ 56) + 4 * 2 ^ 32 + j * 2 ^ 40 := by
    rw [seed, if_pos rfl, BitVec.toNat_ofNat]; split <;> omega
  have b : jj π (seed π d j) = j := by unfold jj; rw [t]; split <;> omega
  refine ⟨by unfold kind; rw [t]; split <;> omega, b, by unfold seed TL; cases π.kf <;> rfl, funext fun i => ?_⟩
  by_cases c : i = TL π
  · rw [c, setJ, Function.update_self, t, b, Nat.add_sub_cancel, seed, if_pos rfl]
  · rw [setJ, Function.update_of_ne c, seed, seed, if_neg c, if_neg c]
def IsStep (z : St) : Prop := Wf π z ∧ kind π z = 1
noncomputable def sq (z : St) (y : Bn π) : St ⊕ St := if IsStep π z then .inl (seed π (dig π z (y 0)) 0) else .inr z
theorem rho_ok (hJ : π.J + 1 ≤ 2 ^ 16) : 2 ^ 131 * (π.J + 1) < Fintype.card St ∧ (Fintype.card St : ℝ) ≤ ρ * (Fintype.card St - (2 ^ 131 : ℕ) * (π.J + 1 : ℕ) * (π.J + 1 : ℕ) : ℝ) := by
  have J2 : ((π.J + 1 : ℕ) : ℝ) ≤ 2 ^ 16 := by exact_mod_cast hJ
  rw [card_S]
  refine ⟨lt_of_le_of_lt (Nat.mul_le_mul_left _ hJ) (by rw [← pow_add]; exact Nat.pow_lt_pow_right (by omega) (by omega)), ?_⟩
  have : ((2 ^ 131 : ℕ) : ℝ) * (π.J + 1 : ℕ) * (π.J + 1 : ℕ) ≤ 2 ^ 131 * 2 ^ 16 * 2 ^ 16 := by rw [Nat.cast_pow]; gcongr; norm_num
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (sub_le_sub_left this _) (by unfold ρ; positivity))
  set_option exponentiation.threshold 1700 in norm_num [ρ]
variable (hJ : π.J + 1 ≤ 2 ^ 16)
@[reducible] noncomputable def pw : Pw (St ⊕ St) (Bn π) ρ (2 ^ 131) :=
  (bun π).pw (zero_le_one.trans rho1) (rho_pow (rho_ok π hJ).1 (Nat.succ_pos _) (rho_ok π hJ).2 (zero_le_one.trans rho1)).1
theorem cell_own (ω z) : (pw π hJ).fw ω (.inl (own π z).1) (own π z).2 = ω none z := congrArg (fun p => ω p.1 p.2) ((bun π).own_pt none z rfl)
/-- queries: forward (left) or backward (right) -/
noncomputable def two : (pw π hJ).Two St (St ⊕ St) where
  emb := .inl
  inj := Sum.inl_injective
  sq := sq π
  src ω q := (own π (q.elim id fun y => (ω none)⁻¹ y)).1
  src_eq ω ω' q h := by
    rcases q with z | y
    · rfl
    · have := congrFun h (own π ((ω' none)⁻¹ y)).2
      have := (cell_own π hJ ω _).symm.trans (this.trans (cell_own π hJ ω' _))
      exact congrArg (fun x => (own π x).1) (Equiv.Perm.inv_eq_iff_eq.mpr (this.trans ((ω' none).apply_symm_apply y)).symm)
/-- The ideal model: a uniform permutation of 1,600-bit states -/
@[reducible] noncomputable def ideal := (two π hJ).ideal
def Shows (e : St × Cell π) (g : St × St) : Prop := e.1 = (own π g.1).1 ∧ e.2.1 (own π g.1).2 = g.2
def prim (B : Log St (Cell π)) : Log St St := fun g => ∃ e, B e ∧ Shows π e g
theorem shows_fwd (ω z) : Shows π ((ideal π hJ).ans ω (.inl z)) (z, ω none z) := ⟨rfl, cell_own π hJ ω z⟩
def Law (B : Log St (Cell π)) : Prop := ∀ e e', B e → B e' → sq π e.1 e.2.1 = .inl e'.1 → e.2.2 = e'.2.1
theorem law {ω B} (h : ∀ e, B e → (ideal π hJ).Gr ω e) : Law π B := fun e e' m m' s => by
  rw [← h e' m']; rw [← h e m] at s ⊢; exact congrArg ((pw π hJ).fw ω) s
theorem prim_own {B z y u j} (o : own π z = (u, j)) (h : prim π B (z, y)) : ∃ c, B (u, c) ∧ c.1 j = y := by
  obtain ⟨⟨z', c⟩, m, a, b⟩ := h
  simp only [o] at a b; exact ⟨c, a ▸ m, b⟩
theorem L1_none {D z d} (s : ¬ Wf π z) (f : ∀ e ∈ D, e.1 ≠ z) : d ∉ (sig π).L1 D z := fun m => by
  rw [Sig.L1, show (sig π).cls z = .inr z from if_neg s] at m
  simp only [Sig.forb, mem_union, mem_biUnion] at m
  rcases m with m | ⟨e, me, m | m⟩
  · exact notMem_empty _ m
  · split_ifs at m with g q q
    · cases q
    · exact notMem_empty _ m
    · exact f e me (Sum.inr.inj q)
    · exact notMem_empty _ m
  · exact notMem_empty _ m
/-- digests of old entries -/
noncomputable def dgs (D : Finset (St × Cell π)) : Finset Rows.D := D.image (sig π).dg
theorem late_L1 {D z c} (f : ∀ e ∈ D, e.1 ≠ z) (l : (two π hJ).Late D z c.1) : (sig π).dg (z, c) ∈ (sig π).L1 D z ∪ dgs π D := by
  have l : sq π z c.1 = .inl z ∨ ∃ e ∈ D, sq π z c.1 = .inl e.1 ∨ sq π z c.1 = sq π e.1 e.2.1 := l
  have sd := fun d => seed_spec π d (j := 0) (by omega)
  unfold sq at l; split_ifs at l with s
  · rcases l with l | ⟨e, m, l | l⟩
    · have := (sd (dig π z (c.1 0))).1; rw [Sum.inl.inj l, s.2] at this; omega
    · refine mem_union_left _ (mem_union_right _ (mem_biUnion.mpr ⟨e, m, mem_union_right _ ?_⟩))
      rw [show (sig π).cls z = _ from if_pos s.1, ← Sum.inl.inj l]
      simp [off, cl, (sd _).1, s.2, (sd _).2.2.1]
    · split_ifs at l
      · exact mem_union_right _ (mem_image.mpr ⟨e, m, (sd _).2.2.1.symm.trans ((congrArg (d4 · 0) (Sum.inl.inj l).symm).trans (sd _).2.2.1)⟩)
  · rcases l with l | ⟨e, m, l | l⟩
    · cases l
    · cases l
    · split_ifs at l; exact (f e m (Sum.inr.inj l).symm).elim
theorem L1_sub {D z d} (m : d ∈ (sig π).L1 D z) : d ∈ dgs π D ∪ (D ×ˢ range 6).image fun p => d4 p.1.1 (4 * p.2) := by
  rw [Sig.L1, win_own, empty_union] at m
  obtain ⟨e, me, m⟩ := mem_biUnion.mp m
  rcases mem_union.mp m with m | m
  · refine mem_union_left _ (mem_image.mpr ⟨e, me, ?_⟩)
    by_cases q : (sig π).cls e.1 = (sig π).cls z
    · rw [if_pos q] at m; exact (mem_singleton.mp m).symm
    · rw [if_neg q] at m; cases m
  · generalize (sig π).cls z = c at m
    rcases c with c | c
    · obtain ⟨o, a, b⟩ := Option.map_eq_some_iff.mp (Option.mem_toFinset.mp m)
      refine mem_union_right _ (mem_image.mpr ⟨(e, o), mem_product.mpr ⟨me, mem_range.mpr ?_⟩, b⟩)
      have : (c.2.2 + π.hd) % ns π < 5 := by unfold ns; split <;> omega
      unfold off at a; split_ifs at a <;> cases a <;> simp only <;> omega
    · cases m
/-- The step bound, forward and backward calls. A bad entry is a step that starts at a cid or at a logged digest. -/
theorem step {Bad : Log St (Cell π) → St × Cell π → Prop} {ε : ℝ} (he : (#π.C0 + 1) / 2 ^ 256 ≤ ε)
    (hB : ∀ B x, (#{y | Bad B (x, y)} : ℝ) ≤ ε * Fintype.card (Cell π)) (hw : ∀ B e, Bad B e → Wf π e.1 ∧ (d4 e.1 0 ∈ π.C0 ∨ ∃ u, B u ∧ (sig π).dg u = d4 e.1 0)) :
    (ideal π hJ).Step ((sig π).Rb Bad) (2 ^ 130) (ρ ^ 2 * ε) (ρ ^ 2 * (2 / 2 ^ 256)) := by
  have e0 : (0 : ℝ) ≤ ε := le_trans (by positivity) he
  have junk : ∀ D z c, ¬ Wf π z → (∀ e ∈ D, e.1 ≠ z) → (sig π).Rb Bad (insert (z, c) D) → (sig π).Rb Bad D := fun D z c s f h =>
    ((Sig.flip (n := (z, c)) (L1_none π s f)).mp h).resolve_right fun b => s (hw _ _ b).1
  have dc : ∀ D, (#(dgs π D) : ℝ) ≤ #D := fun D => Nat.cast_le.mpr card_image_le
  refine (two π hJ).step2 (by norm_num) rho1 e0 (by positivity) (fun q => ?_) (fun D z n f => ?_) fun D z c ⟨z', y, j⟩ f h => junk D z c (fun w => ?_) f h
  · rcases q with z | y
    · exact .inl ⟨(own π z).1, fun _ => rfl⟩
    · refine .inr fun D hD n => ?_
      let A := dgs π D ∪ (D ×ˢ range 6).image fun p => d4 p.1.1 (4 * p.2)
      have fc := (two π hJ).flat_card D
      have := (bun π).inv_set (ν := ε + 2 / 2 ^ 256 * #D) (rho_ok π hJ).1 (rho_pow (rho_ok π hJ).1 (Nat.succ_pos _) (rho_ok π hJ).2 (zero_le_one.trans rho1)).2 (by positivity)
        (fun x => Wf π x ∧ (dig π x y ∈ A ∨ d4 x 0 ∈ π.C0 ∪ dgs π D)) (k := none) rfl y (by
          have c0 : (0 : ℝ) ≤ #π.C0 := by positivity
          have d0 : (0 : ℝ) ≤ #D := by positivity
          cases k : π.kf
          · exact le_trans (Fmt.card_mono fun x h => h.1.2 k) ((d4_density true _).trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity)))
          · refine le_trans (Fmt.card_mono fun x h => ⟨mem_union.mpr (h.2.imp_left fun a => mem_image.mpr ⟨_, a, by rw [dig, if_pos k, dx_comm (d4 y 0), dx_dx]⟩), by simpa [kind, TL, k] using h.1.1.2⟩)
              ((kf_density (A.image (dx · (d4 y 0)) ∪ (π.C0 ∪ dgs π D))).trans (mul_le_mul_of_nonneg_right ?_ (by positivity)))
            · have : #(A.image (dx · (d4 y 0)) ∪ (π.C0 ∪ dgs π D)) ≤ #D + #D * 6 + (#π.C0 + #D) := (card_union_le _ _).trans (add_le_add
                (card_image_le.trans ((card_union_le _ _).trans (add_le_add card_image_le (card_image_le.trans (by simp))))) ((card_union_le _ _).trans (add_le_add le_rfl card_image_le)))
              have : (#(A.image (dx · (d4 y 0)) ∪ (π.C0 ∪ dgs π D)) : ℝ) ≤ #D + #D * 6 + (#π.C0 + #D) := by exact_mod_cast this
              linarith) ((two π hJ).flat D) (by omega)
      have e : (pw π hJ).con ((two π hJ).flat D) = (bun π).ideal.con ((two π hJ).flat D) := by ext; rw [Pw.mem_con, Ideal.mem_con]
      rw [e]
      refine le_trans (Nat.cast_le.mpr (card_le_card fun ω m => ?_)) this
      obtain ⟨m, f1, f2, r⟩ := mf.mp m
      have w : Wf π (own π ((ω none)⁻¹ y)).1 := by_contra fun w => n (junk D _ _ w f1 r)
      have o := own_wf π w
      have v := cell_own π hJ ω ((ω none)⁻¹ y)
      replace r : (sig π).Rb Bad (insert ((own π ((ω none)⁻¹ y)).1, (two π hJ).fw ω (own π ((ω none)⁻¹ y)).1) D) := r
      rw [o] at w v r
      refine mf.mpr ⟨m, f2, w, or_iff_not_imp_left.mpr fun a => ?_⟩
      have := (hw _ _ (((Sig.flip fun g => a (by have := L1_sub π g; rwa [show (sig π).dg _ = dig π _ y from congrArg (dig π _) (v.trans ((ω none).apply_symm_apply y))] at this)).mp r).resolve_left n)).2
      exact mem_union.mpr (this.imp_right fun ⟨u, a, b⟩ => mem_image.mpr ⟨u, a.mem, b⟩)
  · have h1 := Sig.hit_card (wt π).hp z ((sig π).L1 D z ∪ dgs π D)
    have h2 : (#((sig π).L1 D z ∪ dgs π D) : ℝ) ≤ 2 * #D := by
      have a := Sig.L1_card (wt π).hw (wt π).h0 D z
      have b : #(dgs π D) ≤ #D := card_image_le
      exact_mod_cast (card_union_le _ _).trans (by omega)
    have h3 := add_le_add (hB ((sig π).Reach (· ∈ D) ((sig π).W z)) z) (h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2 (by positivity)) (by positivity)))
    rw [← Nat.cast_add] at h3
    refine le_trans (Nat.cast_le.mpr ((card_le_card fun c m => ?_).trans (card_union_le _ _))) (h3.trans (le_of_eq (by ring)))
    rw [mem_union, mf, mf]
    refine or_iff_not_imp_right.mpr fun g => ⟨mem_univ _, ((Sig.flip (n := (z, c)) fun l => g ⟨mem_univ _, mem_union_left _ l⟩).mp
      ((mf.mp m).2.resolve_right fun l => g ⟨mem_univ _, late_L1 π hJ f l⟩)).resolve_left n⟩
  · replace j : sq π z' y = .inl z := j
    unfold sq at j; split_ifs at j
    have := w.1.2; rw [← Sum.inl.inj j, (seed_spec π _ (by omega)).1] at this; omega
end TowerProofs.FamilyFormats
