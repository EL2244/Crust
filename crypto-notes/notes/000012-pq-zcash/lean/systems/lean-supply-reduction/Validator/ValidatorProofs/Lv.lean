import Validator.ValidatorProofs.Ev
import Validator.ValidatorProofs.Gen
import Validator.ValidatorProofs.Few
import Seal.BuiltTowers
/-! The built codes, splits, domains, draws; claims and named tables. -/
open Finset Module Polynomial BlockRowFolds
open scoped Classical NNReal
set_option linter.deprecated false
namespace ByteValidator.SealLevels
open XP _root_.Seal
noncomputable abbrev XB (I : ℕ) : B32[X] := (Xp I).map (algebraMap F2 B32)
noncomputable abbrev XF (I : ℕ) : F[X] := (Xp I).map (algebraMap F2 F)
theorem map_B (p : F2[X]) : (p.map (algebraMap F2 B32)).map (algebraMap B32 F) = p.map (algebraMap F2 F) := by
  rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq]
theorem XB_li : LinearIndependent B32 XB := (funext (novB_apply B32) : _ = XB) ▸ (novB B32).linearIndependent
theorem XB_lt {I n : ℕ} (h : I < n) : (XB I).degree < n := by rw [Xp_deg]; exact_mod_cast h
theorem ofBits_inj {n} : Function.Injective (Nat.ofBits : Cube n → ℕ) := fun _ _ e => (cubeE n).injective (Fin.ext e)
/-- sigma = s^lm with the basis X_u. -/
noncomputable def spl (lm : ℕ) : PolyMultLevels.Split B32 B32 (Cube lm) (2 ^ lm) where
  sg := (sP lm).map (algebraMap F2 B32)
  monic := (sP_monic lm).1.map _
  deg := ((sP_monic lm).1.natDegree_map _).trans (sP_monic lm).2
  pos := by positivity
  b := basisOfLinearIndependentOfCardEqFinrank (b := fun u : Cube lm => ⟨XB (Nat.ofBits u), mem_degreeLT.2 (XB_lt (Nat.ofBits_lt_two_pow u))⟩)
    (.of_comp (degreeLT B32 _).subtype (XB_li.comp _ ofBits_inj)) (by rw [(degreeLTEquiv _ _).finrank_eq]; simp)
theorem spl_b (lm u) : ((spl lm).b u : B32[X]) = XB (Nat.ofBits u) := by simp [spl]
theorem spl_sg (lm) : (spl lm).sg.map (algebraMap B32 F) = XF (2 ^ lm) := by rw [XF, Xp_two_pow]; exact map_B _
theorem XF_split {u m} (h) (l : u < 2 ^ m) : XF u * (XF h).comp (XF (2 ^ m)) = XF (2 ^ m * h + u) := by
  rw [XF, XF, XF, XF, Xp_split h l, Polynomial.map_mul, map_comp, Xp_two_pow]
theorem eval_XF (x : F) (I) : (XF I).eval x = aeval x (Xp I) := eval_map_algebraMap _ _
theorem eval_nv (x : F) (n a) : (nv n a).eval x = ∑ i ∈ range n, a i * aeval x (Xp i) := by simp only [nv, eval_finset_sum, eval_mul, eval_C, eval_XF]
theorem dot_Xt (h : V) (x : F) (o n m) (l : n ≤ 2 ^ m) : dotAt h o (Xt x 1 m) 0 n = (nv n fun i => h[o + i]!).eval x := by
  rw [dotAt_eq, eval_nv]; exact sum_congr rfl fun i j => by rw [zero_add, Xt_get _ _ ((mem_range.1 j).trans_le l), one_mul]
theorem le_lg (n) : n ≤ 2 ^ lg n := lg_eq n ▸ Nat.le_pow_clog one_lt_two n
theorem dot_Xt' (h : V) (x : F) (n) : dot h (Xt x 1 (lg n)) n = (nv n (h[·]!)).eval x := by
  simpa only [dotAt_eq, dot_eq, zero_add] using dot_Xt h x 0 n _ (le_lg n)
/-- X_u h(sigma), read on the basis X_I. -/
theorem cf_part {lm H u I : ℕ} (hu : u < 2 ^ lm) (h : ℕ → F) (hI : I < 2 ^ lm * H) :
    cf F I (XF u * (nv H h).comp (XF (2 ^ lm))) = if I % 2 ^ lm = u then h (I / 2 ^ lm) else 0 := by
  have : ∀ j, cf F I (XF u * (C (h j) * XF j).comp (XF (2 ^ lm))) = if 2 ^ lm * j + u = I then h j else 0 := fun j => by
    rw [mul_comp, C_comp, mul_left_comm, XF_split _ hu, C_mul', map_smul, cf_Xp, smul_eq_mul, mul_ite, mul_one, mul_zero]
  rw [nv, Polynomial.sum_comp, mul_sum, map_sum, sum_congr rfl fun j _ => this j, sum_eq_single_of_mem (I / 2 ^ lm)
    (mem_range.2 (Nat.div_lt_of_lt_mul hI)) fun j _ n => if_neg fun e => n (by rw [← e, div_of hu])]
  refine if_congr ⟨fun e => by rw [← e, mod_of hu], fun e => by rw [← e, Nat.div_add_mod]⟩ rfl rfl
theorem nv_deg (n a) : (nv n a).degree < n := nov_deg _ _
/-- Coins on the basis X_i, as coins on the monomials. -/
noncomputable def novE (n : ℕ) : (Fin n → F) ≃ (Fin n → F) := .ofBijective (fun x i => (nv n ((Array.ofFn x)[·]!)).coeff i)
  (Finite.injective_iff_bijective.1 fun x y e => funext fun i => by
    have : nv n ((Array.ofFn x)[·]!) = nv n ((Array.ofFn y)[·]!) := Polynomial.ext fun j => (lt_or_ge j n).elim (fun l => congrFun e ⟨j, l⟩) fun l => by
      rw [coeff_eq_zero_of_degree_lt ((nv_deg _ _).trans_le (by exact_mod_cast l)), coeff_eq_zero_of_degree_lt ((nv_deg _ _).trans_le (by exact_mod_cast l))]
    have := congrArg (cf F i) this
    rwa [nv, nv, cf_sum, cf_sum, if_pos i.2, if_pos i.2, ofFn_get _ i.2, ofFn_get _ i.2] at this)
theorem poly_novE {n} (x : Fin n → F) : PolyMultLevels.poly (novE n x) = nv n ((Array.ofFn x)[·]!) :=
  Polynomial.ext fun j => by
    simp only [PolyMultLevels.poly, finset_sum_coeff, coeff_C_mul_X_pow]
    rcases lt_or_ge j n with l | l
    · rw [sum_eq_single ⟨j, l⟩ (fun i _ e => if_neg fun t => e (Fin.ext t.symm)) (by simp), if_pos rfl]; rfl
    · rw [sum_eq_zero fun i _ => if_neg (by omega), coeff_eq_zero_of_degree_lt ((nv_deg _ _).trans_le (by exact_mod_cast l))]
/-! Points. -/
noncomputable def Dom (n : ℕ) : Finset B32 := (range n).image omB
theorem omB_inj {p q} (hp : p < 2 ^ 32) (hq : q < 2 ^ 32) (e : omB p = omB q) : p = q := om_inj hp hq (congrArg Subtype.val e)
theorem card_on {n} (h : n ≤ 2 ^ 32) (P : B32 → Prop) [DecidablePred P] [DecidablePred fun q => P (omB q)] :
    #{x ∈ Dom n | P x} = #{q ∈ range n | P (omB q)} := by
  rw [Dom, filter_image, card_image_of_injOn fun p a q b => omB_inj (by simp at a; omega) (by simp at b; omega)]
  congr
theorem card_Dom {n} (h : n ≤ 2 ^ 32) : #(Dom n) = n := by simpa using card_on h fun _ => True
noncomputable def pos (x : B32) : ℕ := if h : ∃ q < 2 ^ 32, omB q = x then h.choose else 0
theorem pos_om {q} (h : q < 2 ^ 32) : pos (omB q) = q := by
  have e : ∃ p < 2 ^ 32, omB p = omB q := ⟨q, h, rfl⟩
  rw [pos, dif_pos e]; exact omB_inj e.choose_spec.1 h e.choose_spec.2
noncomputable def ZZ : Finset F := {x | x ∉ Sub 64}
theorem ZZ_gen : ∀ ζ ∈ ZZ, PolyMultLevels.IsGenerator B32 ζ := fun _ h => gen_of (mem_filter.1 h).2
theorem ZZ_card : 2 ^ 128 - 2 ^ 64 ≤ #ZZ := card_off64.ge
theorem ZZ_ne : ZZ.Nonempty := card_pos.1 (lt_of_lt_of_le (by norm_num) ZZ_card)
noncomputable def toZ (x : F) : ZZ := if h : x ∈ ZZ then ⟨x, h⟩ else ⟨_, ZZ_ne.choose_spec⟩
instance : Nonempty ZZ := ⟨toZ 0⟩
theorem toZ_off {a : V} {f0 f1 i} (h : offSub a f0 f1) (l : f0 ≤ i) (u : i < f1) : (toZ a[i]! : F) = a[i]! := by
  have := List.all_eq_true.1 h (i - f0) (List.mem_range.2 (by omega))
  rw [show f0 + (i - f0) = i by omega, frob_eq] at this
  rw [toZ, dif_pos (show a[i]! ∈ ZZ from mem_filter.2 ⟨mem_univ _, by simpa [mem_Sub] using this⟩)]
/-- A half of a word. -/
def Hf := UInt64
def hfE : Hf ≃ Fin (2 ^ 64) := ⟨fun x : UInt64 => ⟨x.toNat, x.toNat_lt⟩, fun n => UInt64.ofNat n, fun _ => UInt64.ofNat_toNat,
  fun n => Fin.ext (UInt64.toNat_ofNat_of_lt' n.2)⟩
@[irreducible] noncomputable def hfFin : Fintype Hf := .ofEquiv _ hfE.symm
attribute [instance] hfFin
instance : Nonempty Hf := ⟨(0 : UInt64)⟩
def draw (n : ℕ) (o : Hf) : B32 := omB (UInt64.toNat o % n)
theorem near_mod {N n : ℕ} (p : 0 < N) (y) : PolyMultLevels.Pr (fun o : Fin N => o.1 % n = y) ≤ 1 / n + 1 / N := by
  refine (PolyMultLevels.Pr_le_of_card (n := N / n + 1) ((card_le_card_of_injOn (·.1 / n) (t := range (N / n + 1))
    (fun o _ => mem_coe.2 (mem_range.2 (Nat.lt_succ_of_le (Nat.div_le_div_right o.2.le)))) fun a ha b hb (e : _ / _ = _ / _) => Fin.ext (by
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at ha hb
      rw [← Nat.div_add_mod a n, e, ha, ← hb, Nat.div_add_mod])).trans_eq (card_range _))).trans ?_
  rw [Fintype.card_fin, div_le_iff₀ (by positivity), add_mul, one_div_mul_cancel (by positivity), one_div_mul_eq_div]
  push_cast; gcongr; exact Nat.cast_div_le
theorem draw_near {n} (h0 : 0 < n) (h : n ≤ 2 ^ 32) (y) : PolyMultLevels.Pr (fun o => draw n o = y) ≤ 1 / n + 1 / 2 ^ 64 := by
  refine (PolyMultLevels.Pr_mono (F := fun o => (hfE o).1 % n = pos y) fun o e => ?_).trans ((PolyMultLevels.Pr_equiv hfE fun o => o.1 % n = pos y).trans_le
    ((near_mod (Nat.two_pow_pos 64) _).trans_eq (by norm_num)))
  rw [← e, draw, pos_om ((Nat.mod_lt _ h0).trans_le h)]; rfl
theorem draw_mem {n} (h0 : 0 < n) (o) : draw n o ∈ Dom n := mem_image_of_mem _ (mem_range.2 (Nat.mod_lt _ h0))
/-- Half i of the words from o on. -/
def hf (a : V) (o i : ℕ) : Hf := if i % 2 = 0 then a[o + i / 2]!.lo else a[o + i / 2]!.hi
theorem pts_len (a o t N) : (pts a o t N).length = t := by simp [pts]
theorem pts_get (a o N) {t i} (h : i < t) : (pts a o t N)[i]! = UInt64.toNat (hf a o i) % N := by simp [pts, hf, h]; rfl
/-- t halves from word o on, and words elsewhere, are uniform. -/
theorem Pr_halves {n o t : ℕ} (h : o + (t + 1) / 2 ≤ n) {A : Type} [Fintype A] {τ : A → ℕ} (hτ : Function.Injective τ)
    (lt : ∀ a, τ a < n ∧ (τ a < o ∨ o + (t + 1) / 2 ≤ τ a)) {i : Fintype ((Fin t → Hf) × (A → F))} (E : (Fin t → Hf) × (A → F) → Prop) :
    PolyMultLevels.Pr (fun x : Fin n → F => E (fun i => hf (.ofFn x) o i, fun a => (Array.ofFn x)[τ a]!)) = PolyMultLevels.Pr E := by
  let e : F ≃ (Bool → Hf) := ⟨fun x b => bif b then x.hi else x.lo, fun g => ⟨g false, g true⟩, fun _ => rfl, fun g => funext fun b => by cases b <;> rfl⟩
  let σ : Fin t ⊕ A × Bool → Fin n × Bool := Sum.elim (fun i => (⟨o + i / 2, by omega⟩, i.1 % 2 == 1)) fun a => (⟨τ a.1, (lt _).1⟩, a.2)
  have inj : Function.Injective σ := by
    rintro (a | ⟨a, x⟩) (b | ⟨b, y⟩) u <;> simp only [σ, Sum.elim_inl, Sum.elim_inr, Prod.mk.injEq, Fin.mk.injEq] at u
    · refine congrArg _ (Fin.ext ?_)
      have := Bool.eq_iff_iff.1 u.2; rw [beq_iff_eq, beq_iff_eq] at this; omega
    · have := lt b; omega
    · have := lt a; omega
    · rw [hτ u.1, u.2]
  let e2 : (Fin t ⊕ A × Bool → Hf) ≃ (Fin t → Hf) × (A → F) := (Equiv.sumArrowEquivProdArrow _ _ _).trans
    (.prodCongr (.refl _) ((Equiv.curry _ _ _).trans (.piCongrRight fun _ => e.symm)))
  rw [← PolyMultLevels.Pr_equiv e2, Pr_inst _ _ fun x => E (e2 x), ← Pr_inj inj, Pr_inst _ _ fun x : Fin n × Bool → Hf => E (e2 (x ∘ σ)),
    ← PolyMultLevels.Pr_equiv ((Equiv.piCongrRight fun _ : Fin n => e).trans (Equiv.curry _ _ _).symm)]
  refine PolyMultLevels.Pr_congr fun x => iff_of_eq (congrArg E (Prod.ext (funext fun i => ?_) (funext fun a => ofFn_get _ (lt a).1)))
  show hf _ _ _ = bif i.1 % 2 == 1 then _ else _
  rw [hf, ofFn_get _ (by omega)]
  rcases Nat.mod_two_eq_zero_or_one i with u | u <;> rw [u] <;> rfl
/-! Levels. -/
def toX (v : Lv) : XL := ⟨v.w, v.nco, v.t, v.gq, v.gf, v.np, v.t3, v.lk, v.lm, v.H, v.gz, v.gg⟩
structure Fine (v : Lv) : Prop where
  w : 2 ≤ v.w ∧ v.w ≤ 64
  H : 2 ≤ v.H
  lm : 2 ≤ v.lm
  n : v.k < v.n ∧ v.n ≤ 2 ^ 26
theorem Fine.k {v : Lv} (h : Fine v) : 2 ≤ v.k := h.H.trans (Nat.le_mul_of_pos_left _ (by positivity))
variable {X : Type} {R k : ℕ} (κ : X ≃ Fin (2 ^ R) × Fin k)
/-- The executable claim is the abstract one, on the tables that the level tests; κ gives row and coefficient of a word. -/
def CR (lm : ℕ) (a : Claim) (c : Prop × Dual F (X → F) × F) : Prop :=
  c.1 ∧ a.v = c.2.2 ∧ ∀ eY y h, c.2.1 (fun x => cellT lm eY y h (κ x).1 (κ x).2) = a.ev eY y h
noncomputable def tabN (T : X → F) (r I : ℕ) : F := if h : r < 2 ^ R ∧ I < k then T (κ.symm (⟨r, h.1⟩, ⟨I, h.2⟩)) else 0
theorem tabN_κ (T : X → F) (x) : tabN κ T (κ x).1 (κ x).2 = T x := by rw [tabN, dif_pos ⟨(κ x).1.2, (κ x).2.2⟩]; simp
/-- The columns of a tree; missing ones are empty. -/
def colsOf (v : Lv) (U : Orc) (q : ℕ) : Str := (U (lg v.n, (16 * v.w + 87) / 88, q)).getD []
/-- The columns U name the table T (as in Seal.Holds). -/
def Named (v : Lv) (a : V) (U : ℕ → Str) (T : ℕ → ℕ → F) : Prop :=
  257 * v.n * v.k < 256 * #{q ∈ range v.n | ∀ r < v.w, (nv v.k (T r)).eval (om q) = word v.w (U q) r} ^ 2 ∨
  ∀ r < v.w, Frac (v.k - 1) {q ∈ range v.n | passA v.w v.lm v.H a q (U q)} om (fun q => word v.w (U q) r) (XF (2 ^ v.lm) ^ v.H) (nv v.k (T r))
/-- x j runs the stage S on tree number j. -/
def Runs (v : Lv) (x : ℕ → XP Claim → XP V) (S : Stage F X) : Prop := ∀ (Us : List Orc) cl π,
  (∀ U, SimAt (Us ++ [U]) cl π fun a Us' c => Us' = Us ++ [U] ∧ CR κ v.lm a c) →
  SimAt Us (x Us.length cl) (S π) fun a Us' o => ∃ U, Us ++ [U] <+: Us' ∧ o.1 ∧ ∀ T, o.2 T → Named v a (colsOf v U) (tabN κ T)
theorem cols_get {v : Lv} {Us : List Orc} {U : Orc} {qs cs} (h : List.Forall₂ (fun q c => ((Us ++ [U])[Us.length]?.getD default : Orc)
    (lg v.n, (16 * v.w + 87) / 88, q) = some c) qs cs) : cs = qs.map (colsOf v U) := by
  induction h with
  | nil => rfl
  | cons e _ ih => rw [ih, List.map_cons, colsOf, show U _ = some _ by simpa using e]; rfl
noncomputable def lastL (v : Lv) (h : Fine v) : Last B32 F := ⟨lg v.w, v.lm, 2 ^ v.lm, v.H, v.k - 1, v.w, v.np, 4, spl v.lm,
  Nat.sub_add_cancel (by have := h.k; omega : 1 ≤ v.k), x4, ⟨fun r => (cubeE _).symm ⟨r, lt_lg r.2⟩, fun _ _ e =>
    Fin.ext (Fin.mk.inj ((cubeE _).symm.injective e))⟩, fun j => cf F j, ZZ, ZZ_gen, ZZ_ne⟩
/-- Word (b, u, j) is coefficient 2^lm j + u of row b. -/
def lastκ (v : Lv) : (Cube (lg v.w) × Cube v.lm) × Fin v.H ≃ Fin (2 ^ lg v.w) × Fin v.k := (Equiv.prodAssoc _ _ _).trans (.prodCongr (cubeE _)
  ((Equiv.prodComm _ _).trans ((Equiv.prodCongr (.refl _) (cubeE _)).trans (finProdFinEquiv.trans (finCongr (Nat.mul_comm _ _))))))
theorem lastκ_val (v x) : ((lastκ v x).1 : ℕ) = Nat.ofBits x.1.1 ∧ ((lastκ v x).2 : ℕ) = 2 ^ v.lm * x.2 + Nat.ofBits x.1.2 := ⟨rfl, Nat.add_comm _ _⟩
end ByteValidator.SealLevels
