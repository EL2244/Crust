import Acceptance.AcceptanceProofs.CompletenessTransfer
import Validator.ValidatorProofs.ClosingLevel
import Validator.ValidatorProofs.Trans
import InnerStageCompleteness
/-! Parts that end the seal; columns as bytes; the last level. -/
open Finset Module Polynomial BlockRowFolds
open scoped Classical NNReal
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
namespace ByteValidator
namespace XP
open SealLevels
variable {α β : Type}
def Cz (Z : α → List Tr → Prop) (Us : List Tr) (σ : ℕ) (e : XP α) (n : ℕ) : Prop := ∀ d K, n ≤ d → (∀ a Us' d', Z a Us' → K a Us' 0 d') → e.Comp K Us σ d
variable {Z : α → List Tr → Prop} {Us : List Tr} {σ n m : ℕ} {e : XP α}
theorem Cz.pure {a : α} (h : Z a Us) : Cz Z Us 0 (.pure a) n := fun _ _ _ k => k _ _ _ h
theorem Cz.le (h : Cz Z Us σ e n) (l : n ≤ m) : Cz Z Us σ e m := fun d K u => h d K (l.trans u)
theorem Cz.bind {Z good} {f : α → XP β} (h : CpAt Us e n good) (s : σ ≤ 1) (t : ∀ a σ', good a → σ' ≤ 1 → Cz Z Us σ' (f a) m) : Cz Z Us σ (e.bind f) (n + m) :=
  fun d K u k => (comp_bind _ _ _ _ _).2 (h σ d _ s (by omega) fun a σ' d' x y z => t a σ' x y d' K (by omega) k)
theorem Cz.fin {Z : β → List Tr → Prop} (f : α → β) (h : Cz (fun a => Z (f a)) Us σ e n) : Cz Z Us σ (e.bind fun a => .pure (f a)) n :=
  fun d _ u k => (comp_bind _ _ _ _ _).2 (h d _ u fun a => k (f a))
theorem Cz.test {c : Bool} {k : Unit → XP α} (x : c) (h : Cz Z Us σ (k ()) n) : Cz Z Us σ (test c k) n := by rwa [XP.test, if_pos x]
theorem Cz.sendS {c} {k : V → XP α} (s : Str) (w : List F) (x : w.length = m) (y : s ++ zero c = w.flatMap F.bytes) (h : Cz Z Us (max σ 1) (k w.toArray) n) :
    Cz Z Us σ (.send m c k) (m + n) := fun d K u v => by
  subst x
  refine ⟨by omega, s, by simpa [List.length_flatMap, Nat.mul_comm] using congrArg List.length y, ?_⟩
  rw [y, ← List.append_nil (w.flatMap _), show wl _ (_ ++ []) = w from wl_bytes w]
  exact h _ K (by omega) v
theorem Cz.send {k : V → XP α} (w : V) (x : w.size = m) (h : Cz Z Us (max σ 1) (k w) n) : Cz Z Us σ (.send m 0 k) (m + n) :=
  .sendS _ w.toList x (List.append_nil _) h
theorem Cz.round {b f0 f1} {k : V → XP α} (l : b ≤ 24 ∧ m < 1022 ∧ f1 ≤ m) (h : ∀ c : V, c.size = m → offSub c f0 f1 → Cz Z Us 0 (k c) n) :
    Cz Z Us σ (.round b m f0 f1 k) (16 + n) := fun d K u v => ⟨⟨by omega, l⟩, fun c x y => h c x y _ K (by omega) v⟩
theorem Cz.root {l lN} {k : Unit → XP α} (t : Tr) (x : t.l = l) (s : σ ≤ 1) (o : t.Ok) (h : Cz Z (Us ++ [t]) 2 (k ()) n) : Cz Z Us σ (.root l lN k) (32 + n) :=
  fun d K u v => ⟨⟨by omega, s⟩, t, o, x, h _ K (by omega) v⟩
theorem Cz.cols {j l nb N qs} {k : List Str → XP α} {t : Tr} (x : Us[j]? = some t) (y : t.l = l ∧ t.nb = nb ∧ t.N = N ∧ ∀ q ∈ qs, q < N)
    (h : Cz Z Us σ (k (qs.map t.at)) n) :
    Cz Z Us σ (.cols j l nb N qs k) (116 * qs.length + n) := fun d K u v => ⟨t, x, ⟨by omega, y⟩, h _ K (by omega) v⟩
end XP
namespace SealLevels
open XP _root_.Seal
noncomputable def tfv (x : F) : F := (tf_bij.2 x).choose
theorem tf_tfv (x) : tf (tfv x) = x := (tf_bij.2 x).choose_spec
def loc (m j t : ℕ) : ℕ := let e := m / 2 * 2; t / 4 + if j < e then 4 * e * (t % 4) + 4 * j else 16 * e + 4 * (t % 4)
def inv (m i : ℕ) : ℕ × ℕ := let e := m / 2 * 2; if i < 16 * e then (i % (4 * e) / 4, 4 * (i % 4) + i / (4 * e)) else (e, 4 * (i % 4) + (i - 16 * e) / 4)
theorem loc_inv : ∀ m < 17, ∀ j < m, ∀ t < 16, loc m j t < 16 * m ∧ inv m (loc m j t) = (j, t) := by decide +kernel
/-- The tree whose column q holds the words U q. -/
noncomputable def tree (v : Lv) (l : ℕ) (U : ℕ → ℕ → F) : Tr := ⟨l, v.n, 16 * v.w, fun q => (List.range (16 * v.w)).map fun i =>
  let z := inv (min 16 (v.w - 16 * (i / 256))) (i % 256); (tfv (U q (16 * (i / 256) + z.1))).bytes.getD z.2 0⟩
theorem tree_ok {v} (h : Fine v) (l U) : (tree v l U).Ok := ⟨h.n.2, by have := h.w; simp only [tree]; omega, by simp [tree]⟩
theorem tree_word (v l U q) {r} (h : r < v.w) : word v.w ((tree v l U).at q) r = U q r := by
  rw [← tf_tfv (U q r), ← F.ofNat_toNat (tfv _), ← val_bytes]
  refine congrArg (fun s => tf (.ofNat (val s))) (List.ext_getElem (by simp) fun t a b => ?_)
  obtain ⟨x, y⟩ := loc_inv (min 16 (v.w - (r - r % 16))) (by omega) (r % 16) (by omega) t (by simpa using b)
  rw [List.getElem_map, List.getElem_range, Nat.add_assoc]
  show List.getD _ (_ + loc _ _ _) 0 = _
  generalize loc _ _ _ = i at x y
  rw [Tr.at, fit_eq (by simp [tree]; omega), List.getD_append _ _ _ _ (by simp [tree]; omega), List.getD_eq_getElem _ _ (by simp [tree]; omega)]
  simp only [tree, List.getElem_map, List.getElem_range]
  rw [show 16 * ((16 * (r - r % 16) + i) / 256) = r - r % 16 by omega, show (16 * (r - r % 16) + i) % 256 = i by omega, y,
    show r - r % 16 + r % 16 = r by omega, List.getD_eq_getElem _ _ b]
theorem onto_fn {n} (x : Fin n → F) : ∃ w : V, w.size = n ∧ x = fun p => w[p.1]! := ⟨.ofFn x, by simp, funext fun p => (ofFn_get x p.2).symm⟩
theorem onto_nv {n : ℕ} (x : degreeLT F n) : ∃ w : V, w.size = n ∧ x = ⟨_, mem_degreeLT.2 (nv_deg n (w[·]!))⟩ :=
  ⟨tab n fun i => cf F i x, tab_size _ _, Subtype.ext ((nov_expand (mem_degreeLT.1 x.2)).trans (nv_congr fun _ l => (tab_get _ l).symm))⟩
theorem onto_cube {n} (x : Cube n → F) : ∃ w : V, w.size = 2 ^ n ∧ x = fun u => w[Nat.ofBits u]! :=
  ⟨.ofFn (x ∘ (cubeE n).symm), by simp, funext fun u => ((ofFn_get _ (Nat.ofBits_lt_two_pow u)).trans (congrArg x ((cubeE n).symm_apply_apply u))).symm⟩
theorem onto_g {n : ℕ} (g : B32[X]) (d : g.degree < (4 * n + 3 : ℕ)) : ∃ (s : Str) (w : List F), w.length = n + 1 ∧ s ++ zero 4 = w.flatMap F.bytes ∧
    g = ∑ i ∈ range (4 * n + 3), C (s32 (w.toArray[i / 4]!.toNat >>> (32 * (i % 4)))) * XB i := by
  let a := fun j => tfv (∑ l : Fin 4, cf B32 (4 * j + l) g • x4 l)
  have e : ∀ j (l : Fin 4), s32 ((a j).toNat >>> (32 * l.1)) = cf B32 (4 * j + l) g := fun j l => by rw [← x4_repr, tf_tfv, Basis.repr_sum_self]
  have z : (a n).toNat / 256 ^ 12 = 0 := Nat.eq_of_testBit_eq fun i => by
    rw [show 256 ^ 12 = 2 ^ (32 * 3) by norm_num, ← Nat.shiftRight_eq_div_pow, Nat.zero_testBit]
    by_cases l : i < 32
    · exact b2_inj ((tf32_repr _ ⟨i, l⟩).symm.trans (by rw [show s32 (_ >>> (32 * 3)) = cf B32 (4 * n + 3) g from e n 3, cf_ge d le_rfl]; simp [b2]))
    · rw [Nat.testBit_shiftRight, F.bit_toNat, F.bit_ge _ (by omega)]
  refine ⟨((List.range n).map a).flatMap F.bytes ++ le 12 (a n).toNat, (List.range (n + 1)).map a, by simp, ?_, (nov_expand d).trans (sum_congr rfl fun i m => ?_)⟩
  · rw [List.range_succ, List.map_append, List.flatMap_append, List.append_assoc]
    refine congrArg _ (Eq.trans ?_ (List.append_nil _).symm)
    rw [← le_val (a n).bytes, bytes_len, val_bytes, le_add 12 4, z]; rfl
  · have := mem_range.1 m
    rw [show ((List.range (n + 1)).map a).toArray[i / 4]! = a (i / 4) by simp [show i / 4 < n + 1 by omega], e _ ⟨i % 4, by omega⟩, Nat.div_add_mod]
variable {X : Type} {R : ℕ} (v : Lv) (κ : X ≃ Fin (2 ^ R) × Fin v.k)
/-- The columns of t are the rows of φ at the points. -/
def Hon (φ : X → F) (t : Tr) : Prop := (t.N = v.n ∧ t.nb = 16 * v.w) ∧ ∀ q, ∀ r < v.w, word v.w (t.at q) r = (nv v.k (tabN κ φ r)).eval (om q)
/-- x j accepts the table φ on tree number j after a true claim, at cost n. -/
def RunsC (x : ℕ → XP Claim → XP (List Tree)) (n : ℕ) : Prop := ∀ (Us : List Tr) cl (φ : X → F) m σ (Z : List Tree → List Tr → Prop),
  (∀ t Os cx ts, Hon v κ φ t → List.length ts = List.length Os → Z (⟨v.n, v.w, v.lm, v.H, cx⟩ :: ts) (Us ++ t :: Os)) → (∀ y, v.w ≤ (κ y).1 → φ y = 0) →
  (∀ t, CpAt (Us ++ [t]) cl m fun a => ∃ c, CR κ v.lm a c ∧ c.2.1 φ = c.2.2) → σ ≤ 1 → Cz Z Us σ (x Us.length cl) (m + n)
structure Small : Prop where
  g : v.gf ≤ 24 ∧ v.gz ≤ 24 ∧ v.gq ≤ 24
  n : 2 * v.np < 1022 ∧ v.t ≤ 50 ∧ v.t3 ≤ 20 ∧ v.lm ≤ 20 ∧ v.H ≤ 256
theorem lg_le' {n k} (x : n ≤ 2 ^ k) : lg n ≤ k := lg_eq n ▸ (Nat.clog_le_iff_le_pow one_lt_two).2 x
def Ms {O : Type} : PolyMultLevels.Proto O → Type
  | .send M _ => M
  | _ => Unit
def aft {O : Type} : (π : PolyMultLevels.Proto O) → Ms π → PolyMultLevels.Proto O
  | .send _ k, m => k m
  | π, _ => π
open PolyMultLevels BlockRowProofs in
/-- last_stage_complete, with its oracle named. -/
theorem last_named (L : Last B32 F) (h2 : 2 ≤ L.c) (Dom₀ : Finset B32) {Q : Type} [Fintype Q] {t : ℕ} (pts : Q → Fin t → B32) (hp : ∀ q i, pts q i ∈ Dom₀)
    (f : L.W × (Fin L.ν → Bool) → B32[X]) (hf : ∀ j, (f j).degree < L.H) (cl : Proto (Prop × Dual F (L.Words → F) × F))
    (hcl : cl.Complete fun c => c.1 ∧ c.2.1 (L.words (∑ r, Pi.single (L.idx r) fun u => PolyMultLevels.fold L.θ fun a => f ((r, a), u))) = c.2.2) :
    (aft (L.stage Dom₀ 0 0 0 0 0 0 pts cl) (⟨Dom₀, Subset.rfl⟩, fun x r => ∑ a, L.θ a * aeval (algebraMap B32 F x) (L.σ.asm fun u => f ((r, a), u)))).Complete
      fun o => o.1 := by
  choose g g1 g2 using BlockRowProofs.last_complete L h2 f hf
  refine fun s => ⟨_, (Proto.complete_bind _ _).2 (hcl.mono fun c hc =>
    (Proto.complete_bind _ _).2 ((cube_ok _ (c.2.1 ∘ₗ L.words) _ hc.2).mono fun o ho =>
    (Proto.complete_bind _ _).2 ((cube_ok _ o.2.1 _ ho).mono fun o' ho' =>
      ⟨⟨∑ u, eqw o'.1 u • ∑ r, eqw o.1 (L.idx r) • PolyMultLevels.fold L.θ fun a => f ((r, a), u),
        Submodule.sum_mem _ fun u _ => Submodule.smul_mem _ _ (Submodule.sum_mem _ fun r _ =>
          Submodule.smul_mem _ _ (mem_degreeLT.2 (fold_deg _ fun a => hf _)))⟩, fun ζ => ⟨_, fun γ =>
        ⟨⟨g s (fun r => eqw o.1 (L.idx r)) ζ γ, mem_degreeLT.2 (g1 ..)⟩, fun q =>
          ⟨hc.1, Eq.trans (congrArg _ ?_) ho', ?_, fun i => mem_filter.2 ⟨hp q i, g2 s _ ζ γ _⟩⟩⟩⟩⟩)))⟩
  · refine sum_congr rfl fun u _ => congrArg _ (Eq.symm ?_)
    simp only [Finset.sum_apply, smul_sum, Pi.smul_apply]
    rw [sum_comm]
    exact sum_congr rfl fun r _ => by
      rw [sum_eq_single (L.idx r) (fun b _ hb => by simp [hb]) (by simp), Pi.single_eq_same]
  · simp only [eval_finsetSum, eval_smul, smul_eq_mul, fold_eval]
theorem row_eq (lm H) (T : ℕ → F) (x : F) : ∑ a, x4 a * aeval x ((spl lm).asm fun u => ∑ j ∈ range H, C (x4.repr (T (2 ^ lm * j + Nat.ofBits u)) a) * XB j) =
    (nv (2 ^ lm * H) T).eval x := by
  have : ∀ u j, aeval x ((spl lm).b u : B32[X]) * aeval x (aeval (spl lm).sg (XB j)) = aeval x (Xp (2 ^ lm * j + Nat.ofBits u)) := fun u j => by
    rw [← map_mul, spl_b, ← comp_eq_aeval, show (spl lm).sg = (sP lm).map _ from rfl, ← map_comp, ← Polynomial.map_mul,
      ← Xp_split _ (Nat.ofBits_lt_two_pow u), aeval_map_algebraMap]
  rw [eval_nv, sum_mul_range, sum_comm, ← sum_ofBits]
  simp only [PolyMultLevels.Split.asm, ← smul_eq_C_mul, map_sum, map_mul, map_smul, mul_sum, mul_smul_comm, this]
  rw [sum_comm]
  refine sum_congr rfl fun u _ => sum_comm.trans (sum_congr rfl fun j _ => ?_)
  simp only [← smul_mul_assoc, ← sum_mul, x4.sum_repr]
attribute [local irreducible] passA Tr.at in
theorem last_done (h : Fine v) (s : Small v) (s' : v.gg ≤ 24 ∧ v.np + 2 ^ v.lm < 1022 ∧ v.k ≤ 8192 ∧ v.t ≤ 20) :
    RunsC v (lastκ v) (fun j cl => ((toX v).last j cl).bind fun a => .pure [(toX v).tree 0 a]) 7000 := by
  intro Us cl φ m σ Z hZ hφ hcl hσ
  refine Cz.fin _ ?_
  have n0 : 0 < v.n := Nat.zero_lt_of_lt h.n.1
  have k2 := h.k
  have mu := Nat.two_pow_pos v.lm
  have w6 : lg v.w ≤ 6 := lg_le' h.w.2
  obtain ⟨kn, k4⟩ : ∃ n, v.k = 4 * (n + 1) := by
    obtain ⟨n, e⟩ : 2 ^ 2 ∣ v.k := (pow_dvd_pow 2 h.lm).mul_right _
    exact ⟨n - 1, by omega⟩
  obtain ⟨g1, g2'⟩ := s
  let f : (lastL v h).W × Cube v.lm → B32[X] := fun i => ∑ j ∈ range v.H, C (x4.repr (tabN (lastκ v) φ i.1.1 (2 ^ v.lm * j + Nat.ofBits i.2)) i.1.2) * XB j
  have wf : (lastL v h).words (∑ r, Pi.single ((lastL v h).idx r) fun u => PolyMultLevels.fold x4 fun a => f ((r, a), u)) = φ := by
    funext ⟨⟨b, u⟩, j⟩
    show cf F j _ = _
    rw [Finset.sum_apply]
    by_cases l : Nat.ofBits b < v.w
    · have e : (lastL v h).idx ⟨_, l⟩ = b := (cubeE _).symm_apply_apply b
      rw [sum_eq_single ⟨_, l⟩ (fun r _ n => Pi.single_eq_of_ne (fun x => n ((lastL v h).idx.injective (x.symm.trans e.symm))) _) (by simp), e,
        Pi.single_eq_same, PolyMultLevels.fold, map_sum]
      refine Eq.trans ?_ (tabN_κ (lastκ v) φ ((b, u), j))
      refine Eq.trans ?_ (congrArg _ (lastκ_val v ((b, u), j)).2.symm)
      refine (sum_congr rfl fun a _ => ?_).trans (x4.sum_repr _)
      rw [C_mul', map_smul, cf_map, cf_sum, if_pos (show j.1 < v.H from j.2), Algebra.smul_def (R := B32), smul_eq_mul, mul_comm]; rfl
    · refine Eq.trans ?_ (hφ ((b, u), j) (not_lt.1 l)).symm
      rw [sum_eq_zero fun r _ => Pi.single_eq_of_ne (fun e => l (by
        rw [show b = _ from e]; exact (congrArg Fin.val ((cubeE _).apply_symm_apply ⟨r, lt_lg r.2⟩)).trans_lt r.2)) _]; simp
  have : Finite (Dual F ((lastL v h).Words → F)) := DFunLike.finite _
  have := Fintype.ofFinite {c : Prop × Dual F ((lastL v h).Words → F) × F // c.1 ∧ c.2.1 φ = c.2.2}
  have k := last_named (lastL v h) (by decide : 2 ≤ 4) (Dom v.n) (fun (q : Fin v.t → Hf) i => draw v.n (q i))
    (fun _ _ => draw_mem n0 _) f (fun _ => nov_deg _ _) (.coin 0 {c // c.1 ∧ c.2.1 φ = c.2.2} fun c => .done c.1) fun c => ⟨c.2.1, (congrArg c.1.2.1 wf).trans c.2.2⟩
  obtain ⟨t, t1, t4, ht⟩ : ∃ t : Tr, t.l = Us.length + 1 ∧ t.Ok ∧ Hon v (lastκ v) φ t :=
    ⟨tree v _ fun q r => (nv v.k (tabN (lastκ v) φ r)).eval (om q), rfl, tree_ok h _ _, ⟨rfl, rfl⟩, fun q r => tree_word _ _ _ _⟩
  generalize eU : (fun (x : B32) (r : Fin (lastL v h).w) => ∑ a, (lastL v h).θ a * aeval (algebraMap B32 F x) ((lastL v h).σ.asm fun u => f ((r, a), u))) = U at k
  have tw : ∀ q (r : Fin v.w), word v.w (t.at q) r = U (omB q) r := fun q r =>
    (ht.2 q r r.2).trans ((row_eq v.lm v.H _ _).symm.trans (congrFun (congrFun eU (omB q)) r))
  refine Cz.le (n := 32 + (16 + (v.np + (m + (18 * lg v.w + (18 * v.lm + (v.H + (16 + (2 ^ v.lm + (16 + (v.k / 4 + (16 + (116 * v.t + 0))))))))))))) ?_ (by omega)
  refine .root t t1 hσ t4 (.round ⟨g1.1, g2'.1, (by omega : v.np ≤ 2 * v.np)⟩ fun co (s1 : _ = 2 * v.np) off => ?_)
  obtain ⟨vv, k⟩ := k fun i => (toZ co[i.1]!, co[v.np + i]!)
  obtain ⟨vl, (s2 : _ = v.np), rfl⟩ := onto_fn vv
  refine .send vl s2 (.bind (hcl t) le_rfl ?_)
  rintro a σ ⟨c, ⟨c1, c2, c3⟩, c4⟩ hσ
  refine .bind (cs_sums _ _ c2 _ ((PolyMultLevels.Proto.complete_bind _ _).1 (k ⟨c, c1, c4⟩)) _) hσ ?_
  rintro _ σ ⟨o, ⟨rfl, e1⟩, k⟩ hσ
  refine .bind (cs_sums _ _ rfl _ ((PolyMultLevels.Proto.complete_bind _ _).1 k) _) hσ ?_
  rintro _ σ ⟨y, ⟨rfl, e2⟩, hh, k⟩ -
  obtain ⟨g, sg, rfl⟩ := onto_nv hh
  refine .send g sg (.test (beq_iff_eq.2 ?_) (.round ⟨g1.2.1, by decide⟩ fun z s3 oz => ?_))
  · obtain ⟨_, k⟩ := k (toZ 0)
    obtain ⟨_, k⟩ := k 0
    refine Eq.trans (Eq.symm ?_) (k fun _ => (0 : UInt64)).2.1
    rw [e2, ← c3]
    refine (mle_single _ _ _).trans ((LinearMap.congr_fun e1 _).trans ((mle_single (c.2.1 ∘ₗ (lastL v h).words) _ _).trans (congrArg c.2.1 (funext fun x => ?_))))
    have l := Nat.ofBits_lt_two_pow x.1.2
    rw [cellT, (lastκ_val _ _).1, (lastκ_val _ _).2, mod_of l, div_of l]
    show cf F x.2 (PolyMultLevels.eqw o.1 x.1.1 • PolyMultLevels.eqw y.1 x.1.2 • nv v.H _) = (eqt _ 1 (lg v.w))[_]! * _
    rw [eqt_N _ (Nat.ofBits_lt_two_pow _), map_smul, map_smul, nv, cf_sum, if_pos x.2.2]
    exact congrArg₂ _ (eqw_A o.1 _) (congrArg (· * _) (eqw_A y.1 _))
  have zz := toZ_off oz le_rfl one_pos
  obtain ⟨vv, k⟩ := k (toZ z[0]!)
  obtain ⟨vp, sp, rfl⟩ := onto_cube vv
  refine .send vp sp (.test (beq_iff_eq.2 ?_) (.round ⟨s'.1, s'.2.1, Nat.zero_le _⟩ fun ga (s4 : _ = v.np + 2 ^ v.lm) _ => ?_))
  · obtain ⟨_, k⟩ := k 0
    exact (dot_eq _ _ _).trans (((sum_congr rfl fun u _ => congrArg (· * _) ((eqw_A y.1 u).trans (eqt_N _ (Nat.ofBits_lt_two_pow u)).symm)).trans
      (sum_ofBits v.lm fun u => _ * vp[u]!)).symm.trans ((k fun _ => (0 : UInt64)).2.2.1.trans ((dot_Xt' _ _ _).trans (congrArg (eval · _) zz.symm)).symm))
  obtain ⟨⟨G, dG⟩, k⟩ := k (fun i => ga[i.1]!, novE _ fun i => ga[v.np + i]!)
  obtain ⟨s, gl, l1, l2, l3⟩ := onto_g (n := kn) G ((mem_degreeLT.1 dG).trans_eq (congrArg Nat.cast (by omega : v.k - 1 = _)))
  rw [show 4 * kn + 3 = v.k - 1 by omega] at l3
  refine .sendS s gl (by omega : _ = v.k / 4) l2 (.round ⟨g1.2.2, (by omega : (v.t + 1) / 2 < 1022), Nat.zero_le _⟩ fun qw _ _ => ?_)
  generalize gl.toArray = gw at l3
  subst l3
  have lt : ∀ q ∈ pts qw 0 v.t v.n, q < v.n := List.forall_mem_map.2 fun _ _ => Nat.mod_lt _ n0
  rw [show 116 * v.t = 116 * (pts qw 0 v.t v.n).length by rw [pts_len]]
  refine Cz.cols (t := t) (by simp) ⟨t1, ht.1.2, ht.1.1, lt⟩ (.test ?_ (.pure (hZ t [] _ [] ht rfl)))
  have g2 : ∀ x : Fin (2 ^ v.lm) → F, (∀ i, x i = ga[v.np + i]!) → PolyMultLevels.poly (novE _ x) = nv (2 ^ v.lm) fun i => ga[v.np + i]! := fun x e =>
    (poly_novE _).trans (nv_congr fun i l => (ofFn_get _ l).trans (e _))
  dsimp only [toX, XL.N, XL.k]
  generalize ea : co ++ vl ++ ga ++ _ ++ _ ++ z ++ _ = A
  have P : ∀ q < v.n, passA v.w v.lm v.H A q (t.at q) ↔ _ := fun q l => pass_iff (h := h) (a := A) (q := q) (vl := fun p => vl[p.1]!)
    (s := fun i => (toZ co[i.1]!, co[v.np + i]!)) (ρ := fun r => PolyMultLevels.eqw o.1 ((lastL v h).idx r)) (ζ := toZ z[0]!) (v' := fun u => vp[Nat.ofBits u]!)
    (γ := (fun i => ga[i.1]!, novE _ fun i => ga[v.np + i]!)) (U := U)
    (g := ∑ i ∈ range (v.k - 1), C (s32 (gw[i / 4]!.toNat >>> (32 * (i % 4)))) * XB i) (by rw [← ea]; simp [Lv.k] at k2 ⊢; omega)
    (fun i => by
      rw [← ea, toZ_off off i.1.zero_le i.2]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> iterate 4 rw [app_l _ (by simp only [Array.size_append, tab_size]; omega)]
      exacts [by rw [app_l _ (by simp only [Array.size_append, tab_size]; omega), app_l _ (by omega)], by rw [app_l _ (by simp only [Array.size_append, tab_size]; omega), app_l _ (by omega)],
        by rw [app_l _ (by simp only [Array.size_append, tab_size]; omega), app_r _ i (by omega)], app_r _ i (by simp only [Array.size_append, tab_size]; omega)])
    ((nv_congr fun i l => by
      rw [← ea]; iterate 4 rw [app_l _ (by simp only [Array.size_append, tab_size]; omega)]
      exact app_r _ _ (by simp only [Array.size_append, tab_size]; omega)).trans (g2 _ fun _ => rfl).symm)
    (by
      rw [g2 _ fun _ => rfl, zz, ← rem_eq]
      refine nv_congr fun i l => ?_
      rw [← ea]; iterate 3 rw [app_l _ (by simp only [Array.size_append, tab_size]; omega)]
      rw [app_r _ i (by simp only [Array.size_append, tab_size]; omega), tab_get _ l])
    (fun r => by
      rw [← ea, app_l _ (by simp only [Array.size_append, tab_size]; omega), app_l _ (by simp only [Array.size_append, tab_size]; omega), app_r _ r (by simp only [Array.size_append, tab_size]; omega), tab_get _ r.2, eqt_N _ (lt_lg r.2)]
      exact ((eqw_A o.1 _).trans (congrArg _ (congrArg Fin.val ((cubeE _).apply_symm_apply ⟨r, lt_lg r.2⟩)))).symm)
    (by rw [← ea, zz, app_l _ (by simp only [Array.size_append, tab_size]; omega), app_r _ 0 (by simp only [Array.size_append, tab_size]; omega)])
    (by
      rw [Polynomial.map_sum]
      refine sum_congr rfl fun i l => ?_
      beta_reduce
      rw [← ea, app_r _ i (by simp only [Array.size_append, tab_size]; omega), tab_get (n := 2 ^ v.lm * v.H - 1) _ (mem_range.1 l), Polynomial.map_mul, map_C, map_B]; rfl)
    fun r => (tw q r).symm
  refine List.all_eq_true.2 fun u m' => ?_
  obtain ⟨q, m, rfl⟩ := List.mem_map.1 (List.map_prod_left_eq_zip ▸ m' : u ∈ (pts qw 0 v.t v.n).map fun q => (q, t.at q))
  refine (P q (lt q m)).2 ?_
  obtain ⟨i, l, rfl⟩ := List.mem_map.1 m
  exact (mem_filter.1 ((k fun i => hf qw 0 i).2.2.2 ⟨i, List.mem_range.1 l⟩)).2
end SealLevels
end ByteValidator
