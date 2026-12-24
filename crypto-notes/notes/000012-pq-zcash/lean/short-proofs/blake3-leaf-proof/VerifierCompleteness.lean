import NovelBasisSoundness
import GameValue
open Finset Classical Polynomial
namespace LeafProofGame
set_option linter.unusedSectionVars false
set_option linter.deprecated false
/-! Completeness of the modelled verifier: with a valid witness the prover fails only the grinding checks. -/

variable {F : Type} [Field F] [Fintype F] [CharP F 2] {V : Type} [AddCommGroup V] [Module F V] {p : ℝ}

theorem plain_id {I : Type} [Fintype I] (f0 f1 a0 a1 : I → F) (x : F) :
    ∑ i, (f0 i + x * (f0 i + f1 i)) * (a0 i + x * (a0 i + a1 i))
      = ∑ i, f0 i * a0 i + x * (∑ i, (f0 i * a0 i + f1 i * a1 i) + ∑ i, (f0 i + f1 i) * (a0 i + a1 i))
        + x ^ 2 * ∑ i, (f0 i + f1 i) * (a0 i + a1 i) := by
  rw [← sum_add_distrib, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  exact sum_congr rfl fun i _ => by linear_combination (-(x * f1 i * a1 i)) * (two0 (F := F))

theorem plain_wins (L : ℕ) (ev : V →ₗ[F] F) (msg : ℕ → F → V) (hm : ∀ n y, ∃ h, ev (msg n h) = y) :
    ∀ k (z M : Cube k → F) (c : V) (K : Pt F k → V → Game), ∑ y, z y * M y = ev c →
    (∀ r c', mle r z * mle r M = ev c' → p ≤ val (K r c')) → p ≤ val (plain L msg k c K)
  | 0, z, M, c, K, h, hK => hK () c (by rw [sum_cube0] at h; rwa [mle0, mle0])
  | k + 1, z, M, c, K, h, hK => by
      obtain ⟨h0, e0⟩ := hm (2 * k) (∑ i, z (false, i) * M (false, i))
      obtain ⟨h2, e2⟩ := hm (2 * k + 1) (∑ i, (z (false, i) + z (true, i)) * (M (false, i) + M (true, i)))
      refine ge_rnd (h0, h2) fun x => plain_wins L ev msg hm k (fold x z) (fold x M) _ _ ?_
        fun r c' h' => hK _ _ (by simpa only [mleS] using h')
      rw [sum_cubeS] at h
      simp only [map_add, map_smul, smul_eq_mul, e0, e2, ← h]
      exact plain_id _ _ _ _ x

theorem folds_wins {P : Type} [Fintype P] (c : Code F P) (ev : V →ₗ[F] F) (msg : ℕ → F → V)
    (hm : ∀ n y, ∃ h, ev (msg n h) = y) :
    ∀ k (W A : Cube k → P → F) (v : V) (K : Pt F k → V → Game), ∑ r, ∑ p, W r p * A r p = ev v →
    (∀ r v', ∑ p, mle r (W · p) * mle r (A · p) = ev v' → p ≤ val (K r v')) → p ≤ val (folds c msg k v K)
  | 0, W, A, v, K, h, hK => hK () v (by rw [sum_cube0] at h; simpa only [mle0] using h)
  | k + 1, W, A, v, K, h, hK => by
      obtain ⟨h0, e0⟩ := hm (2 * k) (∑ i : Cube k × P, W (false, i.1) i.2 * A (false, i.1) i.2)
      obtain ⟨h2, e2⟩ := hm (2 * k + 1) (∑ i : Cube k × P,
        (W (false, i.1) i.2 + W (true, i.1) i.2) * (A (false, i.1) i.2 + A (true, i.1) i.2))
      refine ge_rnd (h0, h2) fun x => folds_wins c ev msg hm k (fun r p => fold x (W · p) r)
        (fun r p => fold x (A · p) r) _ _ ?_ fun r c' h' => hK _ _ (by simpa only [mleS] using h')
      rw [sum_cubeS] at h
      simp only [map_add, map_smul, smul_eq_mul, e0, e2, ← h]
      have := plain_id (I := Cube k × P) (fun i => W (false, i.1) i.2) (fun i => W (true, i.1) i.2)
        (fun i => A (false, i.1) i.2) (fun i => A (true, i.1) i.2) x
      rw [Fintype.sum_prod_type] at this
      refine this.trans ?_
      congr 3
      rw [Fintype.sum_prod_type]; simp only [sum_add_distrib]

theorem upd_ok {P : Type} [Fintype P] (c : Code F P) (f A w : P → F) (x gam) :
    ∑ p, f p * updA c A w x gam p = updC c (c.enc f) (∑ p, f p * A p) (∑ p, f p * w p) x gam := by
  have : ∀ i, c.enc f i = ∑ p, f p * c.gen i p := fun _ => rfl
  simp only [updA, updC, mul_add, sum_add_distrib, mul_sum, this, mul_left_comm (f _)]
  rw [sum_comm]

theorem enc_mle {P : Type} [Fintype P] (c : Code F P) {k} (r : Pt F k) (W : Cube k → P → F) :
    (fun i => mle r fun a => c.enc (W a) i) = c.enc fun p => mle r (W · p) := by
  funext i
  show ∑ a, eqw r a * ∑ p, W a p * c.gen i p = ∑ p, (∑ a, eqw r a * W a p) * c.gen i p
  simp only [mul_sum, sum_mul, mul_assoc]
  exact sum_comm

theorem mle_mem {P : Type} [Fintype P] (c : Code F P) {k} (r : Pt F k) (W : Cube k → P → F)
    (h : ∀ a, W a ∈ c.msgs) : (fun p => mle r (W · p)) ∈ c.msgs :=
  fun p hp => sum_eq_zero fun a _ => mul_eq_zero_of_right _ (h a p hp)

theorem query_wins {P : Type} [Fintype P] (c : Code F P) (hs : Nonempty (Fin c.t → Fin c.s)) (L) {M : Type} (K)
    (m : M) (h : ∀ x gam, p ≤ val (K m x gam)) : 1 / 2 ^ c.g * p ≤ val (query c L M K) := by
  refine le_trans ?_ (le_val_round (m, 0))
  have hc : (0 : ℝ) < Fintype.card ((Fin c.t → Fin c.s) × F) := by exact_mod_cast Fintype.card_pos
  rw [Fintype.sum_prod_type, Fintype.card_prod, Fintype.card_fin, le_div_iff₀ (by push_cast; positivity)]
  refine le_trans ?_ (single_le_sum (fun b _ => sum_nonneg fun _ _ => (val_mem _).1)
    (mem_univ (⟨0, by positivity⟩ : Fin (2 ^ c.g))))
  refine le_trans (le_of_eq ?_) (card_nsmul_le_sum univ _ p fun x _ => by simpa using h x.1 x.2)
  rw [card_univ, nsmul_eq_mul]; push_cast; field_simp

/-- The grinding bits of the levels from the one with schedule ks on. -/
def Sched.grind {m} (s : Sched F m) : List ℕ → ℕ
  | [] => (s.code []).g
  | k :: ks => (s.code (k :: ks)).g + s.grind ks

theorem tail_wins {m} (s : Sched F m) (hs : ∀ ks, Nonempty (Fin (s.code ks).t → Fin (s.code ks).s)) :
    ∀ ks (f A : Idx m ks → F) v, f ∈ (s.code ks).msgs → ∑ p, f p * A p = v →
    1 / 2 ^ s.grind ks ≤ val (tail s ks ((s.code ks).enc f) A v)
  | [], f, A, v, hf, h => (mul_one _).ge.trans <| query_wins _ (hs _) _ _ ⟨f, hf⟩ fun x gam =>
      plain_wins 1 LinearMap.id _ (fun _ y => ⟨y, rfl⟩) m f (updA (s.code []) A 0 x gam) _ _
        ((upd_ok _ f A 0 x gam).trans (by rw [h]; simp)) fun _ _ h' => (if_pos (by exact h')).ge
  | k :: ks, f, A, v, hf, h => by
      rw [Sched.grind, pow_add, ← one_div_mul_one_div]
      refine ge_rnd (fun a => (s.code ks).enc fun p => f (a, p)) fun ζ => query_wins _ (hs _) _ _
        (∑ p, f p * s.ood (k :: ks) ζ p) fun x gam => ?_
      refine folds_wins _ LinearMap.id _ (fun _ y => ⟨y, rfl⟩) k (fun a p => f (a, p))
        (fun c p => updA (s.code (k :: ks)) A (s.ood (k :: ks) ζ) x gam (c, p)) _ _ ?_ fun r v' h' => ?_
      · exact (Fintype.sum_prod_type (fun i : Cube k × Idx m ks =>
          f i * updA (s.code (k :: ks)) A (s.ood (k :: ks) ζ) x gam i)).symm.trans (h ▸ upd_ok _ f A _ x gam)
      · rw [enc_mle]
        exact tail_wins s hs ks _ _ _ (mle_mem _ r _ fun a p hp => hf (a, p) fun e => hp ((s.sup k ks a p).1 e)) h'

theorem pcs_wins {m} (s : Sched F m) (hs : ∀ ks, Nonempty (Fin (s.code ks).t → Fin (s.code ks).s)) (ks k0 pad)
    (W A : Cube k0 → Idx m ks → F) (G c) (hW : ∀ r, W r ∈ (s.code ks).msgs) (hG : G ∈ (s.code ks).msgs)
    (h : ip W A = evG G c) :
    1 / 2 ^ s.grind ks ≤ val (pcs s ks k0 pad (fun r => (s.code ks).enc (W r)) ((s.code ks).enc G) A c) := by
  refine folds_wins _ (evG G) _ (fun n y => ⟨y - ∑ p, G p * pad n p, sub_add_cancel _ _⟩) k0 W A _ _ h
    fun r c' h' => ge_rnd (∑ p, mle r (W · p) * c'.2 p, ∑ p, G p * mle r (A · p)) fun l => ?_
  have e : (fun i => mle r (fun a => (s.code ks).enc (W a) i) + l * (s.code ks).enc G i)
      = (s.code ks).enc ((fun p => mle r (W · p)) + l • G) := by
    rw [map_add, map_smul, ← enc_mle]; rfl
  dsimp only
  rw [e]
  apply tail_wins s hs _ _ _ _ (add_mem (mle_mem _ r W hW) (Submodule.smul_mem _ l hG))
  have h'' : _ = c'.1 + ∑ p, G p * c'.2 p := h'
  have e2 := lam_inner (fun p => mle r (W · p)) G (fun p => mle r (A · p)) c'.2 l
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  linear_combination e2 + l * h'' + (l * ∑ p, G p * c'.2 p) * (two0 (F := F))

theorem pcs0_wins {m} (s : Sched F m) (hs : ∀ ks, Nonempty (Fin (s.code ks).t → Fin (s.code ks).s)) (ks k0)
    (W A : Cube k0 → Idx m ks → F) (c) (hW : ∀ r, W r ∈ (s.code ks).msgs) (h : ip W A = c) :
    1 / 2 ^ s.grind ks ≤ val (pcs0 s ks k0 (fun r => (s.code ks).enc (W r)) A c) := by
  refine folds_wins _ LinearMap.id _ (fun _ y => ⟨y, rfl⟩) k0 W A _ _ (by exact h) fun r c' h' => ?_
  rw [enc_mle]
  exact tail_wins s hs _ _ _ _ (mle_mem _ r W hW) h'

theorem eqr_wins {J : Type} [Fintype J] (L : ℕ) (ev : V →ₗ[F] F) (msg : ℕ → F → V)
    (hm : ∀ n y, ∃ h, ev (msg n h) = y) (mu : J → F) :
    ∀ k (r : Pt F k) (a b c : J → Cube k → F) (v : V) (K : Pt F k → V → Game),
    ev v = mle r (fun x => ∑ l, mu l * (a l x * b l x + c l x)) →
    (∀ s v', ev v' = ∑ l, mu l * (mle s (a l) * mle s (b l) + mle s (c l)) → p ≤ val (K s v')) →
    p ≤ val (eqr L msg k r v K)
  | 0, r, a, b, c, v, K, h, hK => hK () v (by simpa only [mle0] using h)
  | k + 1, ⟨r, rr⟩, a, b, c, v, K, h, hK => by
      obtain ⟨h1, e1⟩ := hm (2 * k) (mle rr fun y => ∑ l, mu l * (a l (false, y) * (b l (false, y) + b l (true, y))
            + b l (false, y) * (a l (false, y) + a l (true, y)) + (c l (false, y) + c l (true, y))))
      obtain ⟨h2, e2⟩ := hm (2 * k + 1) (mle rr fun y => ∑ l, mu l * ((a l (false, y) + a l (true, y))
            * (b l (false, y) + b l (true, y))))
      refine ge_rnd (h1, h2) fun x => eqr_wins L ev msg hm mu k rr (fun l => fold x (a l)) (fun l => fold x (b l))
        (fun l => fold x (c l)) _ _ ?_ fun s v' h' => hK _ _ (by simpa only [mleS] using h')
      simp only [map_add, map_smul, smul_eq_mul, e1, e2, h]
      rw [mleS]
      simp only [mle, fold, mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun y _ => sum_congr rfl fun l _ => ?_
      linear_combination ((eqw rr y * mu l * r * (2 * a l (false, y) * b l (false, y)
        + a l (false, y) * b l (true, y) + a l (true, y) * b l (false, y)
        + a l (true, y) * b l (true, y) + c l (false, y) + c l (true, y)))) * (two0 (F := F))

theorem skip_ok {n} (node : Fin (n + 2) → F) (hn : Function.Injective node) {I : Type} [Fintype I]
    (w : I → F) (a b c : Fin (n + 2) → I → F) (h : ∀ i x, a i x * b i x = c i x) :
    ∃ R : Fin (n + 1) → F, ∀ z, van node z * ∑ k : Fin (n + 1), z ^ (k : ℕ) * R k
      = ∑ x, w x * ((∑ i, lag node i z * a i x) * (∑ i, lag node i z * b i x) + ∑ i, lag node i z * c i x) := by
  let ip : (Fin (n + 2) → F) → F[X] := fun f => ∑ i, Lagrange.basis univ node i * C (f i)
  have dip : ∀ f, (ip f).natDegree ≤ n + 1 := fun f =>
    natDegree_sum_le_of_forall_le _ _ fun i _ => le_trans (natDegree_mul_C_le _ _)
      (by rw [Lagrange.natDegree_basis hn.injOn (mem_univ _)]; simp)
  have eip : ∀ f z, (ip f).eval z = ∑ i, lag node i z * f i := fun f z => by
    simp [ip, eval_finset_sum, lag]
  have nip : ∀ i0 (f : Fin (n + 2) → F), ∑ i, lag node i (node i0) * f i = f i0 := fun i0 f => by
    rw [sum_eq_single i0, lag, Lagrange.eval_basis_self hn.injOn (mem_univ _), one_mul]
    · intro j _ hj; rw [lag, Lagrange.eval_basis_of_ne hj (mem_univ _), zero_mul]
    · simp
  let p : F[X] := ∑ x, C (w x) * (ip (a · x) * ip (b · x) + ip (c · x))
  have ep : ∀ z, p.eval z = ∑ x, w x * ((∑ i, lag node i z * a i x) *
      (∑ i, lag node i z * b i x) + ∑ i, lag node i z * c i x) := fun z => by
    simp only [p, eval_add, eval_mul, eval_finset_sum, eval_C, eip]
  have dp : p.natDegree ≤ 2 * (n + 1) :=
    natDegree_sum_le_of_forall_le _ _ fun x _ => le_trans (natDegree_C_mul_le _ _)
      (le_trans (natDegree_add_le _ _) (max_le (le_trans natDegree_mul_le
        (by have := dip (a · x); have := dip (b · x); omega)) (by have := dip (c · x); omega)))
  obtain ⟨q, hq⟩ : Lagrange.nodal univ node ∣ p := by
    refine Fintype.prod_dvd_of_coprime (pairwise_coprime_X_sub_C hn) fun i => dvd_iff_isRoot.mpr ?_
    rw [IsRoot, ep]
    refine sum_eq_zero fun x _ => ?_
    rw [nip i (a · x), nip i (b · x), nip i (c · x)]
    linear_combination w x * h i x + w x * c i x * (two0 (F := F))
  have dq : q.natDegree < n + 1 := by
    by_cases h0 : q = 0
    · simp [h0]
    rw [hq, natDegree_mul Lagrange.nodal_ne_zero h0, Lagrange.natDegree_nodal] at dp
    simp at dp; omega
  refine ⟨fun k => q.coeff k, fun z => ?_⟩
  rw [← ep, hq, eval_mul, Lagrange.eval_nodal, eval_eq_sum_range' dq, van,
    ← Fin.sum_univ_eq_sum_range (fun k => q.coeff k * z ^ k)]
  simp only [mul_comm (z ^ _)]

theorem piop_wins {Pos C : Type} [Fintype Pos] [AddCommGroup C] [Module F C] {k0} (R : Rel F Pos k0) (hR : R.Good)
    (L : ℕ) (one : C) (pad K zk) (evC : C →ₗ[F] F) (h1 : evC one = 1) (W) (hV : R.Valid W)
    (hW : ∀ r p, ∑ i, R.bits (W r p) i * R.β i = W r p) (hK : ∀ A c, ip W A = evC c → p ≤ val (K A c)) :
    p ≤ val (R.piop L one pad K zk) := by
  let E := Rel.ev (fun _ : Unit => W) (fun _ => evC) ()
  have hc : ∀ a, E (Rel.cst one a) = a := fun a => by
    simp only [E, Rel.ev, Rel.cst, LinearMap.coprod_apply, map_smul, h1, map_zero, smul_eq_mul, mul_one, add_zero]
  have hA : ∀ A, E (0, A) = ip W A := fun A => by
    simp only [E, Rel.ev, LinearMap.coprod_apply, map_zero, zero_add]; rfl
  have hm : ∀ ph n y, ∃ h, E (Rel.msg one pad ph n h) = y := fun ph n y =>
    ⟨y - E (pad ph n), by rw [Rel.msg, map_add, hc, sub_add_cancel]⟩
  have fin : ∀ r v wt c, v * mle (phi (phi r)) (R.sv W wt) = E c → p ≤ val (R.finalStep L one K r v wt c) :=
    fun r v wt c h => ge_round (R.sv W wt) fun σ => hK _ _ (by
      have h' : _ = evC c.1 + ip W c.2 := h
      rw [ip_add, R.ip_Ars hR _ _ hW, map_add, map_smul, h1, smul_eq_mul]
      linear_combination -h' - evC c.1 * (two0 (F := F)))
  refine ge_rnd () fun ρ => ?_
  obtain ⟨Rc, hRc⟩ := skip_ok R.node hR.node (eqw (R.rpt ρ)) (R.bt' R.MA W) (R.bt' R.MB W) (R.bt' R.MC W)
    fun i x => hV.1 _ _ _ _
  choose Rs hRs using fun k : Fin (R.n + 1) => hm 1 k (Rc k)
  refine ge_rnd Rs fun zz => eqr_wins _ E _ (hm 2) (fun l : Fin (R.Ln + 1) => (ρ ^ 2 ^ (R.nb + R.h)) ^ (l : ℕ)) _ _
    (R.tab R.MA R.Ma zz W) (R.tab R.MB R.Mb zz W) (R.tab R.MC R.Mc zz W) _ _ ?_ fun x c hx => ?_
  · have : R.Gam W ρ = 0 := sum_eq_zero fun l _ => mul_eq_zero_of_right _ (sum_eq_zero fun c _ =>
      mul_eq_zero_of_right _ (hV.2.1 l c))
    rw [Rel.mle_Phi, this, add_zero, ← hRc]
    simp only [map_smul, map_sum, smul_eq_mul, hRs]
  extract_lets rest
  have hrest : ∀ c l1, E c = ∑ l : Fin (R.Ln + 1), (ρ ^ 2 ^ (R.nb + R.h)) ^ (l : ℕ) *
      ((mle x (R.tab R.MA R.Ma zz W l) + l1 * E (pad 4 (2 * l))) *
       (mle x (R.tab R.MB R.Mb zz W l) + l1 * E (pad 4 (2 * l + 1))) + mle x (R.tab R.MC R.Mc zz W l)) →
      p ≤ val (rest c l1) := by
    intro c l1 hx
    refine ge_rnd (fun l => mle x (R.tab R.MA R.Ma zz W l) + l1 * E (pad 4 (2 * l)),
      fun l => mle x (R.tab R.MB R.Mb zz W l) + l1 * E (pad 4 (2 * l + 1))) fun α =>
      plain_wins _ E _ (hm 5) _ (R.zb W x) (R.Mvec zz α x) _ _ ?_ fun r c hr => ?_
    · generalize ρ ^ 2 ^ (R.nb + R.h) = μ at hx ⊢
      have l0 : ∀ j, mle x (R.ltab W j) = 0 := fun j => sum_eq_zero fun y _ => mul_eq_zero_of_right _ (by
        refine Fin.cases ?_ (fun l => hV.2.2.1 l _) j
        show W _ _ + _ = 0
        rw [hV.2.2.2]; linear_combination R.xx (lo (lo y)) * (two0 (F := F)))
      have g : ∀ M G (l : Fin R.Ln), ip W (R.gl G x l) = mle x (R.tab M G zz W l.succ) :=
        fun M G l => (R.mle_gl G _ x l).symm
      have g' : ∀ l : Fin R.Ln, ip W (R.glL x l) = 0 := fun l => (R.mle_glL _ x l).symm.trans (l0 l.succ)
      have gp := (R.mle_pub W x).symm.trans (l0 0)
      have eM : ∑ y, R.zb W x y * R.Mvec zz α x y = α * mle x (R.tab R.MA R.Ma zz W 0)
          + α ^ 2 * mle x (R.tab R.MB R.Mb zz W 0) + mle x (R.tab R.MC R.Mc zz W 0) := by
        simp only [Rel.mle_bit, Rel.Mvec, mul_sum, ← sum_add_distrib]
        exact sum_congr rfl fun _ _ => by ring
      rw [eM]
      simp only [Rel.alphaClaim, map_add, map_sum, map_smul, hc, hA, Rel.Ag, ip_add, ip_sum, ip_smul, smul_eq_mul,
        g R.MA R.Ma, g R.MB R.Mb, g R.MC R.Mc, g', hx]
      generalize R.tab R.MA R.Ma zz W = a
      generalize R.tab R.MB R.Mb zz W = b
      generalize R.tab R.MC R.Mc zz W = c
      have k1 : ∑ l : Fin (R.Ln + 1), μ ^ (l : ℕ) * ((mle x (a l) + l1 * E (pad 4 (2 * l))) *
            (mle x (b l) + l1 * E (pad 4 (2 * l + 1))) + mle x (c l))
          + ∑ l : Fin (R.Ln + 1), μ ^ (l : ℕ) * ((mle x (a l) + l1 * E (pad 4 (2 * l))) * (mle x (b l) + l1 * E (pad 4 (2 * l + 1))))
          + ∑ l : Fin (R.Ln + 1), (α ^ R.pw l 0 * (mle x (a l) + l1 * E (pad 4 (2 * l)) + l1 * E (pad 4 (2 * l)))
            + α ^ R.pw l 1 * (mle x (b l) + l1 * E (pad 4 (2 * l + 1)) + l1 * E (pad 4 (2 * l + 1))))
          = ∑ l : Fin (R.Ln + 1), (μ ^ (l : ℕ) * mle x (c l) + α ^ R.pw l 0 * mle x (a l)
            + α ^ R.pw l 1 * mle x (b l)) := by
        simp only [← sum_add_distrib]
        refine sum_congr rfl fun l _ => ?_
        linear_combination (μ ^ (l : ℕ) * ((mle x (a l) + l1 * E (pad 4 (2 * l))) * (mle x (b l) + l1 * E (pad 4 (2 * l + 1))))
          + α ^ R.pw l 0 * l1 * E (pad 4 (2 * l)) + α ^ R.pw l 1 * l1 * E (pad 4 (2 * l + 1))) * (two0 (F := F))
      rw [k1, Fin.sum_univ_succ]
      simp only [Fin.val_zero, Fin.val_succ, mul_zero, add_zero, Rel.pw_a, Rel.pw_b]
      generalize (∑ l : Fin R.Ln, _ : F) = S
      linear_combination -α ^ R.pw 0 2 * gp - S * (two0 (F := F))
    rw [Rel.mle_zb] at hr
    cases zk
    · exact fin _ _ _ _ (by rw [mul_comm]; exact hr)
    obtain ⟨m3, e3⟩ := hm 6 0 (mle (phi (phi r)) (R.sv W (R.mw x r)))
    refine ge_rnd m3 fun l2 => fin _ _ _ _ ?_
    have e4 : mle (phi (phi r)) (R.sv W (R.wt0 x r + l2 • R.mw x r))
        = mle (phi (phi r)) (R.sv W (R.wt0 x r)) + l2 * mle (phi (phi r)) (R.sv W (R.mw x r)) := by
      simp only [mle, Rel.sv, mul_sum, ← sum_add_distrib, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    rw [e4, map_add, map_smul, e3, smul_eq_mul]
    linear_combination hr
  cases zk
  · exact hrest c 0 (by simpa only [zero_mul, add_zero] using hx)
  generalize ρ ^ 2 ^ (R.nb + R.h) = μ at hx hrest
  obtain ⟨m1, e1⟩ := hm 3 0 (∑ l : Fin (R.Ln + 1), μ ^ (l : ℕ) * (mle x (R.tab R.MA R.Ma zz W l) * E (pad 4 (2 * l + 1))
    + mle x (R.tab R.MB R.Mb zz W l) * E (pad 4 (2 * l))))
  obtain ⟨m2, e2⟩ := hm 3 1 (∑ l : Fin (R.Ln + 1), μ ^ (l : ℕ) * (E (pad 4 (2 * l)) * E (pad 4 (2 * l + 1))))
  refine ge_rnd (m1, m2) fun l1 => hrest _ l1 ?_
  simp only [map_add, map_smul, smul_eq_mul, e1, e2, hx, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

variable {m k0 : ℕ} (s : Sched F m) (hs : ∀ ks, Nonempty (Fin (s.code ks).t → Fin (s.code ks).s)) (ks)
  (R : Rel F (Idx m ks) k0) (hR : R.Good) (W) (hV : R.Valid W) (mW : ∀ r, W r ∈ (s.code ks).msgs)
  (hW : ∀ r p, ∑ i, R.bits (W r p) i * R.β i = W r p)
include hs hR hV mW hW

/-- Completeness, hiding shape: the encoding of a valid witness is accepted with probability at least 2^-(grinding bits). -/
theorem iopZK_complete (pad pad8 G) (mG : G ∈ (s.code ks).msgs) :
    1 / 2 ^ s.grind ks ≤ val (iopZK s ks R pad pad8 (fun r => (s.code ks).enc (W r)) ((s.code ks).enc G)) :=
  piop_wins R hR _ _ pad _ true (evG G) (by simp [evG]) W hV hW fun A c h => pcs_wins s hs ks k0 pad8 W A G c mW mG h

/-- Completeness, plain shape. -/
theorem iop0_complete : 1 / 2 ^ s.grind ks ≤ val (iop0 s ks R fun r => (s.code ks).enc (W r)) :=
  piop_wins R hR _ _ _ _ false LinearMap.id rfl W hV hW fun A c h => pcs0_wins s hs ks k0 W A c mW h

#print axioms iopZK_complete
#print axioms iop0_complete
end LeafProofGame
