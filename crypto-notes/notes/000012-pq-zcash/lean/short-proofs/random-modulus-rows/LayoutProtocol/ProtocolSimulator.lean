import LayoutProtocol.SimulatorLinearPart
/-! Hiding for the protocol. -/
open Polynomial Finset Module
open scoped Classical
namespace ClaimLayer.LayerProofs
variable {F B K W L G V J I V' N N' Sy Bx E : Type} [Field F] [Field B] [Field K] [Algebra F B] [Algebra F K]
  [Algebra B K] [IsScalarTower F B K] [Fintype F] [Fintype B] [Fintype K] [Fintype W] [Fintype L] [Fintype V]
  [Fintype J] [Fintype I] [Fintype Sy] [Fintype Bx] [Fintype E] {s dd dl μ k₀ t' : ℕ}
variable {x : First B K W L G V s dd} {y : Layout F B J μ k₀} {a : Arith K W J I V' N N' Sy Bx dl}
  (P : Plan x y a E t')

lemma lin_onto (hμ : 1 ≤ μ) (hg : 2 ≤ finrank B K)
    (τ : K →ₗ[B] B) (l₀ : L) (κs : K) (hκ : ∀ l, τ (x.κ l * κs) = if l = l₀ then 1 else 0)
    (𝓘 : Finset W) (h𝓘 : ∀ i ∈ 𝓘, P.kind i = .cell) (iM : W) (hM : x.num iM = (none, l₀))
    (o : Coin1 K V s) (r : K × K × K) (hr : r.2.2 ∉ a.D 2) (θ : Theta F K) (ξ : K) (π₀ : Fin s → K) (aa : 𝓘 → B)
    (T : Finset B) (h1 : ∀ a ∈ T, (Mod o.1).eval (algebraMap B K a) ≠ 0)
    (h2 : CoprimeCoords x.κ τ κs o.1 π₀)
    (hT : Set.InjOn (fun z : B => aeval z y.σ) T) (t1 : #T ≤ μ * t')
    (t2 : #T + finrank F K ≤ k₀) (t3 : 2 * s + #T ≤ μ * k₀) (δ : W → B[X])
    (d1 : ∀ i, (δ i).degree < (μ * k₀ : ℕ)) (d2 : ∀ i, P.kind i = .zero → δ i = 0)
    (d3 : (CB y (a.γ r) δ).degree < t') (d4 : CB y (a.γ0 r) δ = 0) :
    ∃ g ∈ C0 P, (∀ Z, CB y (a.γ0 Z) g = 0) ∧ CB y (a.γ r) g = CB y (a.γ r) δ ∧
      view (AdjoinRoot.root _) (x.ψ o) (y.m θ.1) (y.R' 𝓘 iM (a.γ r + ξ • a.γ0 r) θ.1 aa) (piOf τ o.1 π₀) T g =
      view (AdjoinRoot.root _) (x.ψ o) (y.m θ.1) (y.R' 𝓘 iM (a.γ r + ξ • a.γ0 r) θ.1 aa) (piOf τ o.1 π₀) T δ := by
  have hm := theta_mult (K := K) y hμ
  rw [finrank_mul_finrank] at hm
  set R' := y.R' 𝓘 iM (a.γ r + ξ • a.γ0 r) θ.1 aa with hR
  set i' := (a.wN P.b₀).1 with hi'
  have ki : P.kind i' = .prime := (P.prime _).2 rfl
  have z0 : ∀ n : ℕ, (0 : B[X]).degree < n := fun n => by simp
  have ht := P.ht
  let g3 : W → B[X] := fun i => if P.kind i = .cell then Lagrange.interpolate T id fun z => (δ i).eval z else 0
  have a3 : ∀ i, (g3 i).degree < (μ * t' : ℕ) := fun i => by
    simp only [g3]
    split_ifs
    · exact deg_lt_mono (Lagrange.degree_interpolate_lt _ (tr T)) t1
    · exact z0 _
  have n3 : ∀ i, P.kind i ≠ .cell → g3 i = 0 := fun i h => if_neg h
  obtain ⟨m3, -, q3⟩ := silent P (g := g3) (fun i => deg_lt_mono (a3 i) (Nat.mul_le_mul_left _ ht))
    (fun i j _ => y.cmp_deg j _ _ (a3 i)) (fun i h => n3 i (by simp [h]))
    (fun i j h _ => by rw [n3 i (by simp [h]), cmp_zero]) (by rw [n3 i' (by simp [ki]), cmp_zero])
  obtain ⟨g4, m4, e4, w4, q4, c4⟩ := fixN P hr (deg_sub_lt d3 (quiet P m3 r)) ht
  replace m4 := (mem_C0 P).2 ⟨m4, w4⟩
  choose p5 p1 p2 p3 using fun i => phase0 P hμ hT fun z => ((δ - g3 - g4) i).eval z
  let g5 : W → B[X] := fun i => if P.kind i = .wide then p5 i else 0
  have n5 : ∀ i, P.kind i ≠ .wide → g5 i = 0 := fun i h => if_neg h
  have y5 : ∀ i, P.kind i = .wide → g5 i = p5 i := fun i h => if_pos h
  obtain ⟨m5, w5, q5⟩ := silent P (g := g5) (fun i => by
      by_cases h : P.kind i = .wide
      · rw [y5 i h]; exact deg_lt_mono (p1 i) (Nat.mul_le_mul_left _ (by omega))
      · rw [n5 i h]; exact z0 _)
    (fun i j h => by simp [n5 i (by simp [h]), cmp_zero]) (fun i h => n5 i (by simp [h]))
    (fun i j h h' => by rw [y5 i h, p3 i j h']) (by rw [n5 i' (by simp [ki]), cmp_zero])
  have e5 : CB y (a.γ r) g5 = 0 := by rw [no_cells P fun i h => n5 i (by simp [h]), w5, smul_zero]
  have hH := rd_R y 𝓘 iM (a.γ r + ξ • a.γ0 r) θ aa (δ - g3 - g4 - g5) 0
  rw [mul_zero, add_zero, comb_lin, show comb (a.γ r) _ = CB y (a.γ r) (δ - g3 - g4 - g5) from rfl,
    show comb (a.γ0 r) _ = CB y (a.γ0 r) (δ - g3 - g4 - g5) from rfl] at hH
  simp only [map_sub (CB _ _), e4, e5, d4, q3, q4, q5, sub_self, mul_zero, add_zero, eval_zero] at hH
  obtain ⟨p6, s1, s2, s3, s4⟩ := fixP P hμ hg θ (mul_ne_zero (Lg_ne a (p := a.ν) (z := co r 2) hr)
    (P.ζ.ne_zero P.b₀)) hT t2 hH fun z => ((δ - g3 - g4 - g5) i').eval z
  let g6 : W → B[X] := Pi.single i' p6
  have n6 : ∀ i, P.kind i ≠ .prime → g6 i = 0 := fun i h => Pi.single_eq_of_ne (fun e : i = i' => h (e ▸ ki)) _
  have y6 : g6 i' = p6 := Pi.single_eq_same _ _
  obtain ⟨m6, w6, q6⟩ := silent P (g := g6) (fun i => by
      by_cases h : P.kind i = .prime
      · rw [(P.prime i).1 h, y6]; exact s1
      · rw [n6 i h]; exact z0 _)
    (fun i j h => by simp [n6 i (by simp [h]), cmp_zero]) (fun i h => n6 i (by simp [h]))
    (fun i j h _ => by rw [n6 i (by simp [h]), cmp_zero]) (by rw [y6]; exact s2)
  have e6 : CB y (a.γ r) g6 = 0 := by rw [no_cells P fun i h => n6 i (by simp [h]), w6, smul_zero]
  have Rr : ∀ i, P.kind i ≠ .cell → P.kind i ≠ .wide → R' i = (if i' = i then y.β (a.wN P.b₀).2 *
      y.lift (rep F θ.1 (a.Lg 2 a.ν (co r 2) * P.ζ P.b₀)) else 0) + if i = iM then y.m θ.1 else 0 :=
    fun i h h' => by
    rw [hR, Layout.R', dif_neg fun e => h (h𝓘 i e), zero_add]
    congr 1
    · rw [sum_eq_single (a.wN P.b₀).2 (fun j _ hj => by
        rw [γ_row P r ξ h h', if_neg fun e => hj (congrArg Prod.snd e).symm, rep_zero]; simp [lift_eq]) (by simp),
        γ_row P r ξ h h']
      by_cases e : i' = i
      · rw [if_pos e, if_pos (show a.wN P.b₀ = (i, (a.wN P.b₀).2) from Prod.ext e rfl)]
      · rw [if_neg e, if_neg fun e' => e (congrArg Prod.fst e'), rep_zero]; simp [lift_eq]
    · split_ifs <;> simp
  set δ7 := δ - g3 - g4 - g5 - g6 with h7
  have d7 : ∀ i, (δ7 i).degree < (μ * k₀ : ℕ) := fun i =>
    deg_sub_lt (deg_sub_lt (deg_sub_lt (deg_sub_lt (d1 i) (m3.1.1 i)) (m4.1.1 i)) (m5.1.1 i)) (m6.1.1 i)
  choose idx hidx using P.masks
  choose M0 hM0 using fun l => pol_surj (d7 (idx l))
  have r0 : x.rows δ7 M0 = δ7 := funext fun i => by
    rcases e : x.num i with ⟨_ | b, l⟩
    · rw [show i = idx l from x.num.injective (by rw [e, hidx])]; simp [First.rows, hidx, hM0]
    · simp [First.rows, e]
  have key := mask_rows_hiding x P.masks τ l₀ κs hκ o π₀ T h1 h2 t3 (y.m θ.1) (hm.monic θ).ne_zero
    (fun z _ => no_root hm hg θ z) R' (fun i => by
      rw [degree_eq_natDegree (hm.monic θ).ne_zero, hm.deg]
      exact degree_le_of_natDegree_le (R'_deg y 𝓘 iM _ θ aa i))
    (fun i l e => by
      have k : P.kind i = .mask := (P.mask i).2 (by rw [e])
      rw [Rr i (by simp [k]) (by simp [k]), if_neg fun e' => by simp [e', k] at ki, zero_add]
      exact if_congr ⟨fun h => by rw [h, hM] at e; exact (congrArg Prod.snd e).symm,
        fun h => x.num.injective (by rw [e, hM, h])⟩ rfl rfl)
    δ7 0 (fun i => ⟨d7 i, z0 _⟩) (fun z hz i hi => by
      simp only [h7, Pi.sub_apply, eval_sub, Pi.zero_apply, eval_zero]
      rcases k : P.kind i with _ | _ | _ | _ | _
      · rw [c4 i k, n5 i (by simp [k]), n6 i (by simp [k]), show g3 i = _ from if_pos k,
          show eval z _ = _ from Lagrange.eval_interpolate_at_node (v := id) (fun z => (δ i).eval z) (tr T) hz]
        simp
      · rw [y5 i k, p2 i z hz, n6 i (by simp [k])]; simp
      · rw [(P.prime i).1 k, y6, s3 z hz]; simp [hi']
      · exact absurd ((P.mask i).1 k) hi
      · simp [d2 i k, m3.1.2.zero i k, m4.1.2.zero i k, m5.1.2.zero i k, m6.1.2.zero i k])
    (by
      have : ∑ i, R' i * g6 i = R' i' * p6 := by
        rw [sum_eq_single i' (fun i _ h => by rw [show g6 i = 0 from Pi.single_eq_of_ne h _, mul_zero]) (by simp), y6]
      simp only [Pi.zero_apply, sub_zero, h7, Pi.sub_apply _ g6, mul_sub _ _ (g6 _), sum_sub_distrib]
      rw [this, Rr i' (by simp [ki]) (by simp [ki]), if_pos rfl, add_mul, ← sub_sub]
      refine dvd_sub s4 ?_
      split_ifs <;> simp)
    fun v => v = view (AdjoinRoot.root _) (x.ψ o) (y.m θ.1) R' (piOf τ o.1 π₀) T δ7
  obtain ⟨M, e8⟩ : ∃ M : L → Fin (μ * k₀) → B,
      view (AdjoinRoot.root _) (x.ψ o) (y.m θ.1) R' (piOf τ o.1 π₀) T (x.rows 0 M) =
      view (AdjoinRoot.root _) (x.ψ o) (y.m θ.1) R' (piOf τ o.1 π₀) T δ7 := by
    by_contra h
    rw [Pr_false fun M e => h ⟨M, e⟩, Pr, div_eq_zero_iff, Nat.cast_eq_zero, Nat.cast_eq_zero, card_eq_zero,
      eq_empty_iff_forall_notMem] at key
    exact key.elim (fun k => k M0 (by simp only [mem_filter, mem_univ, r0, and_self])) Fintype.card_ne_zero
  have n8 : ∀ i, P.kind i ≠ .mask → x.rows 0 M i = 0 := fun i h => by
    rcases e : x.num i with ⟨_ | b, l⟩
    · exact absurd ((P.mask i).2 (by rw [e])) h
    · simp [First.rows, e]
  obtain ⟨m8, w8, q8⟩ := silent P (g := x.rows 0 M) (fun i => by
      rw [First.rows]
      cases (x.num i).1
      exacts [pol_deg _, z0 _])
    (fun i j h => by simp [n8 i (by simp [h]), cmp_zero]) (fun i h => n8 i (by simp [h]))
    (fun i j h _ => by rw [n8 i (by simp [h]), cmp_zero]) (by rw [n8 i' (by simp [ki]), cmp_zero])
  have e8' : CB y (a.γ r) (x.rows 0 M) = 0 := by rw [no_cells P fun i h => n8 i (by simp [h]), w8, smul_zero]
  refine ⟨g3 + g4 + g5 + g6 + x.rows 0 M, add_mem (add_mem (add_mem (add_mem m3 m4) m5) m6) m8,
    fun Z => by simp [q3, q4, q5, q6, q8], by simp [e4, e5, e6, e8'], ?_⟩
  rw [view_add, e8, ← view_add]
  congr 1
  rw [h7]; abel

lemma base_Q {f : W → B[X]} (h : ∀ i, P.kind i ≠ .cell → f i = 0) (r : K × K × K) : CB y (a.γ0 r) f = 0 :=
  no_Q (fun q b => by rw [h _ (by rcases slot_kind P (some q, b) with e | e <;> simp [e]), cmp_zero]) r

lemma keep (n : Inner F K W J I V' dl) (hn : a.Gives n) {f : W → B[X]} (hf : ∀ i, (f i).degree < (μ * k₀ : ℕ))
    {g : W → B[X]} (hg : g ∈ CG P) : (∀ i, ((f + g) i).degree < (μ * k₀ : ℕ)) ∧
      (∀ ι, n.lhs ι (y.pp (f + g)) = n.lhs ι (y.pp f)) ∧ n.c0 (y.pp (f + g)) = n.c0 (y.pp f) := by
  have d : ∀ i, ((f + g) i).degree < (μ * k₀ : ℕ) := fun i => deg_add_lt (hf i) (hg.1 i)
  refine ⟨d, fun ι => ?_, ?_⟩
  · rw [pp_eq y d, pp_eq y hf, hn.lhs]
    refine sum_congr rfl fun p _ => ?_
    rw [← sym_add P (a.cellRow (fun i => y.cmp (f i)) p) (cellRow_lt P hg.2.cell p)]
    simp only [Arith.cellRow]
    cases a.cell p <;> simp [Arith.row, cmp_add]
  · rw [hn.c0, hn.c0, pp_eq y d, pp_eq y hf, ← SUM_eq, map_add, SUM_eq, SUM_eq, hg.2.sum, add_zero]

lemma c0_zero {n : Inner F K W J I V' dl} (hn : a.Gives n) {f : W → B[X]} (hf : P.Holds n f) : n.c0 (y.pp f) = 0 := by
  rw [hn.c0, pp_eq y hf.deg]
  exact sum_eq_zero fun r _ => by rw [← CB_γ0, base_Q P hf.off]; exact (PS a r).map_zero

lemma starts {n : Inner F K W J I V' dl} (hn : a.Gives n) {f : W → B[X]} (hf : P.Holds n f) (l : V' → K)
    (r : K × K × K) : P.Starts n l r f :=
  ⟨hf.deg, fun i k => hf.off i (by simp [k]), by rw [pp_eq y hf.deg, hn.γ0]; exact base_Q P hf.off r,
    by simp only [c0_zero P hn hf, zero_add, hf.wit _]⟩

theorem honest_rows (n : Inner F K W J I V' dl) (hn : a.Gives n) (f : W → B[X]) (hf : P.Holds n f) (M : P.Tape) :
    (∀ i, (f i + pol (M.1 i)).degree < (μ * k₀ : ℕ)) ∧ n.Wit (y.pp fun i => f i + pol (M.1 i)) ∧
      n.c0 (y.pp fun i => f i + pol (M.1 i)) = 0 :=
  let ⟨a, b, c⟩ := keep P n hn hf.deg (g := fun i => pol (M.1 i)) ⟨fun i => pol_deg _, M.2⟩
  ⟨a, fun ι => (b ι).trans (hf.wit ι), c.trans (c0_zero P hn hf)⟩

lemma Φ_eq {n : Inner F K W J I V' dl} (hn : a.Gives n) {f : W → B[X]} (hf : ∀ i, (f i).degree < (μ * k₀ : ℕ))
    (l : V' → K) (u v w : K) :
    n.Φ (y.pp f) l u v w = a.fin l (u, v, w) (CB y (a.γ (u, v, w)) f) (CB y (a.γ0 (u, v, w)) f) := by
  rw [CB_γ, CB_γ0, ← pp_eq y hf]; exact hn.Φ _ l (u, v, w)

lemma Φ_add {n : Inner F K W J I V' dl} (hn : a.Gives n) {f g : W → B[X]} (hf : ∀ i, (f i).degree < (μ * k₀ : ℕ))
    (hg : g ∈ C0 P) (l : V' → K) (u v w : K) :
    n.Φ (y.pp (f + g)) l u v w = n.Φ (y.pp f) l u v w + a.Ψ (u, v, w) (CB y (a.γ0 (u, v, w)) g) := by
  rw [Φ_eq hn (f := f + g) fun i => deg_add_lt (hf i) (hg.1.1 i), Φ_eq hn hf, map_add, map_add, Arith.fin, Arith.fin,
    sym_add P _ (quiet P hg _), add_assoc]
  exact congrArg _ ((PS a _).map_add _ _)

theorem zero_knowledge_sim (n : Inner F K W J I V' dl) (hn : a.Gives n) (hμ : 1 ≤ μ) (hg : 2 ≤ finrank B K)
    (τ : K →ₗ[B] B) (l₀ : L) (κs : K) (hκ : ∀ l, τ (x.κ l * κs) = if l = l₀ then 1 else 0)
    (𝓘 : Finset W) (h𝓘 : ∀ i ∈ 𝓘, P.kind i = .cell) (iM : W) (hM : x.num iM = (none, l₀))
    (o : Coin1 K V s) (l : V' → K) (r : K × K × K) (hr : ∀ i, co r i ∉ n.D i) (c : Coin6 F B K 𝓘 s)
    (T : Finset B) (h1 : ∀ a ∈ T, (Mod o.1).eval (algebraMap B K a) ≠ 0)
    (h2 : CoprimeCoords x.κ τ κs o.1 c.1.2.2)
    (hT : Set.InjOn (fun z : B => aeval z y.σ) T) (t1 : #T ≤ μ * t')
    (t2 : #T + finrank F K ≤ k₀) (t3 : 2 * s + #T ≤ μ * k₀)
    (f f' : W → B[X]) (hf : P.Holds n f) (hf' : P.Starts n l r f')
    (Ev : ((K → K) × (K → K) × (K → K)) × (K[X] × K[X]) × (Rg o.1 × B[X] × (T → W → B)) → Prop) :
    Pr (fun M : P.Tape => Ev (fullView x y n τ 𝓘 iM o l r c T fun i => f i + pol (M.1 i))) =
    Pr (fun M : P.Tape => Ev (fullView x y n τ 𝓘 iM o l r c T fun i => f' i + pol (M.1 i))) := by
  replace hf := starts P hn hf l r
  obtain ⟨r₁, r₂, r₃⟩ := r
  have hD := hn.D
  rw [hD] at hr
  set FV := fullView x y n τ 𝓘 iM o l (r₁, r₂, r₃) c T with hFV
  have cb : ∀ (γ : W → J → K) {f : W → B[X]}, (∀ i, (f i).degree < (μ * k₀ : ℕ)) → comb γ (y.pp f) = CB y γ f :=
    fun γ f hf => by rw [pp_eq y hf]; rfl
  have step : ∀ {f f' g : W → B[X]}, (∀ i, (f i).degree < (μ * k₀ : ℕ)) → (∀ i, (f' i).degree < (μ * k₀ : ℕ)) →
      g ∈ C0 P → FV f = FV f' → FV (f + g) = FV (f' + g) := fun {f f' g} d d' hg e => by
    simp only [hFV, fullView, Prod.mk.injEq, funext_iff, cb _ d, cb _ d'] at e
    simp only [hFV, fullView, Prod.mk.injEq, funext_iff, Φ_add P hn d hg, Φ_add P hn d' hg, sum_add_distrib,
      cb _ (f := f + g) fun i => deg_add_lt (d i) (hg.1.1 i), cb _ (f := f' + g) fun i => deg_add_lt (d' i) (hg.1.1 i),
      map_add, view_add, e, implies_true, and_self]
  obtain ⟨gN, mN, eN, -, qN, -⟩ := fixN P (r := (r₁, r₂, r₃)) (hr 2) (u := CB y (a.γ (r₁, r₂, r₃)) (f - f'))
    (comb_deg _ fun i j => y.cmp_deg j _ _ (deg_sub_lt (hf.deg i) (hf'.deg i))) le_rfl
  have main : ∀ g ∈ CG P, ∃ g₀ ∈ C0 P, FV (f + g) = FV (f' + (g + gN) + g₀) := fun g hg => by
    obtain ⟨u1, u2, u3⟩ := keep P n hn hf.deg hg
    obtain ⟨v1, v2, v3⟩ := keep P n hn hf'.deg (add_mem hg mN)
    set A := f + g with hA
    set A' := f' + (g + gN) with hA'
    have ev : CB y (a.γ (r₁, r₂, r₃)) A = CB y (a.γ (r₁, r₂, r₃)) A' := by
      simp only [hA, hA', map_add, eN, map_sub]; ring
    have ev0 : CB y (a.γ0 (r₁, r₂, r₃)) A = CB y (a.γ0 (r₁, r₂, r₃)) A' := by
      have a1 := hf.v0
      have a2 := hf'.v0
      rw [cb _ hf.deg, hn.γ0] at a1
      rw [cb _ hf'.deg, hn.γ0] at a2
      simp only [hA, hA', map_add, qN, a1, a2, add_zero]
    obtain ⟨P₁, d1, e1⟩ := sum_poly (n.D 1) fun b => sum_poly (n.D 2) fun c => n.deg0 (y.pp A) l b c
    obtain ⟨P₂, d2, e2⟩ := sum_poly (n.D 2) fun c => n.deg1 (y.pp A) l r₁ c
    obtain ⟨P₃, d3, e3⟩ := n.deg2 (y.pp A) l r₁ r₂
    obtain ⟨Q₁, d1', e1'⟩ := sum_poly (n.D 1) fun b => sum_poly (n.D 2) fun c => n.deg0 (y.pp A') l b c
    obtain ⟨Q₂, d2', e2'⟩ := sum_poly (n.D 2) fun c => n.deg1 (y.pp A') l r₁ c
    obtain ⟨Q₃, d3', e3'⟩ := n.deg2 (y.pp A') l r₁ r₂
    rw [hn.dg] at d1 d2 d3 d1' d2' d3'
    have s1 : ∑ z ∈ a.D 0, (P₁ - Q₁).eval z = 0 := by
      simp only [← hD, eval_sub, sum_sub_distrib, e1, e1', n.grid, u3, v3, u2, v2, hf.sum, hf'.sum, sub_self]
    have s2 : ∑ z ∈ a.D 1, (P₂ - Q₂).eval z = (P₁ - Q₁).eval r₁ := by
      simp only [← hD, eval_sub, sum_sub_distrib, e1, e1', e2, e2']
    have s3 : ∑ z ∈ a.D 2, (P₃ - Q₃).eval z = (P₂ - Q₂).eval r₂ := by
      simp only [← hD, eval_sub, sum_sub_distrib, e3, e3', e2, e2']
    have s4 : (P₃ - Q₃).eval r₃ = 0 := by rw [eval_sub, e3, e3', Φ_eq hn u1, Φ_eq hn v1, ev, ev0, sub_self]
    have l1 : a.Lg 0 (a.o 0) r₁ ≠ 0 := Lg_ne a (hr 0)
    have l2 : a.Lg 1 (a.o 1) r₂ ≠ 0 := Lg_ne a (hr 1)
    have dL : ∀ i (c : K), (C c * Lagrange.basis (a.D i) id (a.o i)).natDegree ≤ 5 * (#(a.D i) - 1) := fun i c => by
      refine (natDegree_C_mul_le _ _).trans ?_
      rw [Lagrange.natDegree_basis (Set.injOn_id _) (a.ho i)]; omega
    have eL : ∀ i z, (Lagrange.basis (a.D i) id (a.o i)).eval z = a.Lg i (a.o i) z := fun _ _ => rfl
    generalize hΔ1 : P₁ - Q₁ = Δ₁ at s1 s2
    generalize hΔ2 : P₂ - Q₂ = Δ₂ at s2 s3
    generalize hΔ3 : P₃ - Q₃ = Δ₃ at s3 s4
    set π₁ := Δ₁ - C (Δ₁.eval r₁ / a.Lg 0 (a.o 0) r₁) * Lagrange.basis (a.D 0) id (a.o 0) with h₁
    set π₂ := C (a.Lg 0 (a.o 0) r₁)⁻¹ * (Δ₂ - C (Δ₂.eval r₂ / a.Lg 1 (a.o 1) r₂) *
      Lagrange.basis (a.D 1) id (a.o 1)) with h₂
    set π₃ := C (a.Lg 0 (a.o 0) r₁ * a.Lg 1 (a.o 1) r₂)⁻¹ * Δ₃ with h₃
    have z1 : π₁.eval r₁ = 0 := by simp only [h₁, eval_sub, eval_mul, eval_C, eL]; field_simp; ring
    have z2 : π₂.eval r₂ = 0 := by simp only [h₂, eval_sub, eval_mul, eval_C, eL]; field_simp; ring
    have w2 : ∑ z ∈ a.D 1, π₂.eval z = (a.Lg 0 (a.o 0) r₁)⁻¹ * (Δ₁.eval r₁ - Δ₂.eval r₂ / a.Lg 1 (a.o 1) r₂) := by
      simp only [h₂, eval_sub, eval_mul, eval_C, eL, ← mul_sum, sum_sub_distrib, s2, sum_Lg, mul_one]
    have w3 : ∑ z ∈ a.D 2, π₃.eval z = (a.Lg 0 (a.o 0) r₁ * a.Lg 1 (a.o 1) r₂)⁻¹ * Δ₂.eval r₂ := by
      simp only [h₃, eval_mul, eval_C, ← mul_sum, s3]
    obtain ⟨g2, m2, -, c2, q2, eΨ⟩ := fixQ P (r₁, r₂, r₃) ![π₁, π₂, π₃] (fun i => by
        fin_cases i
        · exact (natDegree_sub_le _ _).trans (max_le (hΔ1 ▸ (natDegree_sub_le _ _).trans (max_le d1 d1')) (dL 0 _))
        · exact (natDegree_C_mul_le _ _).trans ((natDegree_sub_le _ _).trans
            (max_le (hΔ2 ▸ (natDegree_sub_le _ _).trans (max_le d2 d2')) (dL 1 _)))
        · exact (natDegree_C_mul_le _ _).trans (hΔ3 ▸ (natDegree_sub_le _ _).trans (max_le d3 d3')))
      (fun i => by
        fin_cases i
        · exact z1
        · exact z2
        · show π₃.eval r₃ = 0
          rw [h₃, eval_mul, s4, mul_zero])
    replace m2 := m2 (by
        rw [Fin.sum_univ_three]
        show ∑ z ∈ a.D 0, π₁.eval z + ∑ z ∈ a.D 1, π₂.eval z + ∑ z ∈ a.D 2, π₃.eval z = 0
        rw [w2, w3]
        simp only [h₁, eval_sub, eval_mul, eval_C, eL, ← mul_sum, sum_sub_distrib, s1, sum_Lg]
        field_simp; ring)
    replace eΨ : ∀ u v w, a.Ψ (u, v, w) (CB y (a.γ0 (u, v, w)) g2) =
      a.Lg 1 (a.o 1) v * a.Lg 2 (a.o 2) w * π₁.eval u + a.Lg 0 (a.o 0) u * a.Lg 2 (a.o 2) w * π₂.eval v +
        a.Lg 0 (a.o 0) u * a.Lg 1 (a.o 1) v * π₃.eval w := eΨ
    obtain ⟨g', m', q', c', vw⟩ := lin_onto P hμ ‹_› τ l₀ κs hκ 𝓘 h𝓘 iM hM o (r₁, r₂, r₃) (hr 2) c.1.1 c.1.2.1 c.1.2.2
      c.2 T h1 h2 hT t1 t2 t3 (A - A' - g2) (fun i => deg_sub_lt (deg_sub_lt (u1 i) (v1 i)) (m2.1.1 i))
      (fun i k => by simp [hA, hA', hf.off i k, hf'.off i k, mN.2.zero i k, m2.1.2.zero i k])
      (by simp [ev, c2]) (by simp [ev0, q2])
    have m0 := add_mem m2 m'
    refine ⟨g2 + g', m0, ?_⟩
    simp only [hFV, fullView, Prod.mk.injEq, funext_iff, Φ_add P hn v1 m0, sum_add_distrib, cb _ u1,
      cb _ (f := A' + (g2 + g')) fun i => deg_add_lt (v1 i) (m0.1.1 i), map_add, q', add_zero, eΨ, hn.γ, hn.γ0,
      ← e1, ← e1', c', c2, q2, map_sub, ev, ev0]
    simp only [← e2, ← e2']
    simp only [← e3, ← e3', hD, ← sum_mul, ← mul_sum, sum_Lg, mul_one, one_mul, w2, w3, z1, z2]
    refine ⟨⟨fun z => ?_, fun z => ?_, fun z => ?_⟩, by simp, ?_⟩
    · rw [h₁, eq_add_of_sub_eq hΔ1]
      simp only [eval_add, eval_sub, eval_mul, eval_C, eL]; field_simp; ring
    · rw [h₂, eq_add_of_sub_eq hΔ2]
      simp only [eval_add, eval_sub, eval_mul, eval_C, eL]; field_simp; ring
    · rw [h₃, eq_add_of_sub_eq hΔ3]
      simp only [eval_add, eval_mul, eval_C]; field_simp; ring
    · rw [← add_assoc, view_add (f := A' + g2), vw, ← view_add]
      congr 1
      abel
  let pl : (W → Fin (μ * k₀) → B) →+ (W → B[X]) := .mk' (fun M i => pol (M i)) fun M M' => funext fun i => pol_add _ _
  let H : AddSubgroup (W → Fin (μ * k₀) → B) := (CG P).comap pl
  let p : H →+ (W → B[X]) := pl.comp H.subtype
  have pm : ∀ M : H, p M ∈ CG P := fun M => M.2
  have ps : ∀ g ∈ CG P, ∃ M, p M = g := fun g hg => by
    choose M hM using fun i => pol_surj (hg.1 i)
    obtain rfl : pl M = g := funext hM
    exact ⟨⟨M, hg⟩, rfl⟩
  obtain ⟨nN, rfl⟩ := ps gN mN
  let e : P.Tape ≃ H := Equiv.subtypeEquivRight fun M => ⟨fun h => ⟨fun i => pol_deg _, h⟩, fun h => h.2⟩
  have fin := law_shift ((C0 P).comap p) (fun M => FV (f + p M))
    (fun M => FV (f' + p M)) nN (fun M => by
      obtain ⟨g₀, h0, e⟩ := main _ (pm M)
      obtain ⟨M₀, rfl⟩ := ps g₀ h0.1
      refine ⟨M₀, h0, fun g hg => ?_⟩
      have := step (f' := f' + (p M + p nN) + p M₀) (keep P n hn hf.deg (pm M)).1
        (fun i => deg_add_lt ((keep P n hn hf'.deg (add_mem (pm M) mN)).1 i) (h0.1.1 i)) hg e
      simpa only [map_add, add_assoc] using this) Ev
  rw [← Pr_equiv e, ← Pr_equiv e] at fin
  exact fin

theorem zero_knowledge_form (n : Inner F K W J I V' dl) (hn : a.Gives n) (hμ : 1 ≤ μ) (hg : 2 ≤ finrank B K)
    (τ : K →ₗ[B] B) (l₀ : L) (κs : K) (hκ : ∀ l, τ (x.κ l * κs) = if l = l₀ then 1 else 0)
    (𝓘 : Finset W) (h𝓘 : ∀ i ∈ 𝓘, P.kind i = .cell) (iM : W) (hM : x.num iM = (none, l₀))
    (o : Coin1 K V s) (l : V' → K) (r : K × K × K) (hr : ∀ i, co r i ∉ n.D i) (c : Coin6 F B K 𝓘 s)
    (T : Finset B) (h1 : ∀ a ∈ T, (Mod o.1).eval (algebraMap B K a) ≠ 0)
    (h2 : CoprimeCoords x.κ τ κs o.1 c.1.2.2)
    (hT : Set.InjOn (fun z : B => aeval z y.σ) T) (t1 : #T ≤ μ * t')
    (t2 : #T + finrank F K ≤ k₀) (t3 : 2 * s + #T ≤ μ * k₀)
    (f f' : W → B[X]) (hf : P.Holds n f) (hf' : P.Holds n f')
    (Ev : ((K → K) × (K → K) × (K → K)) × (K[X] × K[X]) × (Rg o.1 × B[X] × (T → W → B)) → Prop) :
    Pr (fun M : P.Tape => Ev (fullView x y n τ 𝓘 iM o l r c T fun i => f i + pol (M.1 i))) =
    Pr (fun M : P.Tape => Ev (fullView x y n τ 𝓘 iM o l r c T fun i => f' i + pol (M.1 i))) :=
  zero_knowledge_sim P n hn hμ hg τ l₀ κs hκ 𝓘 h𝓘 iM hM o l r hr c T h1 h2 hT t1 t2 t3 f f' hf (starts P hn hf' l r) Ev

theorem sim_exists (n : Inner F K W J I V' dl) (hn : a.Gives n) (l : V' → K) (r : K × K × K)
    (hr : r.1 ∉ n.D 0) : ∃ g, P.Starts n l r g ∧ (∀ i, P.kind i = .cell → g i = 0) ∧
      ∀ Z, comb (n.γ Z) (y.pp g) = 0 := by
  rw [hn.D] at hr
  have h0 : a.o 0 - r.1 ≠ 0 := sub_ne_zero.2 fun e => hr (e ▸ a.ho 0)
  obtain ⟨g, -, ⟨g1, g2, g3⟩, g4, g5, -⟩ := fixQ P r ![C ((∑ ι, monv (n.lam ι) l * n.y ι -
      ∑ ι, monv (n.lam ι) l * a.lhs ι (0 : W → J → F[X])) / (a.o 0 - r.1)) *
      ((X - C r.1) * Lagrange.basis (a.D 0) id (a.o 0)), 0, 0] (fun i => by
      fin_cases i
      · refine (natDegree_C_mul_le _ _).trans (natDegree_mul_le.trans ?_)
        rw [Lagrange.natDegree_basis (Set.injOn_id _) (a.ho 0), natDegree_X_sub_C]
        have := a.three 0
        show _ ≤ 5 * (#(a.D 0) - 1)
        omega
      · simp
      · simp) fun i => by fin_cases i <;> simp [co]
  have c : ∀ i, P.kind i = .cell → g i = 0 := fun i h => g2 i (by simp [h]) (by simp [h])
  refine ⟨g, ⟨g1, fun i h => g2 i (by simp [h]) (by simp [h]), by rw [pp_eq y g1, hn.γ0]; exact g5, ?_⟩, c,
    fun Z => by rw [pp_eq y g1, hn.γ]; exact g4 Z⟩
  have e : ∀ ι, n.lhs ι (y.pp g) = a.lhs ι (0 : W → J → F[X]) := fun ι => by
    rw [hn.lhs]
    refine sum_congr rfl fun p _ => ?_
    simp only [Arith.cellRow]
    rcases e : a.cell p with _ | q
    · rfl
    · simp [Arith.row, Layout.pp, c _ (P.cells p q e), cmp_zero]
  have e2 : ∑ z ∈ a.D 0, (z - r.1) * (Lagrange.basis (a.D 0) id (a.o 0)).eval z = a.o 0 - r.1 := by
    refine (sum_congr rfl fun z hz => congrArg ((z - r.1) * ·) (Lg_eq a (a.ho 0) hz)).trans ?_
    simp [a.ho 0]
  rw [hn.c0, pp_eq y g1, ← SUM_eq, ← pp_eq y g1, g3, Fin.sum_univ_three]
  simp [e, ← mul_sum, e2, h0]
end ClaimLayer.LayerProofs
