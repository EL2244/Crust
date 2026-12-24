import TowerJoin
import NonVacuity
/-! Check: a level below with strata exists at the sizes of the recursive design; `tower_rbr_sound` takes the ending. -/
open Polynomial Finset Module PolyMultLevels FoldTowerTests
open scoped Classical NNReal
namespace TowerLevels
/-- The level draws one point from each stratum of one or more partitions of its domain into equal strata, so its challenges are not empty. -/
def Stratified {K F : Type} [Field K] [Field F] [Algebra K F] (lv : FoldTowerTests.Level K F) : Prop :=
  Nonempty lv.Ξ ∧ ∃ σ : Strata lv.Dom lv.t, ∃ e : lv.Q ≃ σ.Coin, lv.pts = σ.pts ∘ e

/-- The `t` points come from one partition of the domain into `t` strata of `n / t` points each. -/
def OneCut {K F : Type} [Field K] [Field F] [Algebra K F] (lv : FoldTowerTests.Level K F) : Prop :=
  ∃ σ : Strata lv.Dom lv.t, σ.groups = 1 ∧ ∃ e : lv.Q ≃ σ.Coin, lv.pts = σ.pts ∘ e

theorem upper_exists {K F : Type} [Field K] [Field F] [Algebra K F] [Fintype K] [Fintype F] {k ν r t m a ω d₁ d₂ : ℕ}
    (hn : t * m ≤ Fintype.card K) (h2 : 2 ≤ k) (hk : k < t * m) (hν : k ≤ 2 ^ ν) (ka : k ≤ a) (an : a ≤ t * m)
    (hJ : t * m * (k - 1) < a ^ 2) (hs : Star (t * m) k a ω d₁ d₂) :
    ∃ lv : FoldTowerTests.Level K F, lv.OK ∧ (lv.n, lv.k, lv.A, lv.t, lv.τ, lv.r) = (t * m, k, a, t, 0, r) ∧ Stratified lv ∧ lv.W = ⊤ ∧ lv.L = JJ (t * m) k a ∧ lv.way = .count ω d₁ d₂ ∧ lv.lag = true ∧
      (∀ I, lv.X I = cantor K I) ∧ ∃ σ : Strata lv.Dom lv.t, σ.groups = 1 ∧ ∃ e : lv.Q ≃ σ.Coin, lv.pts = σ.pts ∘ e := by
  obtain ⟨Dom, -, hD⟩ := exists_subset_card_eq (s := (univ : Finset K)) hn
  have ε : Dom ≃ Fin t × Fin m := Fintype.equivOfCardEq (by simp [hD])
  obtain ⟨idx, hi, -⟩ := TowerResults.cells_standard (F := F) hν
  have hb := isBasis_graded (Xb := cantor K) cantor_deg k
  let c : Code K F := ⟨Dom, k, ν, fun I => cantor K I, hb.2, hb.1, cellsOf idx, hi, true, h2, hD ▸ hk⟩
  let σ : Strata Dom t := ⟨1, fun _ => t, fun _ q => {x | (ε x).1 = q},
    fun _ q q' h => disjoint_filter.2 fun x _ a b => h (a.symm.trans b), fun _ q => by
      rw [← card_map ε.toEmbedding, show Finset.map ε.toEmbedding _ = {q} ×ˢ univ by
        ext x; simp [eq_comm, Prod.ext_iff]]
      simp [hD, mul_comm], (Equiv.uniqueSigma fun _ : Fin 1 => Fin t).symm⟩
  obtain ⟨dec, hd⟩ := TowerResults.decoder_exists c
  let lv : FoldTowerTests.Level K F := { toCode := c, r := r, τ := 0, t := t, a := a, j := 0, way := .count ω d₁ d₂, W := ⊤, Ξ := Unit, z := fun _ => ![], Q := σ.Coin, pts := σ.pts, dec := dec }
  refine ⟨lv, ⟨ka, an.trans hD.ge, ?_, TowerResults.points_strata σ, hd, rfl, rfl, ?_⟩,
    ?_, ⟨⟨()⟩, σ, .refl _, rfl⟩, rfl, show JJ #Dom k a = _ by rw [hD], rfl, rfl, fun _ => rfl, σ, rfl, .refl _, rfl⟩
  · show #Dom * _ < _
    rw [hD]; exact hJ
  · show Star #Dom _ _ _ _ _
    rw [hD]; exact hs
  · show (#Dom, _) = _
    rw [hD]; rfl

section
variable {K F : Type} [Field K] [Field F] [Algebra K F] [Algebra (ZMod 2) K] [Fintype K] [Fintype F] [CharP F 2]
/-- T is the written last level of shape x, with a basis for packing, powers of one coin, and a bijective reading whose weights carry linear claims over. -/
def IsEnd {lv : FoldTowerTests.Level K F} (T : Tower lv) (κ : ℕ) : (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ → Prop
  | (x, d, m, n, a, b, c) => ∃ (Dom : Finset K) (Λ : PolyMultLevels.Level K F (Fin (x.2.2.2.2.1 + 1) × Bool × Fin 64) Dom)
    (e : Fin Λ.w ≃ (Fin κ → Bool) × Fin 3) (θ : Basis (Fin 3) K F) (M : Merger F (lv.Eqs 0))
    (read : Table F ((Fin κ → Bool) × (Fin Λ.l → Bool)) Λ.H ≃ₗ[F] lv.Row) (wt : lv.Side → Dual F (Tab (κ + Λ.l) F[X])) (A : _) (pr : _),
    (Λ.b, Λ.w, Λ.l, Λ.H, Λ.r, Λ.t) = x ∧ #Dom = Λ.t * 2 ^ d ∧ (∀ q, #(Λ.str q) = 2 ^ d) ∧ M.m = lv.t ∧ M.Built false ∧ Merge M.cf M.m ∧
    (∀ n (w : Dual F lv.Row) f, wt (n, w) (embed (fun j => Fin.append j.1 j.2) f) = w (read f)) ∧
    T = ending Λ e θ m n M read wt (1 / 2 ^ a) (1 / 2 ^ b) (1 / 2 ^ c) A pr

theorem end_exists (hK : Fintype.card K = 2 ^ 64) (h3 : finrank K F = 3) {lv : FoldTowerTests.Level K F} (ok : lv.OK) (h0 : lv.τ = 0)
    {κ w l H r t d m n a b c : ℕ} (hw : w = 2 ^ κ * 3) (hk : lv.k = 2 ^ κ * 2 ^ l * H) (ht : t * 2 ^ d ≤ 2 ^ 64)
    (hx : ((64, w, l, H, r, t), d, m, n, a, b, c) ∈
      [((64, 96, 4, 31, 101, 16), 13, 7, 6, 143, 184, 132 - 16), ((64, 48, 4, 31, 112, 14), 14, 6, 6, 167, 184, 132 - 20),
       ((64, 48, 5, 30, 97, 32), 9, 6, 6, 181, 185, 132 - 14), ((64, 96, 5, 20, 98, 21), 11, 7, 5, 168, 185, 132 - 16)]) :
    ∃ T : Tower lv, T.OK ∧ IsEnd T κ ((64, w, l, H, r, t), d, m, n, a, b, c) := by
  obtain ⟨Dom, Λ, x, hn, hm⟩ := familyLast_exists h3 hK w l H r t (2 ^ d) ht
  have x' := x
  simp only [Prod.mk.injEq] at x'
  obtain ⟨M, m1, m3, m2⟩ := merger_exists (F := F) (I := lv.Eqs 0) false (m := lv.t) (by simp [h0])
  have fd : Module.Finite K F := Module.finite_of_finrank_pos (by omega)
  have read : Table F ((Fin κ → Bool) × (Fin Λ.l → Bool)) Λ.H ≃ₗ[F] lv.Row := LinearEquiv.ofFinrankEq _ _ (by
    rw [Module.finrank_pi_fintype, finrank_eq_card_basis (degreeLT.basis F Λ.H)]
    simp [x', hk])
  obtain ⟨wt, hE⟩ := hE_true Λ read.toLinearMap
  obtain ⟨A⟩ := solver_exists (B := K) (Dom := Dom) (W := Fin Λ.w) (M := Unit) (2 ^ Λ.l * Λ.H) Λ.r
  obtain ⟨pr, -⟩ := polynomial_part K Λ.H
  have e : Fin Λ.w ≃ (Fin κ → Bool) × Fin 3 := Fintype.equivOfCardEq (by simp [x', hw])
  have hn' : #Dom = Λ.t * 2 ^ d := by rw [hn, x'.2.2.2.2.2]
  exact ⟨_, recursive_ends_tower Λ e (finBasisOfFinrankEq K F h3) hK h3 ok.2.2.2.1 m2 read hE A pr (by rw [x]; exact hx) hn' hm,
    Dom, Λ, e, finBasisOfFinrankEq K F h3, M, read, wt, A, pr, x, hn', hm, m1, m3, m2, hE, rfl⟩

/-- All four shapes: levels and towers at these sizes meet the premises `Level.OK` and `Tower.OK` of `tower_rbr_sound`, with one partition into strata, the parameters of
`recursive_upper` and merges by powers of one coin. -/
theorem four_closed (hK : Fintype.card K = 2 ^ 64) (h3 : finrank K F = 3) :
    (∃ (lv : FoldTowerTests.Level K F) (T : Tower lv), lv.OK ∧ Stratified lv ∧ T.OK ∧ (lv.n, lv.k, lv.A, lv.t, lv.τ, lv.r) = (48 * 8192, 15872, 79159, 48, 0, 6) ∧
      OneCut lv ∧ lv.W = ⊤ ∧ lv.way = .count 248 1234 390538 ∧ IsEnd T 5 ((64, 96, 4, 31, 101, 16), 13, 7, 6, 143, 184, 132 - 16)) ∧
    (∃ (lv : FoldTowerTests.Level K F) (T : Tower lv), lv.OK ∧ Stratified lv ∧ T.OK ∧ (lv.n, lv.k, lv.A, lv.t, lv.τ, lv.r) = (36 * 16384, 7936, 69590, 36, 0, 5) ∧
      OneCut lv ∧ lv.W = ⊤ ∧ lv.way = .count 32 279 12052 ∧ IsEnd T 4 ((64, 48, 4, 31, 112, 14), 14, 6, 6, 167, 184, 132 - 20)) ∧
    (∃ (lv : FoldTowerTests.Level K F) (T : Tower lv), lv.OK ∧ Stratified lv ∧ T.OK ∧ (lv.n, lv.k, lv.A, lv.t, lv.τ, lv.r) = (63 * 4096, 20480, 72812, 63, 0, 6) ∧
      OneCut lv ∧ lv.W = ⊤ ∧ lv.way = .count 313 1112 288641 ∧ IsEnd T 5 ((64, 96, 5, 20, 98, 21), 11, 7, 5, 168, 185, 132 - 16)) ∧
    (∃ (lv lv' : FoldTowerTests.Level K F) (M : _) (lay : _) (wt : _) (T : Tower lv'), lv.OK ∧ Stratified lv ∧ Stratified lv' ∧ (Tower.step (lv := lv) lv' M lay wt T).OK ∧
      (lv.n, lv.k, lv.A, lv.t, lv.τ, lv.r) = (237 * 2048, 245760, 345732, 237, 0, 6) ∧
      OneCut lv ∧ lv.W = ⊤ ∧ lv.way = .count 243 341 38064 ∧ M.m = 238 ∧ M.Built false ∧ lv'.L = 275 ∧
      (lv'.n, lv'.k, lv'.A, lv'.t, lv'.τ, lv'.r) = (91 * 1024, 15360, 37932, 91, 0, 3) ∧
      OneCut lv' ∧ lv'.W = ⊤ ∧ lv'.way = .count 166 409 46755 ∧ IsEnd T 4 ((64, 48, 5, 30, 97, 32), 9, 6, 6, 181, 185, 132 - 14)) := by
  have u := recursive_upper
  simp only [List.forall_mem_cons] at u
  obtain ⟨⟨s1, -⟩, ⟨s2, -⟩, ⟨s3, -⟩, ⟨s4, -⟩, ⟨s5, -⟩, -⟩ := u
  obtain ⟨l1, o1, y1, q1, w1, -, v1, -, -, c1⟩ := upper_exists (K := K) (F := F) (ν := 18) (r := 6) (t := 48) (m := 8192)
    (by rw [hK]; norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) s1
  obtain ⟨l2, o2, y2, q2, w2, -, v2, -, -, c2⟩ := upper_exists (K := K) (F := F) (ν := 18) (r := 5) (t := 36) (m := 16384)
    (by rw [hK]; norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) s2
  obtain ⟨l3, o3, y3, q3, w3, -, v3, -, -, c3⟩ := upper_exists (K := K) (F := F) (ν := 18) (r := 6) (t := 237) (m := 2048)
    (by rw [hK]; norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) s3
  obtain ⟨l4, o4, y4, q4, w4, j4, v4, -, -, c4⟩ := upper_exists (K := K) (F := F) (ν := 18) (r := 3) (t := 91) (m := 1024)
    (by rw [hK]; norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) s4
  obtain ⟨l5, o5, y5, q5, w5, -, v5, -, -, c5⟩ := upper_exists (K := K) (F := F) (ν := 18) (r := 6) (t := 63) (m := 4096)
    (by rw [hK]; norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) s5
  have z1 := y1; have z2 := y2; have z3 := y3; have z4 := y4; have z5 := y5
  simp only [Prod.mk.injEq] at z1 z2 z3 z4 z5
  obtain ⟨T1, a1, b1⟩ := end_exists hK h3 o1 (by simp [z1]) (κ := 5) (by norm_num) (by simp [z1]) (by norm_num) (.head _)
  obtain ⟨T2, a2, b2⟩ := end_exists hK h3 o2 (by simp [z2]) (κ := 4) (by norm_num) (by simp [z2]) (by norm_num) (.tail _ (.head _))
  obtain ⟨T4, a4, b4⟩ := end_exists hK h3 o4 (by simp [z4]) (κ := 4) (by norm_num) (by simp [z4]) (by norm_num) (.tail _ (.tail _ (.head _)))
  obtain ⟨T5, a5, b5⟩ := end_exists hK h3 o5 (by simp [z5]) (κ := 5) (by norm_num) (by simp [z5]) (by norm_num) (.tail _ (.tail _ (.tail _ (.head _))))
  have j : l4.L = 275 := j4.trans (by decide)
  obtain ⟨M, m1, m3, m2⟩ := merger_exists (F := F) (I := l3.Eqs (if 1 < l4.L then 1 else 0)) false (m := 238) (by simp [z3, j])
  have lay : l3.Row ≃ₗ[F] l4.Table := LinearEquiv.ofFinrankEq _ _ (by
    rw [Module.finrank_pi_fintype F (M := fun _ : Fin (l4.r + 1) → Bool => l4.Row)]
    simp [z3, z4])
  obtain ⟨wt, hw⟩ := weights_exist (lay := lay.toLinearMap) lay.injective
  exact ⟨⟨l1, T1, o1, q1, a1, y1, c1, w1, v1, b1⟩, ⟨l2, T2, o2, q2, a2, y2, c2, w2, v2, b2⟩, ⟨l5, T5, o5, q5, a5, y5, c5, w5, v5, b5⟩, l3, l4, M, lay.toLinearMap, wt, T4, o3, q3, q4,
    ⟨o4, m2, lay.injective, fun f => ⟨fun _ => lay.surjective f, fun _ _ => by rw [w4]; trivial⟩, hw, a4⟩, y3, c3, w3, v3, m1, m3, j, y4, c4, w4, v4, b4⟩

/-- Shape Z: a level with strata that meets `Level.OK`, at the sizes and parameters of the first row of `recursive_upper`. Its checks are
merged by powers of one coin, and the last level Z ends it through a bijective reading whose weights carry linear claims over. -/
def IsPool (lv : FoldTowerTests.Level K F) (T : Tower lv) : Prop :=
  lv.OK ∧ Stratified lv ∧ (lv.n, lv.k, lv.A, lv.t, lv.τ, lv.r) = (48 * 8192, 15872, 79159, 48, 0, 6) ∧
  lv.W = ⊤ ∧ lv.way = .count 248 1234 390538 ∧ ∃ (Dom : Finset K) (Λ : PolyMultLevels.Level K F (Fin (101 + 1) × Bool × Fin 64) Dom)
    (e : Fin Λ.w ≃ (Fin 5 → Bool) × Fin 3) (θ : Basis (Fin 3) K F) (M : Merger F (lv.Eqs 0))
    (read : Table F ((Fin 5 → Bool) × (Fin Λ.l → Bool)) Λ.H ≃ₗ[F] lv.Row) (wt : lv.Side → Dual F (Tab (5 + Λ.l) F[X]))
    (A : _) (pr : _),
    (Λ.b, Λ.w, Λ.l, Λ.H, Λ.r, Λ.t) = (64, 96, 4, 31, 101, 16) ∧ #Dom = Λ.t * 2 ^ 13 ∧ (∀ q, #(Λ.str q) = 2 ^ 13) ∧
    M.m = 48 ∧ M.Built false ∧
    (∀ n (w : Dual F lv.Row) f, wt (n, w) (embed (fun j => Fin.append j.1 j.2) f) = w (read f)) ∧
    T = ending Λ e θ 7 6 M read wt (1 / 2 ^ 143) (1 / 2 ^ 184) (1 / 2 ^ (132 - 16)) A pr

/-- Shape Z, closed: over K of size 2^64 and F of degree 3 over K, such towers exist, and each is round-by-round knowledge sound for a linear claim on its table,
with the extracted table in a list of at most lv.L fixed by the commitment. -/
theorem Z_closed (hK : Fintype.card K = 2 ^ 64) (h3 : finrank K F = 3) :
    (∃ (lv : FoldTowerTests.Level K F) (T : Tower lv), IsPool lv T) ∧
    ∀ (lv : FoldTowerTests.Level K F) (T : Tower lv), IsPool lv T →
      ∃ Ls : lv.Commit → Finset lv.Table, (∀ cm, #(Ls cm) ≤ lv.L) ∧
        ((lv.proto (fun cm st => (lv.plain cm st).times lv.L) T.after).Doomed fun hd f => hd.2.1 f = hd.2.2) ∧
        (lv.proto (fun cm st => (lv.plain cm st).times lv.L) T.after).Knowledge
          fun hd f => hd.2.1 f = hd.2.2 ∧ f ∈ Ls hd.1 := by
  constructor
  · obtain ⟨Dom, Λ, x, hn, hm⟩ := familyLast_exists h3 hK 96 4 31 101 16 (2 ^ 13) (by norm_num)
    obtain ⟨s, -⟩ := recursive_upper _ List.mem_cons_self
    obtain ⟨lv, ok, y, q, w, -, way, -⟩ := upper_exists (K := K) (F := F) (k := 15872) (ν := 14) (r := 6) (t := 48) (m := 8192) (a := 79159)
      (by rw [hK]; norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) s
    have x' := x
    have y' := y
    simp only [Prod.mk.injEq] at x' y'
    obtain ⟨M, m1, m3, -⟩ := merger_exists (F := F) (I := lv.Eqs 0) false (m := 48) (by simp [y'])
    have fd : Module.Finite K F := Module.finite_of_finrank_pos (by omega)
    have read : Table F ((Fin 5 → Bool) × (Fin Λ.l → Bool)) Λ.H ≃ₗ[F] lv.Row := LinearEquiv.ofFinrankEq _ _ (by
      rw [Module.finrank_pi_fintype, finrank_eq_card_basis (degreeLT.basis F Λ.H)]
      simp [x', y'])
    obtain ⟨wt, hE⟩ := hE_true Λ read.toLinearMap
    obtain ⟨A⟩ := solver_exists (B := K) (Dom := Dom) (W := Fin Λ.w) (M := Unit) (2 ^ Λ.l * Λ.H) Λ.r
    obtain ⟨pr, -⟩ := polynomial_part K Λ.H
    have e : Fin Λ.w ≃ (Fin 5 → Bool) × Fin 3 := Fintype.equivOfCardEq (by simp [x'])
    exact ⟨lv, _, ok, q, y, w, way, Dom, Λ, e, finBasisOfFinrankEq K F h3, M, read, wt, A, pr, x,
      by rw [hn, x'.2.2.2.2.2], hm, m1, m3, hE, rfl⟩
  · rintro lv _ ⟨ok, -, -, -, -, Dom, Λ, e, θ, M, read, wt, A, pr, x, hn, hm, -, ⟨d, d1, d2, d3⟩, hE, rfl⟩
    have hM : Merge M.cf M.m := by
      have := merge_powers (F := F) d1 (fun i => (d2 i).1) fun i => (d2 i).2
      generalize M.m = m at this d3
      subst d3
      exact this
    obtain ⟨L, hL, h⟩ := TowerResults.tower_rbr_sound ok
    exact ⟨L, fun cm => (hL cm).1, h _ _ lv.plain (fun hd f => hd.2.1 f = hd.2.2)
      (recursive_ends_tower Λ e θ hK h3 ok.2.2.2.1 hM read hE A pr (d := 13) (by rw [x]; simp) hn hm)
      (fun _ _ _ => rfl) fun cm st f _ hf => TowerResults.rounds_sound _ _ hf⟩
end

/-- Spread fails for any number t ≥ 1 of points, each a number below M reduced modulo N, when N does not divide M. -/
theorem spread_false_t {N M t : ℕ} (hN : 0 < N) (h : ¬ N ∣ M) (ht : t ≠ 0) :
    ¬ Spread fun (c : Fin t → Fin M) (i : Fin t) => (⟨c i % N, Nat.mod_lt _ hN⟩ : Fin N) := fun s =>
  spread_false hN h fun T => by
    have := s T
    rw [show Pr (fun q : Fin t → Fin M => ∀ i, (⟨q i % N, Nat.mod_lt _ hN⟩ : Fin N) ∈ T) =
      Pr (fun a : Fin M => (⟨a % N, Nat.mod_lt _ hN⟩ : Fin N) ∈ T) ^ t by
        convert Pr_pi (A := fun _ : Fin t => Fin M) fun _ a => (⟨a % N, Nat.mod_lt _ hN⟩ : Fin N) ∈ T
        simp] at this
    rw [pow_one]
    simpa using (pow_le_pow_iff_left₀ (Pr_nonneg _) (by positivity) ht).1 this
end TowerLevels
#print axioms TowerLevels.Z_closed
#print axioms TowerLevels.spread_false_t
#print axioms TowerLevels.four_closed
