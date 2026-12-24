import HypothesisInstance
import GeneralInstance
import LayoutProtocol.Instances
import DescentStepStatements
import TowerStatements
/-! The instances that take their fields as hypotheses, at fields that exist, an instance of the simulator, and
instances of Theorem 1, of the sets over F_(2^32) and of the listed levels. -/
open Polynomial Finset Module ClaimLayer
open scoped Classical
namespace InstanceSpotChecks
open ClaimLayer.LayerProofs

/-- The three fields of the listed sets: 2, 2^16 and 2^128 elements. -/
theorem fields : Fintype.card (ZMod 2) = 2 ∧ Fintype.card (Bf 16) = 2 ^ 16 ∧ Fintype.card (Kf 16 8) = 2 ^ 128 ∧
    finrank (ZMod 2) (Kf 16 8) = 128 ∧ finrank (Bf 16) (Kf 16 8) = 8 := by
  have k := cardK (b := 16) 8 (by norm_num)
  refine ⟨ZMod.card 2, cardB (by norm_num), k, ?_, FiniteField.finrank_extension _ _ _⟩
  have := Module.card_eq_pow_finrank (K := ZMod 2) (V := Kf 16 8)
  rw [k, ZMod.card] at this
  exact (Nat.pow_right_injective le_rfl this).symm

example (r : Row) (h : r.Holds) {St Pt : Type} [Fintype St] [Fintype Pt] (pt : St × Pt ↪ Bf 16)
    (cP : Fintype.card (St × Pt) = r.ℓ) :=
  RandModGeneral.compiled_at_row r h fields.1 fields.2.1 fields.2.2.1 pt cP

example := hypotheses_instance (finBasis (ZMod 2) (Bf 16)) (finBasisOfFinrankEq (Bf 16) (Kf 16 8) fields.2.2.2.2)
  (finBasis (ZMod 2) (Kf 16 8)) 0 (by rw [fields.2.1, fields.2.2.1]; norm_num) (by rw [fields.2.1]; norm_num)
  fields.2.2.2.1 (by rw [fields.2.2.2.2]; norm_num)

/-- The simulator at the first parameter set: rows with empty witness cells give the view of an honest table
with a nonzero cell. The objects meet all hypotheses of the simulator form of hiding. -/
theorem simulator_instance {F B K L E Bx : Type} [Field F] [Field B] [Field K] [Algebra F B] [Algebra F K]
    [Algebra B K] [IsScalarTower F B K] [Fintype F] [Fintype B] [Fintype K] [Fintype L] [Fintype Bx] [Fintype E]
    [CharP B 2] (e : Basis E F B) (κ : Basis L B K) (ζ : Basis Bx F K) (l₀ : L)
    (hq : 2 * Fintype.card B < Fintype.card K) (h40 : 40 ≤ Fintype.card B) (hr : finrank F K = 128)
    (hg : 2 ≤ finrank B K) : ∃ (G : Type) (_ : Fintype G) (x : First B K (Option G × L) L G G 640 256)
      (y : Layout F B (E × Fin 4) 4 1624) (a : Arith K (Option G × L) (E × Fin 4) Unit Unit (Fin 2) Unit Unit Bx 8)
      (P : Plan x y a E 20) (n : Inner F K (Option G × L) (E × Fin 4) Unit Unit 8) (τ : K →ₗ[B] B)
      (o : Coin1 K G 640) (r : K × K × K) (c : Coin6 F B K ∅ 640) (T : Finset B) (f : Option G × L → B[X]),
      y.σ = X ^ 2 ^ 2 ∧ x.κ = κ ∧ (∀ i, x.num i = i) ∧ a.Gives n ∧ (∀ i, #(n.D i) = 3) ∧ (∃ w, ¬ n.Wit w) ∧
      (∃ κs, (∀ l, τ (κ l * κs) = if l = l₀ then 1 else 0) ∧ CoprimeCoords κ τ κs o.1 c.1.2.2) ∧
      (∀ i, co r i ∉ n.D i) ∧ NoRoot B o.1 ∧ Set.InjOn (fun z : B => aeval z y.σ) T ∧ #T = 40 ∧
      P.Holds n f ∧ (∃ i, P.kind i = .cell ∧ f i ≠ 0) ∧ ∀ l, ∃ g, P.Starts n l r g ∧ (∀ i, P.kind i = .cell → g i = 0) ∧ ∀ Ev : _ → Prop,
      Pr (fun M : P.Tape => Ev (fullView x y n τ ∅ (none, l₀) o l r c T fun i => f i + pol (M.1 i))) =
      Pr (fun M : P.Tape => Ev (fullView x y n τ ∅ (none, l₀) o l r c T fun i => g i + pol (M.1 i))) := by
  obtain ⟨G, iG, x, y, a, P, n, hσ, hκ, hx, hn, hD, hw, f₁, f₂, hf₁, hf₂, p, -, hp⟩ :=
    ClaimLayer.plan_exists (s := 640) (dd := 256) (dl := 8) (μ := 4) (k₀ := 1624) (t' := 20) e κ ζ (X ^ 2 ^ 2)
      (monic_X_pow _) (natDegree_X_pow _) (by norm_num) (by norm_num) (by norm_num) (by omega) (by norm_num) (by norm_num)
  obtain ⟨τ, κs, o, r, c, h1, h2, h3, h4⟩ := ClaimLayer.coins_exist (F := F) (V := G) (s := 640) κ l₀ hq
    (∅ : Finset (Option G × L)) n.D fun i => by rw [hD]; omega
  obtain ⟨T, -, hT⟩ := exists_subset_card_eq (s := (univ : Finset B)) (n := 40) (by simpa)
  have nz : ∀ f, P.Holds n f → f ≠ 0 → ∃ i, P.kind i = .cell ∧ f i ≠ 0 := fun f hf h => by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 h
    exact ⟨i, by_contra fun k => hi (hf.off i k), hi⟩
  obtain ⟨f, hf, hc⟩ : ∃ f, P.Holds n f ∧ ∃ i, P.kind i = .cell ∧ f i ≠ 0 := by
    by_cases z : f₁ = 0
    · exact ⟨f₂, hf₂, nz f₂ hf₂ fun z' => hp (by rw [z, z'])⟩
    · exact ⟨f₁, hf₁, nz f₁ hf₁ z⟩
  refine ⟨G, iG, x, y, a, P, n, τ, o, r, c, T, f, hσ, hκ, hx, hn, hD, hw, ⟨κs, h1, h4⟩, h2, h3,
    by rw [hσ]; exact (ClaimLayer.points_exist (F := F) 2).injOn, hT, hf, hc, fun l => ?_⟩
  obtain ⟨g, g1, g2, -⟩ := ClaimLayer.sim_exists P n hn l r (h2 0)
  refine ⟨g, g1, g2, fun Ev => ?_⟩
  convert ClaimLayer.plain_coins_sim P n hn (by norm_num) hg τ l₀ κs (hκ ▸ h1) ∅ (by simp) _ (hx _) o l r h2 c T
    (fun a _ => h3 a) (hκ ▸ h4) (by rw [hσ]; exact (ClaimLayer.points_exist (F := F) 2).injOn) (by omega) (by omega)
    (by omega) f g hf g1 Ev

example := simulator_instance (finBasis (ZMod 2) (Bf 16)) (finBasisOfFinrankEq (Bf 16) (Kf 16 8) fields.2.2.2.2)
  (finBasis (ZMod 2) (Kf 16 8)) 0 (by rw [fields.2.1, fields.2.2.1]; norm_num) (by rw [fields.2.1]; norm_num)
  fields.2.2.2.1 (by rw [fields.2.2.2.2]; norm_num)

/-- A layout over the fields with 2, 2^16 and 2^128 elements: a toy relation that some table fails, a witness with
a nonzero cell, a tape, plain coins, 40 points, and starting rows for the simulator with empty cells. -/
theorem plan_instance : ∃ (G : Type) (_ : Fintype G)
      (x : First (Bf 16) (Kf 16 8) (Option G × Fin 8) (Fin 8) G G 640 256)
      (y : Layout (ZMod 2) (Bf 16) (Fin 16 × Fin 4) 4 1624)
      (a : Arith (Kf 16 8) (Option G × Fin 8) (Fin 16 × Fin 4) Unit Unit (Fin 2) Unit Unit (Fin 128) 8)
      (P : Plan x y a (Fin 16) 20) (n : Inner (ZMod 2) (Kf 16 8) (Option G × Fin 8) (Fin 16 × Fin 4) Unit Unit 8)
      (τ : Kf 16 8 →ₗ[Bf 16] Bf 16) (κs : Kf 16 8) (o : Coin1 (Kf 16 8) G 640) (r : Kf 16 8 × Kf 16 8 × Kf 16 8)
      (c : Coin6 (ZMod 2) (Bf 16) (Kf 16 8) (∅ : Finset (Option G × Fin 8)) 640) (T : Finset (Bf 16))
      (f : Option G × Fin 8 → (Bf 16)[X]),
      a.Gives n ∧ (∃ w, ¬ n.Wit w) ∧ Nonempty P.Tape ∧ (∀ i, x.num i = i) ∧
      (∀ l, τ (x.κ l * κs) = if l = 0 then 1 else 0) ∧
      CoprimeCoords x.κ τ κs o.1 c.1.2.2 ∧ (∀ i, co r i ∉ n.D i) ∧ NoRoot (Bf 16) o.1 ∧
      Set.InjOn (fun z : Bf 16 => aeval z y.σ) T ∧ #T = 40 ∧ P.Holds n f ∧ (∃ i, P.kind i = .cell ∧ f i ≠ 0) ∧
      ∀ l, ∃ g, P.Starts n l r g ∧ ∀ i, P.kind i = .cell → g i = 0 := by
  obtain ⟨G, iG, x, y, a, P, n, τ, o, r, c, T, f, -, hκ, hx, hn, -, hw, ⟨κs, h1, h2⟩, h3, h4, h5, h6, h7, h8, h9⟩ :=
    simulator_instance (finBasisOfFinrankEq (ZMod 2) (Bf 16) (GaloisField.finrank 2 (by norm_num)))
      (finBasisOfFinrankEq (Bf 16) (Kf 16 8) fields.2.2.2.2) (finBasisOfFinrankEq (ZMod 2) (Kf 16 8) fields.2.2.2.1) 0
      (by rw [fields.2.1, fields.2.2.1]; norm_num) (by rw [fields.2.1]; norm_num) fields.2.2.2.1
      (by rw [fields.2.2.2.2]; norm_num)
  refine ⟨G, iG, x, y, a, P, n, τ, κs, o, r, c, T, f, hn, hw, tape P, hx, fun l => ?_, hκ ▸ h2, h3, h4, h5,
    h6, h7, h8, fun l => (h9 l).imp fun g h => ⟨h.1, h.2.1⟩⟩
  rw [hκ, h1]
  congr

/-- Rows of degree at most k, over the denominator 1, are named by their own remainder and by no other. -/
theorem named_iff {B W R : Type} [Field B] [Fintype W] [CommRing R] [Algebra B R] (t : R) (ψ : W → R) (η : R)
    (k p : ℕ) (f : W → Fin (k + 1) → B) :
    Named t ψ η k p (1, fun i => pol (f i)) ↔ η = dot t ψ fun i => pol (f i) :=
  ⟨fun h => by simpa using h.zero.symm, fun h => ⟨monic_one, by simp, fun i =>
    (natDegree_le_of_degree_le (Order.le_of_lt_succ (degree_sum_fin_lt (f i)))).trans (Nat.le_add_right _ _),
    by simp [h], fun _ _ _ _ => by simp⟩⟩

theorem named_rows {B W R : Type} [Field B] [Fintype W] [CommRing R] [Algebra B R] (t : R) (ψ : W → R)
    (k p : ℕ) (f : W → Fin (k + 1) → B) : Named t ψ (dot t ψ fun i => pol (f i)) k p (1, fun i => pol (f i)) :=
  (named_iff ..).2 rfl

/-- An honest oracle with As points off the roots cannot be pinned without a candidate. -/
theorem pins_honest {B W R : Type} [Field B] [Fintype B] [Fintype W] [CommRing R] [Algebra B R] [Finite R]
    (t : R) (ψ : W → R)
    {k δ As : ℕ} (e : ℕ) {f R' : W → B[X]} {m : B[X]} (hf : ∀ i, (f i).degree < k) (hm : m.natDegree ≤ δ)
    (hR : ∀ i, (R' i).natDegree ≤ δ) (π : R →ₗ[B] B) {Dom : Finset B} (hA : As ≤ #{x ∈ Dom | Free t x}) :
    ¬ Pins t ψ (dot t ψ f) Dom (fun x i => (f i).eval x) (k + δ) As e none m R' π := fun h => by
  obtain ⟨a1, a2⟩ := ClaimLayer.honest_agrees (t := t) (ψ := ψ) f hf hm hR π
  obtain ⟨φ, hφ, -⟩ := h _ a1 (hA.trans (card_le_card fun x hx =>
    mem_filter.2 ⟨(mem_filter.1 hx).1, a2 x (mem_filter.1 hx).2⟩))
  simp at hφ

/-- 𝓜 has at most s roots in B. -/
theorem free_points {B K : Type} [Field B] [Field K] [Algebra B K] [Fintype B] [Fintype K] {s : ℕ}
    (c : Fin s → K) :
    Fintype.card B ≤ #{x ∈ (univ : Finset B) | Free (AdjoinRoot.root (Mod c)) x} + s := by
  have d : (Mod c).natDegree = s := (ClaimLayer.mod_bijective.mapsTo (Set.mem_univ c)).2
  have k : #{x ∈ (univ : Finset B) | ¬ Free (AdjoinRoot.root (Mod c)) x} ≤ #(Mod c).roots.toFinset :=
    card_le_card_of_injOn (algebraMap B K) (fun x hx => by
      have := (mem_filter.1 hx).2
      rw [ClaimLayer.free_iff, not_not] at this
      simpa [(Mod_monic c).ne_zero] using this) (algebraMap B K).injective.injOn
  have := card_filter_add_card_filter_not (s := (univ : Finset B)) fun x => Free (AdjoinRoot.root (Mod c)) x
  have := (Multiset.toFinset_card_le _).trans (card_roots' (Mod c))
  rw [← card_univ]
  omega

open RandModGeneral in
/-- Theorem 1 at the four main sets, on all of F_(2^16), for the moduli m_θ(X^μ): each value has probability at
most 2^(-120), honest rows are never pinned without a candidate, and the two errors are those of the set. -/
theorem naming_instance : ∀ r ∈ rowsMain,
    ∃ (x : First (Bf 16) (Kf 16 8) (Option (Fin r.dd) × Fin 8) (Fin 8) (Fin r.dd) Unit r.s r.dd)
      (m : Theta (ZMod 2) (Kf 16 8) → (Bf 16)[X]) (γ : ℝ),
      (∀ θ, m θ = aeval (X ^ r.μ : (Bf 16)[X]) (minpoly (ZMod 2) θ.1)) ∧
      Family m (16 * 8 * r.μ) 8 γ ∧ γ ≤ 1 / 2 ^ 120 ∧ Nonempty (Theta (ZMod 2) (Kf 16 8)) ∧
      (∀ (o : Coin1 (Kf 16 8) Unit r.s) θ π (f a : _ → (Bf 16)[X]), (∀ i, (f i).degree < (r.μ * r.k₀ : ℕ)) →
        (∀ i, (a i).natDegree ≤ 16 * 8 * r.μ) → ¬ Pins (AdjoinRoot.root _) (x.ψ o) (dot (AdjoinRoot.root _) (x.ψ o) f)
          univ (fun z i => (f i).eval z) (r.μ * r.k₀ + 16 * 8 * r.μ) r.As 34 none (m θ) a π) ∧
      ∀ U, Off (bits r.b1) fun o : Coin1 (Kf 16 8) Unit r.s => ∀ y : Rg o.1, ∃ φs,
        (∀ φ ∈ φs, Named (AdjoinRoot.root _) (x.ψ o) y (r.μ * r.k₀) 15 φ) ∧
        ∀ a : _ → _ → (Bf 16)[X], (∀ θ i, (a θ i).natDegree ≤ 16 * 8 * r.μ) →
        Off (bits r.b6) fun t : _ × (Rg o.1 →ₗ[Bf 16] Bf 16) => Pins (AdjoinRoot.root _) (x.ψ o) y univ U
          (r.μ * r.k₀ + 16 * 8 * r.μ) r.As 34 φs (m t.1) (a t.1) t.2 := fun r hr => by
  have h := ClaimLayer.rows_hold r (by simp [hr])
  obtain ⟨hℓ, hs⟩ : r.ℓ = 2 ^ 16 ∧ r.As + r.s ≤ 2 ^ 16 := by clear h; revert r; decide
  obtain ⟨cF, cB, cK, r3, r2⟩ := fields
  have r1 : finrank (ZMod 2) (Bf 16) = 16 := GaloisField.finrank 2 (by norm_num)
  obtain ⟨σ, hσ⟩ := GeneralFormProofs.split_exists (B₀ := ZMod 2) (μ := r.μ) (X ^ r.μ : (Bf 16)[X]) (monic_X_pow _)
    (natDegree_X_pow _) h.sizes.hμ
  have fam := GeneralFormProofs.family (K := Kf 16 8) σ
  rw [r1, r2] at fam
  have t1 := theta_ge (b := 16) (g := 8) (a := 6) (by norm_num) (by norm_num)
  have t2 : Fintype.card (Theta (ZMod 2) (Kf 16 8)) ≤ 2 ^ 128 := (Fintype.card_subtype_le _).trans cK.le
  have t0 : (2 ^ 128 - 2 ^ 64 : ℝ) ≤ Fintype.card (Theta (ZMod 2) (Kf 16 8)) := by
    rw [sub_le_iff_le_add]; exact_mod_cast t1
  have t3 := late_error_le r h t0 (by exact_mod_cast t2)
  obtain ⟨-, -, -, x, -⟩ := compiled_at_row (St := Unit) (Pt := Bf 16) r h cF cB cK
    ⟨Prod.snd, fun _ _ e => Prod.ext rfl e⟩ (by simp [cB, hℓ])
  refine ⟨x, _, _, fun θ => by rw [← hσ], fam,
    (div_le_div_of_nonneg_left (by positivity) (by norm_num) t0).trans (by norm_num),
    Fintype.card_pos_iff.1 (by norm_num at t1; omega), fun o θ π f a hf ha => pins_honest _ _ 34 hf (fam.deg θ).le ha π
      (by have := free_points (B := Bf 16) o.1; omega), fun U => ?_⟩
  have hΔ := h.sizes.hΔ
  have T := long_sample_names (k := r.μ * r.k₀) (r := r.ρ - 1) (j₀ := 34) (As := r.As) x r2 (by norm_num) univ U fam
    (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) h.sizes.i0 (by unfold Delta at hΔ; omega)
    (div_pos (Nat.cast_pos.2 h.pos.2.1) (by norm_num : (0 : ℝ) < 2 ^ 140))
  rw [show #(univ : Finset (Bf 16)) = r.ℓ by rw [card_univ, cB, hℓ], cB, cK, show r.μ * r.k₀ + 16 * 8 * r.μ + 16 * 8 * r.μ + 2 * (r.ρ - 1) =
    r.μ * r.k₀ + 2 * (16 * 8 * r.μ) + 2 * (r.ρ - 1) by omega] at T
  obtain ⟨Bad, hb, hg⟩ := T
  have e1 := hb.trans h.e1
  refine ⟨Bad, by convert e1 using 2, fun o ho y => (hg o ho y).imp fun φs k => ⟨k.1, fun a ha => ?_⟩⟩
  obtain ⟨Bad', hb', hg'⟩ := k.2 a ha
  refine ⟨Bad', hb'.trans (le_trans (add_le_add le_rfl ?_) t3), hg'⟩
  split_ifs
  · exact le_max_of_le_right ((le_add_of_nonneg_right (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))).trans
      (le_add_of_nonneg_right (by norm_num)))
  · exact le_max_left _ _

/-- The toy relation at the five sets over F_(2^32), with strata of 1,024 points. -/
theorem instance_wide : ∀ r ∈ RandModGeneral.rowBuilt :: (rowsWide ++ RandModGeneral.rowsLong), r.Holds32 ∧
    Instance 32 4 r.μ r.k₀ r.dd r.t r.s (r.ℓ / 1024) 1024 (1 - 1 / 2 ^ 96) (1 / 2 ^ 110) := fun r hr => by
  have h : r.Holds32 := (List.mem_cons.1 hr).elim (· ▸ RandModGeneral.GeneralFormProofs.rowBuilt_holds) fun hr =>
    (List.mem_append.1 hr).elim (ClaimLayer.rows32_hold r) (RandModGeneral.GeneralFormProofs.rowsLong_hold r)
  have a : 1 ≤ r.k₀ ∧ 1 ≤ r.dd ∧ r.t ≤ r.ℓ / 1024 ∧ r.ℓ / 1024 * 1024 = r.ℓ ∧ r.ℓ ≤ 2 ^ 32 ∧ 1000 * 119 ≤ r.b1 ∧
      1000 * 116 ≤ r.b6 ∧ 1000 * 111 ≤ r.b7 := by clear h; revert r; decide
  obtain ⟨a1, a2, a3, a4, a4', a5, a6, a7⟩ := a
  have : Nonempty (Theta (ZMod 2) (Kf 32 4)) := Fintype.card_pos_iff.1 (by
    have := theta_ge (b := 32) (g := 4) (a := 6) (by norm_num) (by norm_num)
    norm_num at this
    omega)
  refine ⟨h, ?_⟩
  rw [show (1 - 1 / 2 ^ 96 : ℝ) = 1 - 2 ^ 32 / 2 ^ (32 * 4) by norm_num]
  refine inst_gen (by norm_num) h.sizes.hμ a1 a2 a3 (by norm_num) (by omega)
    fun x y τ hτ pt i₀ j₀ a 𝓘 iM => ⟨_, _, _, _, ClaimLayer.modulus_row_knowledge_b32 r h (ZMod.card 2)
      (cardB (by norm_num)) (cardK 4 (by norm_num)) x y _ hτ 𝓘 iM pt (by simp [a4]) id
      (near_id_any (le_add_of_nonneg_right (by positivity))), fun i => ?_, ?_⟩
  · unfold Row.errs
    simp only [bits, toy, Nat.cast_zero, zero_div]
    split <;> positivity
  · simp only [Row.errs, toy, Nat.cast_zero, zero_div]
    have := bits_le a5; have := bits_le a6; have := bits_le a7
    linarith

open BlockRowFolds in
/-- Each listed inner level exists over the fields with 2^32 and 2^128 elements, on all its points, and meets the
hypotheses of inner_level_sound with seven uniform samples, at the sizes for which its errors are bounded. -/
theorem level_instance : ∀ x ∈ levels, x.Holds ∧ ∃ l : Lvl (Bf 32) (Kf 32 4), l.c.n = x.ℓ ∧ l.c.k = 2 ^ x.ν * x.H ∧
    l.H = x.H ∧ l.μ = 2 ^ x.ν ∧ l.e = 9 ∧ l.τ' = x.τ' ∧ 2 ^ 128 - 2 ^ 64 ≤ #l.Z ∧ l.c.Kills (id : l.c.Pts 7 (3 + 1) → _) x.κ ∧
    Cond (Fintype.card (Bf 32)) (Fintype.card (Kf 32 4)) (finrank (Bf 32) (Kf 32 4)) x.ℓ l.c.k l.μ l.e (3 + 1)
      x.As x.a x.j x.j₁ x.D := fun x hx => by
  obtain ⟨⟨D, hD⟩, h, k⟩ := row_applies (B := Bf 32) (F := Kf 32 4) hx (cardB (by norm_num)) (cardK 4 (by norm_num))
  obtain ⟨l, a1, -, a3, a4, a5, a6, a7, -, a9, a10, -, a12⟩ := k D (hD ▸ h)
  exact ⟨levels_hold x hx, l, by rw [← hD, ← a1], a5, a3, a6, a7, a4, a9, a10, a12⟩

open BlockRowFolds in
/-- Each listed last level exists over the same fields and meets the hypotheses of last_level_test for every oracle. -/
theorem last_instance : ∀ x ∈ lastLevels, x.Holds ∧ ∃ (L : Last (Bf 32) (Kf 32 4)) (Dom : Finset (Bf 32)),
    #Dom = x.ρ.n ∧ x.ρ.A ≤ #Dom ∧ L.c = 4 ∧ L.d = x.ρ.d ∧ L.H = x.H ∧ L.w = x.w ∧ L.p = x.p ∧ 2 ^ 128 - 2 ^ 64 ≤ #L.Z ∧
    L.d + 1 + x.ρ.r ≤ x.ρ.A ∧ L.d + 1 + 2 * 13 ≤ x.ρ.A ∧
    ∀ U, L.Names Dom U x.ρ.A x.ρ.r 3 (ProjQuotientTest.dy x.ρ.t₁) (ProjQuotientTest.dy x.ρ.tγ) := fun x hx => by
  have H := last_levels_hold x hx
  obtain ⟨-, -, -, -, -, s6, -, -, s9, -, s11⟩ := H.shape
  obtain ⟨h1, hk, hA⟩ :=
    (by decide +kernel : ∀ x ∈ lastLevels, 1 ≤ x.ρ.d ∧ x.ρ.d + 1 < x.ρ.n ∧ x.ρ.A ≤ x.ρ.n) x hx
  have cB : Fintype.card (Bf 32) = 2 ^ 32 := cardB (by norm_num)
  have h4 : finrank (Bf 32) (Kf 32 4) = 4 := FiniteField.finrank_extension _ _ _
  obtain ⟨D, -, hD⟩ := exists_subset_card_eq (s := (univ : Finset (Bf 32))) (n := x.ρ.n) (by rw [card_univ]; omega)
  obtain ⟨l, -, -, a3, a4, -, -, -, a8⟩ := level_exists (F := Kf 32 4) D (ν := x.ν) (H := x.H)
    (lc := 2 ^ x.ν * x.H) 0 0 (by omega) (by omega) Nat.lt_two_pow_self.le h4
  rw [cB, cardK 4 (by norm_num), ← pow_mul] at a8
  obtain ⟨L, -, -, b3, b4, b5, b6, b7, b8, -⟩ := last_exists l (card_pos.1 (by omega)) s9 x.p
  have hd : L.d = x.ρ.d := by have := l.hk; rw [a3, a4] at this; omega
  have k := last_row H cB L (b7.trans h4) hd b5 b6 (by rw [b8]; omega) D hD.le
  exact ⟨H, L, D, hD, hD ▸ hA, b7.trans h4, hd, b3.trans a4, b5, b6, b8 ▸ a8, (k 0).1, (k 0).2.1, fun U => (k U).2.2⟩
#print axioms simulator_instance
#print axioms plan_instance
#print axioms named_rows
#print axioms pins_honest
#print axioms naming_instance
#print axioms instance_wide
#print axioms level_instance
#print axioms last_instance
end InstanceSpotChecks
