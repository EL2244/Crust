import PowerBound
/-! The last level of the seal: rows, seeds and response over one field `F`, the direct test, and points
that are 64-bit numbers modulo `N`. -/
open Polynomial Finset Module PolyMultLevels
open scoped Classical NNReal
namespace TowerLevels

/-- Points drawn as uniform numbers below `M`, reduced modulo `N`. -/
theorem points_modulo {B : Type} [Field B] {Dom : Finset B} {N M : ℕ} (hN : 0 < N) (hM : 0 < M)
    (ω : Fin N ≃ Dom) (t Θ : ℕ) :
    LastRound (fun c : Fin t → Fin M => Set.range fun j => ω ⟨c j % N, Nat.mod_lt _ hN⟩) Θ
      ((Θ * (1 / N + 1 / M) : ℝ) ^ t) := fun T hT => by
  have one : Pr (fun a : Fin M => ω ⟨a % N, Nat.mod_lt _ hN⟩ ∈ T) ≤ Θ * (1 / N + 1 / M) := by
    have c : #{a : Fin M | ω ⟨a % N, Nat.mod_lt _ hN⟩ ∈ T} ≤ Θ * (M / N + 1) := by
      refine (card_le_card_of_injOn (t := T ×ˢ range (M / N + 1))
        (fun a : Fin M => (ω ⟨a % N, Nat.mod_lt _ hN⟩, (a : ℕ) / N)) (fun a ha => ?_) fun a _ b _ e => ?_).trans ?_
      · exact mem_coe.2 (mem_product.2 ⟨(mem_filter.1 ha).2,
          mem_range.2 (Nat.lt_succ_of_le (Nat.div_le_div_right a.2.le))⟩)
      · obtain ⟨e1, e2⟩ := Prod.mk.inj e
        have e3 : (a : ℕ) % N = b % N := congrArg Fin.val (ω.injective e1)
        exact Fin.ext (by rw [← Nat.div_add_mod a N, ← Nat.div_add_mod b N, e2, e3])
      · rw [card_product, card_range]; exact Nat.mul_le_mul_right _ hT
    refine (Pr_le_of_card (by convert c)).trans ?_
    have a : (0 : ℝ) < N := Nat.cast_pos.2 hN
    have b : (0 : ℝ) < M := Nat.cast_pos.2 hM
    rw [Fintype.card_fin, Nat.cast_mul, mul_div_assoc, Nat.cast_add, Nat.cast_one, add_div]
    refine mul_le_mul_of_nonneg_left (add_le_add ?_ le_rfl) (Nat.cast_nonneg _)
    rw [div_le_div_iff₀ b a, one_mul]
    exact_mod_cast Nat.div_mul_le_self M N
  rw [Pr_congr (F := fun c : Fin t → Fin M => ∀ j, ω ⟨c j % N, Nat.mod_lt _ hN⟩ ∈ T)
    fun c => Set.range_subset_iff]
  refine le_trans (le_of_eq ?_) (pow_le_pow_left₀ (Pr_nonneg _) one t)
  convert Pr_pi (A := fun _ : Fin t => Fin M) fun _ a => ω ⟨a % N, Nat.mod_lt _ hN⟩ ∈ T
  simp

variable {F O St : Type} [Field F] [Fintype F] {Dom : Finset F} {N M k r w t : ℕ}

/-- `M_i = ∑_j ξ_j ξ'_j^i X_j`. -/
noncomputable def mul (χ : Fin 1 × Fin (r + 1) → F × F) (i : Fin w) : F[X] :=
  ∑ j, C ((χ (0, j)).1 * (χ (0, j)).2 ^ (i : ℕ)) * cantor F j

/-- The step that follows `past`; `π` holds the points of the level below and the sum rounds. It ends in weights
`y` and the set `adm` of `h` that meet the last check. The extractor returns the rows if the fractions
are polynomials of degree below `k`. -/
noncomputable def sealLast (hN : 0 < N) (ω : Fin N ≃ Dom) (M t : ℕ) (past : Proto St) (π : St → Proto O)
    (y : O → Fin w × Unit → F) (adm : O → Set F[X]) (ε₁ εq : ℝ≥0) (A : Solver k r Dom (Fin w) Unit) :
    Proto (Outcome St (Table F (Fin w × Unit) k)) :=
  past.bind fun a =>
  .send (Fin w → Dom → F) fun U =>
  .coin ε₁ (Fin 1 × Fin (r + 1) → F × F) fun χ =>
  .send (degreeLT F (k + r)) fun g =>
  (π a).bind fun o =>
  .send (degreeLT F k) fun h =>
  .coin εq (Fin t → Fin M) fun c =>
  .done ⟨a, h.1 ∈ adm o ∧ ∀ j, let x := ω ⟨c j % N, Nat.mod_lt _ hN⟩
      ev g.1 x = ∑ i, ev (mul χ i) x * U i x ∧ ev h.1 x = ∑ i, y o (i, ()) * U i x,
    polys k (A.fracs (fun i _ => U i) (agree (s := 1) (M := Unit) 0 (fun i _ => U i)
      (fun _ => mul χ) fun _ _ => g))⟩

theorem cantor_basis : IsBasis fun j : Fin (r + 1) => cantor F j :=
  isBasis_graded (Xb := cantor F) cantor_deg (r + 1)

/-- **The last level is knowledge sound**, given that, off the bad sets of `past`, `π` has bad sets
against a false table and against a vanishing fold. -/
theorem sealLast_knowledge (hN : 0 < N) (hM : 0 < M) (ω : Fin N ≃ Dom) (hk : 0 < k) (hw : 1 ≤ w) {As : ℕ}
    (hA : k + 3 * r < As) {ε₁ εq : ℝ≥0}
    (h₁ : (w / Fintype.card F) ^ (r + 1) * bin N As (k + r) (r + 1) ≤ ε₁)
    (hq : ((As - 1 : ℕ) * (1 / N + 1 / M) : ℝ) ^ t ≤ εq) {past : Proto St} {π : St → Proto O}
    {y : O → Fin w × Unit → F} {adm : O → Set F[X]} {Rel : St → Table F (Fin w × Unit) k → Prop}
    (s : past.RBR fun a => S1 (Rel a) (π a) y adm ∧ S2 F (π a) y) (A : Solver k r Dom (Fin w) Unit) :
    (sealLast hN ω M t past π y adm ε₁ εq A).Knowledge Rel := by
  have hn : #Dom = N := by simpa using (Fintype.card_congr ω).symm
  refine (Proto.rbr_bind _ _).2 (s.mono fun a ha U => ?_)
  have := compiler_rbr_knowledge (St := Unit) (Rel := fun _ => Rel a) (εq := εq) (ε₁ := ε₁) A ((first_powers (s := 1)
    (As := As) hk hw cantor_basis (by omega) {0}).imp (fun _ _ _ => id) (by rwa [one_mul, hn]))
    (fun _ _ => direct_sound_S2 hk ha.1 ha.2) fun T hT =>
      (points_modulo hN hM ω t (As - 1) T (by omega)).trans hq
  obtain ⟨bad, b1, b2⟩ := (Proto.rbr_bind _ _).1 this (⟨0, rfl⟩, fun i _ => U i)
  refine ⟨bad, b1, fun χ hχ g => (Proto.rbr_bind _ _).2 (((Proto.rbr_bind _ _).1
    ((Proto.rbr_bind _ _).1 (b2 χ hχ (fun _ _ => g) ()))).mono fun o ho h => ?_)⟩
  obtain ⟨bq, c1, c2⟩ := ho h
  refine ⟨bq, c1, fun c hc q => ?_⟩
  have e : (fun (a : Fin 1) (i : Fin w) => ∑ j : Fin (r + 1),
      C ((χ (a, j)).1 * (χ (a, j)).2 ^ (i : ℕ)) * cantor F j) = fun _ => mul χ :=
    funext fun a => by rw [Subsingleton.elim a 0]; rfl
  have := c2 c hc ⟨q.1, ?_⟩
  · simpa only [e] using this
  rintro _ ⟨j, rfl⟩
  refine ⟨by simpa [agree, mul] using (q.2 j).1, fun E hE => ?_⟩
  rw [Set.mem_singleton_iff.1 hE, linEq_at_point]
  simpa [Fintype.sum_prod_type] using (q.2 j).2

/-- Honest rows pass. -/
theorem sealLast_complete (hN : 0 < N) (ω : Fin N ≃ Dom) (a : St) {π : St → Proto O}
    {y : O → Fin w × Unit → F} {adm : O → Set F[X]} (ε₁ εq : ℝ≥0) (A : Solver k r Dom (Fin w) Unit)
    (f : Fin w → F[X]) (hf : ∀ i, (f i).degree < k)
    (h : (π a).Complete fun o => ∑ i, C (y o (i, ())) * f i ∈ adm o) :
    (sealLast hN ω M t (.done a) π y adm ε₁ εq A).Complete Outcome.accept :=
  ⟨fun i => ev (f i), fun χ => ⟨⟨∑ i, mul χ i * f i, mem_degreeLT.2 (deg_sum_lt _ fun i _ => deg_mul_lt
    (natDegree_sum_le_of_forall_le _ _ fun j _ => (natDegree_C_mul_le _ _).trans
      ((natDegree_eq_of_degree_eq_some (cantor_deg _)).trans_le j.is_le)) (hf i) le_rfl)⟩,
    (Proto.complete_bind _ _).2 (h.mono fun o ho => ⟨⟨_, mem_degreeLT.2 (deg_sum_lt univ fun i _ =>
      deg_mul_lt (natDegree_C (y o (i, ()))).le (hf i) le_rfl)⟩, fun c => ⟨ho, fun j => by
        simp only [ev_sum, ev_mul, ev_C, and_self]⟩⟩)⟩⟩

/-- The 19 formats: slots, `R`, `N / 1024`, `k`, `t`, ground bits at the points, `A`, `r₀`. -/
def sealRows : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
  [(16, 4, 160, 42, 10, 18, 61, 6), (32, 4, 256, 70, 10, 18, 98, 9), (64, 4, 128, 126, 12, 17, 171, 14),
   (128, 5, 128, 120, 12, 16, 162, 13), (256, 5, 384, 233, 11, 19, 318, 27),
   (384, 5, 128, 346, 14, 18, 464, 31), (512, 4, 96, 58, 11, 19, 80, 7), (640, 4, 128, 72, 11, 19, 106, 9),
   (768, 4, 160, 86, 11, 18, 125, 10), (1024, 4, 224, 114, 11, 17, 164, 14),
   (1280, 4, 256, 143, 11, 18, 199, 17), (1536, 5, 320, 86, 10, 19, 130, 11),
   (2048, 5, 384, 114, 10, 20, 168, 15), (2560, 5, 448, 142, 10, 21, 209, 18),
   (3072, 5, 640, 170, 10, 18, 243, 22), (4096, 5, 768, 227, 10, 20, 335, 29),
   (5120, 5, 896, 283, 10, 21, 418, 35), (6144, 5, 640, 170, 10, 18, 243, 22),
   (8192, 5, 640, 227, 11, 21, 601, 24)]

theorem sealRows_numbers : ∀ x ∈ sealRows, let (_, R, n, k, t, g, A, r) := x
    0 < n ∧ 0 < k ∧ k + 3 * r < A ∧ A ≤ n * 1024 ∧ g ≤ 132 ∧
    ((2 ^ R : ℕ) / 2 ^ 128 : ℚ) ^ (r + 1) * (ch (n * 1024) (k + r + (r + 1)) / ch (A - (r + 1)) (k + r))
      ≤ 1 / 2 ^ 129 ∧
    ((A - 1 : ℕ) * (1 / (n * 1024 : ℕ) + 1 / 2 ^ 64) : ℚ) ^ t ≤ 1 / 2 ^ (132 - g) := by decide +kernel

/-- All 19 last levels: seeds err at most `2^-129` before their 8 ground bits, points `2^(g-132)`. -/
theorem seal_rows (hF : Fintype.card F = 2 ^ 128) (hM : M = 2 ^ 64) {sl R n g As : ℕ}
    (hx : (sl, R, n, k, t, g, As, r) ∈ sealRows) (hN : 0 < n * 1024) (ω : Fin (n * 1024) ≃ Dom)
    {past : Proto St} {π : St → Proto O} {y : O → Fin (2 ^ R) × Unit → F} {adm : O → Set F[X]}
    {Rel : St → Table F (Fin (2 ^ R) × Unit) k → Prop}
    (s : past.RBR fun a => S1 (Rel a) (π a) y adm ∧ S2 F (π a) y) (A : Solver k r Dom (Fin (2 ^ R)) Unit) :
    (sealLast hN ω M t past π y adm (1 / 2 ^ 129) (1 / 2 ^ (132 - g)) A).Knowledge Rel := by
  obtain ⟨-, a, b, -, -, c, d⟩ := sealRows_numbers _ hx
  simp only [← Rat.cast_le (K := ℝ), ch_eq] at c d
  refine sealLast_knowledge hN (hM ▸ Nat.two_pow_pos _) ω a Nat.one_le_two_pow b ?_ ?_ s A
  · rw [hF, bin]
    generalize 128 = u at c ⊢
    generalize 129 = v at c ⊢
    push_cast at c ⊢
    exact c
  · rw [hM]
    generalize 64 = u at d ⊢
    generalize 132 - g = v at d ⊢
    generalize As - 1 = z at d ⊢
    push_cast at d ⊢
    exact d
end TowerLevels
