import SuperlinearShares.Plane.Grid
import SuperlinearShares.Selectors.Embedding
import SuperlinearShares.Side.SimpleSchemes

/-!
# Examples that meet the definitions, and examples that fail
-/

namespace SuperlinearShares.Sanity

open Filter Finset AccessStructure

variable {P K : Type} {Γ Γ' : AccessStructure P}

/-- A perfect scheme fits only one access structure. So a scheme that leaks to an unauthorized set, or that withholds
the secret from an authorized one, is not perfect. -/
theorem perfect_for_one {σ : Scheme P K} (h : σ.IsPerfectFor Γ) (h' : σ.IsPerfectFor Γ') {A : Finset P}
    (hA : Γ.Authorized A) : Γ'.Authorized A := by_contra fun hA' => by
  have hidden := h'.privacy A hA'
  rw [Law.mutualInfo, h.correctness A hA, sub_zero] at hidden
  exact h.uncertain.ne' hidden

/-- The same holds with errors, as long as `2δ + ε < 1`. -/
theorem realizes_one {σ : Scheme P Bool} {δ ε : ℝ} (gap : 2 * δ + ε < 1) (h : σ.Realizes Γ δ ε)
    (h' : σ.Realizes Γ' δ ε) {A : Finset P} (hA : Γ.Authorized A) : Γ'.Authorized A :=
  by_contra fun hA' => by linarith [h.le_advantage hA, h'.advantage_le hA']

/-- A complete bipartite graph needs only one pad. -/
theorem exists_one_pad_scheme {G : SimpleGraph P} (side : P → Bool) (adj : ∀ v w, G.Adj v w ↔ side v ≠ side w) :
    ∃ σ : Scheme P Bool, σ.secretEntropy = 1 ∧ σ.IsPerfectFor (ofGraph G) ∧ ∀ v, σ.shareSize v ≤ 1 := by
  classical
  let share (s : Bool) (r : ZMod 2) (v : P) : ZMod 2 := (if side v then bit s else 0) + r
  refine ⟨_, ?_, perfect_of_pads share ?_ fun A hA s t => ?_, fun v => ?_⟩
  · rw [Scheme.secretEntropy, Scheme.ofDealer_uniform, Law.entropy_unif]
    simp
  · rintro A ⟨v, hv, w, hw, edge⟩ s t r r' same
    have at_v := same v hv
    have at_w := same w hw
    have ne := (adj v w).1 edge
    clear same
    apply bit_injective (F := ZMod 2)
    cases hv : side v <;> cases hw : side w <;> simp_all [share]
  · refine ⟨if ∃ v ∈ A, side v then bit t - bit s else 0, fun r v hv => ?_⟩
    cases h : side v
    · rw [ite_eq_right fun ⟨w, hw, h'⟩ => hA ⟨v, hv, w, hw, (adj v w).2 (by simp [h, h'])⟩]
      simp [share, h]
    · rw [ite_eq_left ⟨v, hv, h⟩]
      simp only [share, h, ite_true]
      ring
  · simpa using dealers_keep_sizes _ _ _ (fun s => law (share s)) v univ fun _ _ _ => mem_univ _

/-- A complete bipartite graph with an edge has information ratio one. -/
theorem one_pad_ratio [Fintype P] {G : SimpleGraph P} (side : P → Bool) (adj : ∀ v w, G.Adj v w ↔ side v ≠ side w)
    {v w : P} (edge : G.Adj v w) : (ofGraph G).informationRatio = 1 := by
  classical
  have : Nonempty P := ⟨v⟩
  obtain ⟨σ, one, perfect, short⟩ := exists_one_pad_scheme side adj
  refine le_antisymm (le_trans (csInf_le ⟨0, ?_⟩ ⟨_, σ, perfect, rfl⟩) (ciSup_le fun u => ?_)) ?_
  · rintro _ ⟨K, σ, perfect, rfl⟩
    exact Real.iSup_nonneg fun u => div_nonneg (σ.shareEntropy_nonneg u) perfect.uncertain.le
  · rw [one, div_one]
    exact (σ.shareEntropy_le_shareSize u).trans (short u)
  · simpa using (le_ratios (Γ := ofGraph G) (R := Unit) ⟨fun _ => v, fun _ _ _ => rfl⟩ (c := 1) fun K σ perfect => by
      have := perfect.nearly.step (v := v) (w := w) (F := ∅) (by simp [ofGraph]) (by simp [ofGraph])
        ⟨v, by simp, w, by simp, edge⟩
      rw [Fintype.sum_unique]
      show _ ≤ σ.shareEntropy v
      linarith [σ.cond_le_shareEntropy σ.secret v ∅, (σ.entropyGiven σ.secret).cond_nonneg v (insert w ∅)]).2

/-- The hypotheses of Theorem 12.1 are met by the grid, with `Δ⁴` edges on `3Δ³` points and lines. -/
theorem exists_points_and_lines (Δ : ℕ) :
    ∃ (P : Finset (ℝ × ℝ)) (L : Finset (AffineSubspace ℝ (ℝ × ℝ))) (E : Finset (P × L)),
      (∀ ℓ ∈ L, Module.finrank ℝ ℓ.direction = 1) ∧ (∀ e ∈ E, e.1.val ∈ e.2.val) ∧
      #P + #L ≤ 3 * Δ ^ 3 ∧ #E = Δ ^ 4 := by
  classical
  let D := gridDrawing Δ
  let point (p : GridPoint Δ) : ℝ × ℝ := (D.x p, D.y p)
  let line (ℓ : GridLine Δ) : AffineSubspace ℝ (ℝ × ℝ) := .mk' (0, D.intercept ℓ) (ℝ ∙ (1, D.slope ℓ))
  have mem (ℓ) (x y : ℝ) : (x, y) ∈ line ℓ ↔ y = D.slope ℓ * x + D.intercept ℓ := by
    simp only [line, AffineSubspace.mem_mk', Submodule.mem_span_singleton, Prod.ext_iff]
    simp only [Prod.smul_mk, smul_eq_mul, mul_one, vsub_eq_sub, Prod.mk_sub_mk, sub_zero, exists_eq_left]
    constructor <;> intro <;> linarith
  refine ⟨univ.image point, univ.image line, (incidences Δ).image fun e =>
    (⟨_, mem_image_of_mem point (mem_univ e.1)⟩, ⟨_, mem_image_of_mem line (mem_univ e.2)⟩), ?_, ?_, ?_, ?_⟩
  · refine forall_mem_image.2 fun ℓ _ => ?_
    rw [AffineSubspace.direction_mk']
    exact finrank_span_singleton fun zero => one_ne_zero (congrArg Prod.fst zero)
  · exact forall_mem_image.2 fun e he => (mem _ _ _).2 (D.incident _ _ he)
  · refine (add_le_add card_image_le card_image_le).trans_eq ?_
    simp only [card_univ, Fintype.card_prod, Fintype.card_fin]
    ring
  · refine (card_image_of_injective _ fun e e' same => ?_).trans (card_incidences Δ)
    obtain ⟨points, lines⟩ : point e.1 = point e'.1 ∧ line e.2 = line e'.2 := by simpa using same
    have at_zero := (mem e'.2 0 _).1 (lines ▸ (mem e.2 0 _).2 rfl)
    have at_one := (mem e'.2 1 _).1 (lines ▸ (mem e.2 1 _).2 rfl)
    exact Prod.ext (D.points_distinct _ _ (congrArg Prod.fst points) (congrArg Prod.snd points))
      (D.lines_distinct _ _ (by linarith) (by linarith))

/-- Theorem 12.1 needs its geometry: `K₃,₃` has nine edges, and a scheme with six bits in total. -/
theorem geometry_is_needed : ∃ σ : Scheme (Fin 3 ⊕ Fin 3) Bool,
    σ.IsPerfectFor (ofGraph (bipartiteGraph univ)) ∧
      ∑ v, σ.shareEntropy v < #(univ : Finset (Fin 3 × Fin 3)) * σ.secretEntropy := by
  obtain ⟨σ, one, perfect, short⟩ := exists_one_pad_scheme (G := bipartiteGraph (univ : Finset (Fin 3 × Fin 3)))
    Sum.isLeft (by rintro (v | v) (w | w) <;> simp [bipartiteGraph_adj])
  refine ⟨σ, perfect, (sum_le_sum fun v _ => (σ.shareEntropy_le_shareSize v).trans (short v)).trans_lt ?_⟩
  norm_num [one]

/-- Not every family needs long shares: stars, with centre `0`, do not. -/
theorem stars_are_easy {bound : ℕ → ℝ} (unbounded : Tendsto bound atTop atTop) :
    ¬NeedsOnAverage (fun _ => ofGraph (.fromRel fun v _ => v.val = 0)) bound := by
  rintro ⟨c, pos, needs⟩
  obtain ⟨n, needs, large, hn⟩ :=
    (needs.and (((unbounded.const_mul_atTop pos).eventually_gt_atTop 1).and (eventually_gt_atTop 0))).exists
  obtain ⟨σ, -, perfect, short⟩ := exists_one_pad_scheme (G := .fromRel fun (v : Fin n) _ => v.val = 0)
    (fun v => v.val = 0) fun v w => by simp only [SimpleGraph.fromRel_adj, Ne, Fin.ext_iff, decide_eq_decide]; omega
  refine large.not_ge ((needs _ σ perfect).trans ((div_le_one (Nat.cast_pos.2 hn)).2 ?_))
  exact (sum_le_sum fun v _ => short v).trans_eq (by simp)

open Complexity in
/-- Not every family is explicit, since there are only countably many machines. -/
theorem exists_not_explicit : ∃ Γ, ¬Explicit Γ := by
  have : Countable Move := (show Move.offset.Injective by
    rintro (_ | _ | _) (_ | _ | _) <;> simp [Move.offset]).countable
  have (s t : ℕ) : Countable (TuringMachine.Action s t) :=
    (show Function.Injective fun a : TuringMachine.Action s t => (a.1, a.2, a.3, a.4, a.5) by
      rintro ⟨⟩ ⟨⟩ ⟨⟩; rfl).countable
  have : Countable TuringMachine := Function.Surjective.countable
    (f := fun x : Σ s t : ℕ, Fin s × (Fin s → Option Bool → (Fin t → Option Bool) → TuringMachine.Action s t) =>
      TuringMachine.mk x.1 x.2.1 x.2.2.1 x.2.2.2) fun M => ⟨⟨M.1, M.2, M.3, M.4⟩, rfl⟩
  let family (B : Set ℕ) (n : ℕ) : AccessStructure (Fin n) :=
    ⟨fun A => n - 1 ∈ B ∧ A.Nonempty, fun _ _ sub h => ⟨h.1, h.2.mono sub⟩, by simp⟩
  by_contra! all
  choose M c computes using fun B => all (family B)
  have injective : M.Injective := fun B B' same => Set.ext fun n => by
    have := encode_injective ((computes B ⟨n + 1, univ⟩).unique (same ▸ computes B' ⟨n + 1, univ⟩))
    exact (and_congr_left_iff.1 (decide_eq_decide.1 this)) univ_nonempty
  have := injective.countable
  exact Function.cantor_injective _ (Countable.exists_injective_nat (Set ℕ)).choose_spec

/-- The total information ratio of the grid lies between `Δ⁴` and `Δ⁴ + Δ³` (Remark 12.5). -/
theorem grid_ratio {Δ : ℕ} (pos : 0 < Δ) :
    (ofGraph (bipartiteGraph (incidences Δ))).totalInformationRatio ∈ Set.Icc (Δ ^ 4 : ℝ) (Δ ^ 4 + Δ ^ 3) := by
  have : Nonempty (GridPoint Δ ⊕ GridLine Δ) := ⟨.inr (⟨0, pos⟩, ⟨0, Nat.mul_pos pos pos⟩)⟩
  refine ⟨(le_ratios (.refl _) fun K σ perfect => ?_).1, (bipartite_upper_bound _ _ _).2.trans_eq ?_⟩
  · simpa [card_incidences] using (gridDrawing Δ).edges_le_entropy .refl perfect.nearly
  · simp only [card_incidences, Fintype.card_prod, Fintype.card_fin]
    push_cast
    ring

/-- The hypothesis of Proposition 11.1 holds for some size of the shares. -/
theorem slices_have_schemes (P : Type) [Fintype P] : ∃ size : ℝ, 1 ≤ size ∧
    ∀ Γ : AccessStructure P, ∃ σ : Scheme P Bool, σ.Realizes Γ 0 0 ∧ ∀ v, σ.shareSize v ≤ size := by
  have : Finite (AccessStructure P) := .of_injective Authorized fun ⟨_, _, _⟩ ⟨_, _, _⟩ h => by simpa using h
  choose σ _ realizes using schemes_exist P
  obtain ⟨size, bound⟩ := Finite.exists_le fun x : AccessStructure P × P => (σ x.1).shareSize x.2
  exact ⟨max 1 size, le_max_left _ _, fun Γ => ⟨σ Γ, realizes Γ, fun v => (bound (Γ, v)).trans (le_max_right _ _)⟩⟩

end SuperlinearShares.Sanity
