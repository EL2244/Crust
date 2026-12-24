import SumsOfProducts.Splitting
import SumsOfProducts.Gathering.Labels

/-!
# Gathering shares at collectors (Section 10)

The shares of one digit's rows are gathered in three moves. The rows are given labels (`Gathering.Labels`). Each
intermediary splits the old shares, with teams of collectors as its helpers (`exists_pieces`). It then adds up products
of the pieces into a short table, which serves all the rows (`Gathering.Rows`).
-/

noncomputable section

namespace SumsOfProducts

open Filter Finset

/-- Step 2. For a place `p` and a label `s'`, the team of the point `q` consists of the other labels that agree with
`s'` at `q`. A label is on few teams, so the teams can act as helpers, and a piece is known to every collector on its
team. -/
theorem Gathering.exists_pieces (c Δ n ν k : ℕ) : ∃ c', ∀ᶠ u : ℕ in atTop,
    ∀ (R Ω Ξ Θ I : Type) [Fintype R] [Finite Ω] [Fintype Ξ] [Fintype Θ] [Fintype I] (lab : Labelling R n ν)
      (W : Ξ → Space Ω) (F : Ξ → Θ → Space Ω) (L : (Fin n → lab.Label) → Space Ω) (𝒦 : Set (Ω → 𝔽₂)) (m : ℕ)
      (σ : I → R → Ξ → Ω → 𝔽₂),
      IsTransferSystem Δ W F L → Fintype.card Ξ * Fintype.card Θ ≤ u → Fintype.card lab.Label ≤ u →
      u ≤ Fintype.card lab.Point ^ k → Fintype.card (I × R) ≤ u ^ c → 0 < m → m ≤ u ^ c →
      (∀ i τ ξ, σ i τ ξ ∈ computed c u m 𝒦 (W ξ)) →
      ∃ 𝒦', Extends c' u (m * u) {V | ∃ ξ θ, F ξ θ = V} 𝒦 (m * u ^ 4) 𝒦' ∧
        ∃ classOf : Ξ → R → Θ, ∀ i ξ θ, ∃ piece : R → Fin n → lab.Point → Ω → 𝔽₂,
          (∀ τ p, ∑ q, piece τ p q = σ i τ ξ) ∧ (∀ τ p q, piece τ p q ∈ computed c' u (m * u) 𝒦' (F ξ θ)) ∧
          ∀ τ, classOf ξ τ = θ → lab.KnowsPieces τ (computed c' u (m * u) 𝒦' (L (lab.labels τ))) piece := by
  obtain ⟨c', split⟩ := split_bits c (Δ * ν) k
  refine ⟨c', ?_⟩
  filter_upwards [split, eventually_ge_atTop n, eventually_gt_atTop 0] with u split n_le u_pos
  rintro R Ω Ξ Θ I _ _ _ _ _ lab W F L 𝒦 m σ ⟨classOf, transfer⟩ intermediaries labels points indices m_pos m_le held
  let sees (ξ θ p) (label : lab.Label) : Space Ω := ⨅ (s) (_ : classOf ξ s = θ) (_ : s p = label), L s
  let team (s' : lab.Label) (q : lab.Point) : Set lab.Label := {s | s ≠ s' ∧ lab.value s q = lab.value s' q}
  have few_teams (s' s) : {q | s ∈ team s' q}.ncard ≤ ν := by
    by_cases same : s = s'
    · simp [team, same]
    · exact (lab.few_agreements s s' same).trans' (Set.ncard_le_ncard fun _ h => h.2)
  have conversation (ξ θ p s') := split Ω lab.Point (I × R) (sharedPart Δ (F ξ θ) (sees ξ θ p)) _ 𝒦 m
    (fun j => σ j.1 j.2 ξ) (isShared_sharedPart.teams (team s') (few_teams s')) points indices m_pos m_le
    fun j => computed_mono_view le_rfl (transfer ξ θ p) (held _ _ _)
  choose said messages share share_mem sum_share using conversation
  obtain ⟨𝒦', all, heard⟩ := Extends.exists_common (𝒲 := {V | ∃ ξ θ, F ξ θ = V}) fun j : (Ξ × Θ) × Fin n × lab.Label =>
    (messages j.1.1 j.1.2 j.2.1 j.2.2).mono le_rfl le_rfl
      (fun _ hV => ⟨_, ⟨j.1.1, j.1.2, rfl⟩, (Set.mem_singleton_iff.1 hV).trans_le sharedPart_le⟩) le_rfl u_pos
      (Nat.mul_pos m_pos u_pos)
  refine ⟨𝒦', all.mono_length ?_, fun ξ τ => classOf ξ (lab.labels τ), fun i ξ θ =>
    ⟨fun τ p => share ξ θ p (lab.labels τ p) (i, τ), fun τ p => sum_share _ _ _ _ _, fun τ p q => ?_, ?_⟩⟩
  · simp only [Fintype.card_prod, Fintype.card_fin]
    exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul intermediaries (Nat.mul_le_mul n_le labels))).trans_eq (by ring)
  · exact computed_mono_view (heard ((ξ, θ), p, _)) (inf_le_left.trans sharedPart_le) (share_mem _ _ _ _ _ _)
  · intro τ in_class τ' p q differ agree
    exact computed_mono_view (heard ((ξ, θ), p, _))
      (inf_le_right.trans (iInf₂_le_of_le (lab.labels τ p) ⟨differ, agree⟩
        (iInf₂_le_of_le (lab.labels τ) in_class (iInf_le_of_le rfl le_rfl))))
      (share_mem ξ θ p (lab.labels τ' p) (i, τ') q)

/-- **Lemma 10.3.** The old players `ξ` hold shares `σ i τ ξ` for polynomially many rows `τ`. The collector of a row is
named by `n` labels from a set `S` of only `u ^ (1 / b)` elements. After a few messages, each sum `∑ ξ, σ i τ ξ` is a
bit that the collector of `τ` knows, plus a linear combination of `u ^ 4` bits `π i y` that do not depend on `τ`. -/
theorem gather_digit (ρ b : ℕ) : ∃ n : ℕ, ∀ c Δ : ℕ, ∃ c', ∀ᶠ u : ℕ in atTop,
    ∀ (R : Type) [Fintype R], Fintype.card R ≤ u ^ ρ →
    ∃ (S : Type) (_ : Fintype S) (labels : R → Fin n → S), Fintype.card S ^ b ≤ u ∧
      ∀ (Ω Ξ Θ I : Type) [Finite Ω] [Fintype Ξ] [Fintype Θ] [Fintype I] (W : Ξ → Space Ω) (F : Ξ → Θ → Space Ω)
        (L : (Fin n → S) → Space Ω) (𝒦 : Set (Ω → 𝔽₂)) (m : ℕ) (σ : I → R → Ξ → Ω → 𝔽₂),
        IsTransferSystem Δ W F L → Fintype.card Ξ * Fintype.card Θ ≤ u → Fintype.card I ≤ u ^ c → 0 < m → m ≤ u ^ c →
        (∀ i τ ξ, σ i τ ξ ∈ computed c u m 𝒦 (W ξ)) →
        ∃ 𝒦', Extends c' u (m * u) {V | ∃ ξ θ, F ξ θ = V} 𝒦 (m * u ^ 4) 𝒦' ∧
          ∃ (Y : Type) (_ : Fintype Y) (χ : R → Y → 𝔽₂) (π : I → Y → Ω → 𝔽₂), Fintype.card Y ≤ u ^ 4 ∧
            (∀ i y, ∃ ξ θ, π i y ∈ computed c' u (m * u) 𝒦' (F ξ θ)) ∧
            ∀ i τ, ∑ ξ, σ i τ ξ + ∑ y, χ τ y • π i y ∈ computed c' u (m * u) 𝒦' (L (labels τ)) := by
  obtain ⟨n, ν, k, labelling⟩ := Gathering.exists_labelling ρ b
  refine ⟨n, fun c Δ => ?_⟩
  obtain ⟨c', pieces⟩ := Gathering.exists_pieces (c + ρ) Δ n ν k
  refine ⟨1 + (ρ + (1 + c' + 1)), ?_⟩
  filter_upwards [labelling, pieces, eventually_ge_atTop n, eventually_gt_atTop 0] with u labelling pieces n_le u_pos
  intro R _ rows
  obtain ⟨lab, few_labels, few_points, many_points, few_entries⟩ := labelling R rows
  refine ⟨lab.Label, inferInstance, lab.labels, few_labels b b.le_succ, ?_⟩
  intro Ω Ξ Θ I _ _ _ _ W F L 𝒦 m σ transfer intermediaries indices m_pos m_le held
  have fanIn_pos := Nat.mul_pos m_pos u_pos
  obtain ⟨𝒦', messages, classOf, pieces⟩ := pieces R Ω Ξ Θ I lab W F L 𝒦 m σ transfer intermediaries
    (by simpa using few_labels 1 (by omega)) many_points
    (by rw [Fintype.card_prod, pow_add]; exact Nat.mul_le_mul indices rows) m_pos
    (m_le.trans (Nat.pow_le_pow_right u_pos (by omega)))
    fun i τ ξ => computed_mono (by omega) le_rfl le_rfl le_rfl u_pos m_pos (held i τ ξ)
  choose piece sum_piece piece_mem knows using pieces
  choose table table_mem collected using fun i ξ θ => lab.exists_table u_pos fanIn_pos
    (n_le.trans (Nat.le_mul_of_pos_left u m_pos)) few_points rows (sum_piece i ξ θ) (piece_mem i ξ θ)
  -- For each old player, a row uses the table of the intermediary who serves its class.
  classical
  refine ⟨𝒦', messages.mono (by omega) le_rfl (fun V hV => ⟨V, hV, le_rfl⟩) le_rfl u_pos fanIn_pos,
    (Ξ × Θ) × lab.Question × lab.Answer, inferInstance,
    fun τ y => if classOf y.1.1 τ = y.1.2 then lab.gives τ y.2 else 0, fun i y => table i y.1.1 y.1.2 y.2, ?_,
    fun i y => ⟨y.1.1, y.1.2, computed_mono (by omega) le_rfl le_rfl le_rfl u_pos fanIn_pos (table_mem _ _ _ _)⟩,
    fun i τ => ?_⟩
  · rw [Fintype.card_prod, Fintype.card_prod Ξ, pow_succ']
    exact Nat.mul_le_mul intermediaries few_entries
  have players : Fintype.card Ξ ≤ u ^ 1 :=
    (Fintype.card_le_of_injective (fun ξ => (ξ, classOf ξ τ)) fun _ _ => congrArg Prod.fst).trans
      (by simpa using intermediaries)
  refine Set.mem_of_eq_of_mem ?_ <| sum_mem_computed (T := univ) players
    (fun ξ _ => collected i ξ (classOf ξ τ) τ _ (knows i ξ _ τ rfl)) u_pos fanIn_pos
  rw [sum_add_distrib, Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine congrArg _ (sum_congr rfl fun ξ _ => ?_)
  rw [sum_eq_single_of_mem (classOf ξ τ) (mem_univ _) fun θ _ ne => by simp [ne.symm]]
  simp

end SumsOfProducts
