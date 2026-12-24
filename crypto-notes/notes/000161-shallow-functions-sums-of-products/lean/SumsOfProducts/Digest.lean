import SumsOfProducts.Referee
import SumsOfProducts.Digest.Batch

/-!
# One digest for polynomially many gates (Section 8)

The gates outnumber the players, so they are grouped into batches, and the same teams serve every batch. The digest of a
batch is again a list of polynomials of constant degree. So the digests are grouped into batches in their turn, up a
tree of constant height (Figure 1), and only the digest at the root is kept.
-/

noncomputable section

namespace SumsOfProducts

open Filter

/-- A family of lists can be spread over a larger set of indices, with empty lists in the gaps. -/
theorem exists_padded_lists {α I : Type} (J : Type) [Fintype I] [Fintype J] (fits : Fintype.card I ≤ Fintype.card J)
    {m : ℕ} {S : Set α} {Γ : I → Set α} (lists : ∀ i, IsList m S (Γ i)) :
    ∃ (Γ' : J → Set α) (place : I → J), (∀ j, IsList m S (Γ' j)) ∧ Γ = Γ' ∘ place := by
  classical
  obtain ⟨place⟩ := Function.Embedding.nonempty_of_card_le fits
  refine ⟨Function.extend place Γ fun _ => ∅, place, fun j => ?_,
    funext fun i => (place.injective.extend_apply _ _ i).symm⟩
  rw [Function.extend_def]
  split_ifs
  exacts [lists _, .empty]

namespace PlayerSystem

/-- The number of a team has so few bits that the monomials of degree `n` in them are few. -/
theorem eventually_few_bits (A n : ℕ) : ∀ᶠ u : ℕ in atTop, ∃ b, u ^ A ≤ 2 ^ b ∧ (b + 1) ^ n ≤ u := by
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = 2 * n + 1 := ⟨_, rfl⟩
  filter_upwards [eventually_exists_root (κ := κ) (by omega) (eventually_gt_atTop (2 * κ * A))]
    with u ⟨t, large, _, lower, upper⟩
  refine ⟨t * (2 * κ * A), ?_, ?_⟩
  · calc u ^ A ≤ (t ^ (2 * κ)) ^ A := by gcongr
      _ ≤ ((2 ^ t) ^ (2 * κ)) ^ A := by gcongr; exact Nat.lt_two_pow_self.le
      _ = _ := by ring
  · calc _ ≤ (t ^ 2) ^ n := Nat.pow_le_pow_left (by nlinarith [Nat.zero_le (2 * κ * A)]) n
      _ ≤ t ^ κ := by rw [← pow_mul]; exact Nat.pow_le_pow_right (by omega) (by omega)
      _ ≤ u := lower

/-- One batch has a digest, if there are `u ^ c` players for each of its lists. -/
theorem batch_hasDigest (Δ D : ℕ) : ∃ D' c, ∀ A, ∀ᶠ u : ℕ in atTop,
    ∀ (Ω P : Type) [Finite Ω] [Fintype P] (S : PlayerSystem Ω P Δ) (N m : ℕ) (Γ : Fin N → Set (Ω → 𝔽₂)),
      N * u ^ c ≤ Fintype.card P → N ≤ u ^ A → 0 < m → m ≤ u ^ A → (∀ a, IsList m (polys D S.vars) (Γ a)) →
      S.HasDigest (m * u ^ c) D' Γ := by
  refine ⟨3 ^ (D * Δ) * D, 5 * (D * Δ), fun A => ?_⟩
  filter_upwards [exists_division (A + 5 * (D * Δ)), eventually_few_bits A (3 ^ (D * Δ) * D * Δ), eventually_ge_atTop 3]
    with u ⟨k, _, hk, referee⟩ ⟨b, bits, short⟩ hu Ω P _ _ S N m Γ players few m_pos length lists
  obtain ⟨team, disjoint, -, large⟩ :=
    exists_disjointTeams (Fin N) (E := (Set.univ : Set P)) (n := u ^ (5 * (D * Δ))) (by simpa using players)
  have size : k ^ (D * Δ) ≤ u ^ (5 * (D * Δ)) :=
    (Nat.pow_le_pow_left hk _).trans (Nat.pow_le_pow_right (by omega) (by omega))
  exact hasDigest_of_teams hu hk referee (by simpa using few.trans bits) (D * Δ) disjoint
    (fun a => size.trans (large a)) m_pos (by rw [pow_add]; gcongr) short fun a => (lists a).mono le_rfl polys_le_seen

/-- A tree of `H` levels of batches has one digest, and needs about as many players as one batch. -/
theorem tree_hasDigest (Δ H D : ℕ) : ∃ D' c, ∀ A, ∀ᶠ u : ℕ in atTop,
    ∀ (Ω P : Type) [Finite Ω] [Fintype P] (S : PlayerSystem Ω P Δ) (N m : ℕ) (Γ : (Fin H → Fin N) → Set (Ω → 𝔽₂)),
      N * u ^ c ≤ Fintype.card P → N ≤ u ^ A → 0 < m → m ≤ u ^ A → (∀ a, IsList m (polys D S.vars) (Γ a)) →
      S.HasDigest (m * u ^ c) D' Γ := by
  induction H generalizing D with
  | zero =>
    -- A single list is its own digest.
    refine ⟨D, 0, fun A => .of_forall fun u Ω P _ _ S N m Γ _ _ _ _ lists => ?_⟩
    refine ⟨Γ Fin.elim0, by simpa using lists _, fun a => ⟨fun _ => ∅, fun _ => .empty, ?_⟩⟩
    rw [Subsingleton.elim a Fin.elim0]
    exact le_sup_left
  | succ H ih =>
    obtain ⟨D₁, c₁, batch⟩ := batch_hasDigest Δ D
    obtain ⟨D₂, c₂, tree⟩ := ih D₁
    refine ⟨D₁ + D₂, c₁ + c₂ + 1, fun A => ?_⟩
    filter_upwards [batch A, tree (A + c₁), eventually_ge_atTop 2]
      with u batch tree hu Ω P _ _ S N m Γ players few m_pos length lists
    have grow {i j : ℕ} (h : i ≤ j) : u ^ i ≤ u ^ j := Nat.pow_le_pow_right (by omega) h
    have enough {c : ℕ} (h : c ≤ c₁ + c₂ + 1) : N * u ^ c ≤ Fintype.card P :=
      players.trans' (Nat.mul_le_mul_left N (grow h))
    choose Ψ digests lower using fun rest : Fin H → Fin N =>
      batch Ω P S N m (fun a => Γ (Fin.cons a rest)) (enough (by omega)) few m_pos length fun a => lists _
    obtain ⟨Φ, list, upper⟩ := tree Ω P S N (m * u ^ c₁) Ψ (enough (by omega)) (few.trans (grow (by omega)))
      (by positivity) (by rw [pow_add]; gcongr) digests
    have total : m * u ^ c₁ * u ^ c₂ + m * u ^ c₁ ≤ m * u ^ (c₁ + c₂ + 1) :=
      calc _ ≤ m * u ^ c₁ * u ^ c₂ * 2 := by
            rw [mul_two]; exact Nat.add_le_add_left (Nat.le_mul_of_pos_right _ (by positivity)) _
        _ ≤ m * u ^ c₁ * u ^ c₂ * u := by gcongr
        _ = _ := by ring
    refine ⟨Φ, list.mono (by omega) (polys_mono (by omega) le_rfl), fun a => ?_⟩
    rw [← Fin.cons_self_tail a]
    exact (((upper _).mono le_rfl (Nat.le_add_left _ _)).trans ((lower _ _).mono le_rfl (Nat.le_add_right _ _))).mono
      total le_rfl

end PlayerSystem

/-- **Lemma 8.1.** Each variable in `Z` is missed by at most `Δ` of the players, and the gates `i` have lists `Γ i` of
`m` polynomials as arguments. There is one digest `Ψ` of `m t` polynomials such that every function of any `Γ i` is a
function of the digest plus shares, and a player's share is a function of a short list of polynomials that the player
sees. -/
theorem exists_digest (A Δ D : ℕ) : ∃ D', ∀ᶠ t : ℕ in atTop,
    ∀ (Ω P I : Type) [Finite Ω] [Fintype P] [Fintype I] (Z : Set (Ω → 𝔽₂)) (sees : P → Set (Ω → 𝔽₂)) (m : ℕ)
      (Γ : I → Set (Ω → 𝔽₂)),
      t ≤ Fintype.card P → Fintype.card I ≤ t ^ A → m ≤ t ^ A → (∀ z ∈ Z, {v | z ∉ sees v}.ncard ≤ Δ) →
      (∀ i, IsList m (polys D Z) (Γ i)) →
      ∃ Ψ, IsList (m * t) (polys D' Z) Ψ ∧ ∀ i, ∃ Υ : P → Set (Ω → 𝔽₂),
        (∀ v, IsList (m * t) (polys D' (Z ∩ sees v)) (Υ v)) ∧ 𝒟 (Γ i) ≤ 𝒟 Ψ ⊔ ⨆ v, 𝒟 (Υ v) := by
  obtain ⟨D', c, tree⟩ := PlayerSystem.tree_hasDigest Δ (4 * A) D
  refine ⟨D', ?_⟩
  -- A batch has `u ^ (c + 1)` lists, which is about the square root of `t`.
  filter_upwards [eventually_exists_root (κ := 2 * (c + 1)) (by omega)
    ((tree ((c + 1) * (4 * A + 1))).and (eventually_gt_atTop 0))]
    with t ⟨u, ⟨tree, u_pos⟩, _, lower, upper⟩ Ω P I _ _ _ Z sees m Γ players few length bounded lists
  obtain rfl | m_pos := m.eq_zero_or_pos
  · refine ⟨∅, .empty, fun i => ⟨fun _ => ∅, fun _ => .empty, le_sup_of_le_left (determined_mono ?_)⟩⟩
    exact ((Set.ncard_eq_zero (lists i).finite).1 (Nat.le_zero.1 (lists i).length_le)).le
  have below {i : ℕ} (h : i ≤ 2 * (c + 1)) : u ^ i ≤ t := (Nat.pow_le_pow_right u_pos h).trans lower
  have leaves : t ^ A ≤ u ^ ((c + 1) * (4 * A)) :=
    (Nat.pow_le_pow_left upper A).trans_eq (by rw [← pow_mul]; exact congrArg (u ^ ·) (by ring))
  obtain ⟨Γ, place, padded, rfl⟩ :=
    exists_padded_lists (Fin (4 * A) → Fin (u ^ (c + 1))) (by simpa [← pow_mul] using few.trans leaves) lists
  obtain ⟨Ψ, list, serves⟩ := (tree Ω P ⟨Z, sees, bounded⟩ (u ^ (c + 1)) m Γ
    (by rw [← pow_add]; exact (below (by omega)).trans players)
    (Nat.pow_le_pow_right u_pos (Nat.le_mul_of_pos_right _ (by omega))) m_pos
    (length.trans (leaves.trans (Nat.pow_le_pow_right u_pos (Nat.mul_le_mul_left _ (by omega))))) padded).mono
    (Nat.mul_le_mul_left m (below (by omega))) le_rfl
  exact ⟨Ψ, list, fun i => serves (place i)⟩

end SumsOfProducts
