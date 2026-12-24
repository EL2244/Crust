import SumsOfProducts.Layers.OneLayer

/-!
# Induction over the layers (Lemma 12.3)

Each input bit starts out in somebody's view, and each layer passes the shares of all the wires so far to new players.

The fan-in grows by `u ^ (5 H + 3)` with each layer, where the paper has `u ^ (5 H + 2)`.
-/

noncomputable section

namespace SumsOfProducts

open Filter Set

variable {X P P' : Type} [Fintype X] [Fintype P] [Fintype P']

theorem HasLayers.ncard_le {B K r : ℕ} {S : Set (BoolFun X)} (h : HasLayers B K r S) :
    S.ncard ≤ Fintype.card X + r * B := by
  induction h with
  | inputs => exact (ncard_range_le _).trans (Nat.le_add_right _ _)
  | layer gates _ few _ ih =>
    refine (ncard_union_le _ _).trans ?_
    rw [ncard_coe_finset, Nat.succ_mul]
    omega

theorem HasLayers.isList {B K r N : ℕ} {S T : Set (BoolFun X)} (h : HasLayers B K r S)
    (size : Fintype.card X + r * B < N) (one : 1 ∈ T) (subset : S ⊆ T) : IsList N T (insert 1 S) :=
  ⟨toFinite _, (ncard_insert_le _ _).trans (h.ncard_le.trans_lt size), insert_subset one subset⟩

theorem IsGateOn.mem_gates {Ω : Type} {K : ℕ} {𝒦 S : Set (Ω → 𝔽₂)} {g : Ω → 𝔽₂} (h : IsGateOn K S g) :
    g ∈ gates K 𝒦 (affine S) := by
  obtain ⟨φ, arg, isAffine, eq⟩ := h
  exact ⟨range arg, .range (by simp) isAffine,
    funext eq ▸ comp_mem_determined φ fun k => subset_determined (.inr ⟨k, rfl⟩)⟩

/-! ## The protocol -/

/-- For any circuit of `s` layers and size below `u ^ (ρ H)`, a few messages from speakers with views in `𝒲` leave the
players `U` with shares of every sum of its wires. -/
def CanRun (c u ρ H s : ℕ) (𝒲 : Set (View X)) (U : P → View X) : Prop :=
  ∀ (Y : Type) [Fintype Y] (B m : ℕ) (S : Set (BoolFun (X ⊕ Y))), 0 < m → m ≤ u ^ (ρ * H) →
    Fintype.card (X ⊕ Y) + s * B < u ^ (ρ * H) → HasLayers B m s S →
    ∃ 𝒦, Extends c u (m * u ^ ((5 * H + 3) * s)) (seen Y '' 𝒲) ∅ (m * u ^ ((5 * H + 3) * s) * u ^ ρ) 𝒦 ∧
      ↑(affine S) ⊆ shares c u (m * u ^ ((5 * H + 3) * s)) 𝒦 fun v => seen Y (U v)

theorem canRun_zero [DecidableEq X] [Nonempty X] {u ρ H : ℕ} {U : P → View X} (u_pos : 0 < u)
    (cover : ∀ x, ∃ v, Pi.single x 1 ∈ U v) : CanRun (ρ * H + 1) u ρ H 0 ∅ U := by
  intro Y _ B m S m_pos _ size layers
  have held {v : P} {f} (h : f ∈ seen Y (U v)) :
      f ∈ shares 1 u (m * u ^ ((5 * H + 3) * 0)) ∅ fun v => seen Y (U v) :=
    computed_subset_shares v (mem_computed_of_mem h)
  obtain ⟨anyone, -⟩ := cover (Classical.arbitrary X)
  refine ⟨∅, .refl,
    span_subset_shares (layers.isList size (held (v := anyone) (Submodule.mem_sup_right one_mem_affine)) ?_)⟩
  cases layers
  rintro _ ⟨x | y, rfl⟩
  · obtain ⟨v, sees⟩ := cover x
    exact held (v := v) (Submodule.mem_sup_left ⟨_, sees, by simp [parity]⟩)
  · exact held (v := anyone) (Submodule.mem_sup_right (subset_affine ⟨y, rfl⟩))

theorem CanRun.succ {c₀ c₁ u ρ H s : ℕ} {𝒲 𝒲' : Set (View X)} {U : P → View X} {U' : P' → View X}
    (run : CanRun c₀ u ρ H s 𝒲 U) (evaluate : CanEvaluate (c₀ + (ρ * H + (5 * H + 3) * s)) c₁ u ρ H 𝒲' U U')
    (hu : 2 ≤ u) : CanRun (c₀ + (ρ * H + c₁)) u ρ H (s + 1) (𝒲 ∪ 𝒲') U' := by
  intro Y _ B m S m_pos hm size layers
  have u_pos : 0 < u := by omega
  obtain _ | ⟨top, below, -, areGates⟩ := id layers
  obtain ⟨𝒦₀, talk₀, held₀⟩ := run Y B m _ m_pos hm (by rw [Nat.succ_mul] at size; omega) below
  have fanIn : m * u ^ ((5 * H + 3) * (s + 1)) = m * u ^ ((5 * H + 3) * s) * u ^ (5 * H + 2) * u := by ring
  have m_le : m ≤ m * u ^ ((5 * H + 3) * s) := Nat.le_mul_of_pos_right m (by positivity)
  have polynomial : m * u ^ ((5 * H + 3) * s) ≤ u ^ (c₀ + (ρ * H + (5 * H + 3) * s)) :=
    (Nat.mul_le_mul_right _ hm).trans (pow_add u _ _ ▸ Nat.pow_le_pow_right u_pos (Nat.le_add_left _ _))
  rw [fanIn]
  generalize m * u ^ ((5 * H + 3) * s) = m₀ at *
  have m₀_pos : 0 < m₀ := by omega
  replace held₀ := held₀.trans (shares_mono (Nat.le_add_right c₀ (ρ * H + (5 * H + 3) * s)) le_rfl le_rfl)
  -- The old wires are carried along as gates with one argument.
  obtain ⟨𝒦₁, talk₁, held₁⟩ := evaluate Y 𝒦₀ _ m₀ m₀_pos polynomial <|
    layers.isList size (mem_gates_of_mem_determined one_mem_determined) <|
      union_subset ((subset_affine.trans held₀).trans (subset_gates m₀_pos))
        fun g hg => gates_mono m_le le_rfl held₀ (areGates g hg).mem_gates
  have first : m₀ ≤ m₀ * u ^ (5 * H + 2) := Nat.le_mul_of_pos_right _ (by positivity)
  generalize m₀ * u ^ (5 * H + 2) = m₁ at *
  have m₁_pos : 0 < m₁ := by omega
  have second : m₁ ≤ m₁ * u := Nat.le_mul_of_pos_right _ u_pos
  refine ⟨𝒦₁, ((talk₀.mono (by omega) (first.trans second) (seen_speakers subset_union_left) le_rfl).trans
    (talk₁.mono (by omega) second (seen_speakers subset_union_right) le_rfl)).mono_length ?_, ?_⟩
  · rw [← add_mul]
    exact Nat.mul_le_mul_right _ (by nlinarith)
  · rw [insert_subset_iff] at held₁
    exact (span_subset_shares (layers.isList size held₁.1 held₁.2)).trans (shares_mono (by omega) second le_rfl)

/-! ## The views -/

/-- The first players: the plain grid, with as many axes as fit. -/
theorem exists_first_players {W : ℕ} (hW : 2 ≤ W) (ρ H b lo η : ℕ) {u : ℕ} (large : W ^ (lo + 1) ≤ u)
    (hX : u ≤ Fintype.card X) :
    ∃ (l : ℕ) (F : TensorFamily X W l), F.Fits u 1 1 b lo (2 * (lo + 1)) η ∧ CanRun (ρ * H + 1) u ρ H 0 ∅ F.view := by
  classical
  have W_pos : 0 < W := by omega
  have base : 1 < W ^ (lo + 1) := Nat.one_lt_pow lo.succ_ne_zero hW
  have u_pos : 0 < u := by omega
  have : Nonempty X := Fintype.card_pos_iff.1 (by omega)
  have lower := Nat.pow_log_le_self (W ^ (lo + 1)) u_pos.ne'
  have upper := (Nat.lt_pow_succ_log_self base u).le
  have l_pos := Nat.log_pos base large
  generalize Nat.log (W ^ (lo + 1)) u = l at *
  rw [← pow_mul] at lower upper
  obtain ⟨F, bounded, cover⟩ := TensorFamily.exists_grid (X := X) (l := l) W_pos
    ((pow_le_of_pow_le u_pos (by nlinarith) lower).trans hX)
  refine ⟨l, F, (bounded.mono le_rfl (pow_one W).ge le_rfl (Nat.zero_le _)).fits (by rwa [one_pow]) ?_ ?_,
    canRun_zero u_pos cover⟩ <;> rw [← pow_mul]
  · exact pow_le_of_pow_le u_pos (by nlinarith) lower
  · exact upper.trans (Nat.pow_le_pow_right W_pos (by simp only [Nat.succ_eq_add_one]; nlinarith))

/-- **Lemma 12.3.** A constant number of layers leaves all the views smaller than the input by a power of `u`. -/
theorem exists_players {a ρ : ℕ} (hρ : 0 < ρ) (H s : ℕ) (ha : 8 * (s * H + 1) ≤ a) {b : ℕ} (hb : 0 < b) :
    ∃ Λ : ℕ, ∀ lo : ℕ, ∃ hi : ℕ, ∀ᶠ w : ℕ in atTop, ∀ η, ∃ c, ∀ᶠ u : ℕ in atTop,
      ∀ (X : Type) [Fintype X], u ≤ Fintype.card X →
        ∃ (l : ℕ) (F : TensorFamily X (w ^ a) l) (𝒲 : Set (View X)), F.Fits u Λ (w ^ (s * H)) b lo hi η ∧
          IsList (s * ((2 * H + 1) * u ^ ρ)) (smallViews X (8 * hi) u) 𝒲 ∧ CanRun c u ρ H s 𝒲 F.view := by
  induction s generalizing b with
  | zero =>
    refine ⟨1, fun lo => ⟨2 * (lo + 1), ?_⟩⟩
    filter_upwards [eventually_ge_atTop 2] with w hw η
    refine ⟨ρ * H + 1, ?_⟩
    filter_upwards [eventually_ge_atTop ((w ^ a) ^ (lo + 1))] with u large X _ hX
    obtain ⟨l, F, fits, run⟩ := exists_first_players (Nat.one_lt_pow (by omega) hw) ρ H b lo η large hX
    exact ⟨l, F, ∅, by simpa using fits, .empty, run⟩
  | succ s ih =>
    rw [Nat.succ_mul s H] at ha ⊢
    obtain ⟨Λ, before⟩ := ih (by omega) (b := 36 * b ^ 2) (by positivity)
    obtain ⟨lo, layer⟩ := exists_next_players (a := a) (by omega) hb hρ H Λ
    obtain ⟨hi, before⟩ := before lo
    obtain ⟨Λ', layer⟩ := layer hi
    refine ⟨Λ', fun lo' => ⟨2 * (lo' + 1) * hi, ?_⟩⟩
    filter_upwards [before, layer, eventually_ge_atTop 2] with w before layer hw η
    obtain ⟨c₀, before⟩ := before (2 * η + 8 * hi)
    obtain ⟨c₁, layer⟩ := layer lo' η (c₀ + (ρ * H + (5 * H + 3) * s))
    refine ⟨c₀ + (ρ * H + c₁), ?_⟩
    filter_upwards [before, layer, eventually_ge_atTop 2] with u before layer hu X _ hX
    obtain ⟨l, F, 𝒲, fits, speakers, run⟩ := before X hX
    obtain ⟨l', F', 𝒲', fits', speakers', evaluate⟩ := layer X l (w ^ (s * H)) F (by positivity)
      (by rw [← pow_add]; exact thin_of_le hw ha) fits
    refine ⟨l', F', 𝒲 ∪ 𝒲', by rwa [pow_add], ?_, run.succ evaluate hu⟩
    rw [Nat.succ_mul s]
    exact (speakers.union speakers').mono le_rfl
      (smallViews_mono (Nat.mul_le_mul_left 8 (Nat.le_mul_of_pos_left hi (by omega))))

end SumsOfProducts
