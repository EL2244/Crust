import SumsOfProducts.Splitting.Exchange
import Shared.Algebra.Fields.Defs

/-!
# A tree of exchanges (Step 6 of Proposition 9.7)

One exchange divides the number of lists by `p ^ (d * d)`, and multiplies their length and the number of helpers by only
`p ^ (d + 1)`. So `d` exchanges dispose of `p ^ d ^ 3` lists at a cost of about `p ^ (2 * d ^ 2)`, which is as small a
power of their number as we like.

The paper makes all the exchanges and then multiplies out. Here they are made one at a time: the helpers stand in a
grid, whose rows make the first exchange and whose columns do the rest.
-/

noncomputable section

namespace SumsOfProducts.Splitting

open Filter

/-- If the helpers stand in a grid, then its rows share the view, and so do its columns. -/
theorem exists_rows_columns {Ω P : Type} (P₁ P₂ : Type) [Fintype P] [Fintype P₁] [Fintype P₂] {Δ : ℕ} {V : Space Ω}
    {U : P → Space Ω} (shared : IsShared Δ V U) (enough : Fintype.card P₁ * Fintype.card P₂ ≤ Fintype.card P) :
    ∃ (seat : P₁ × P₂ ↪ P) (U₁ : P₁ → Space Ω) (U₂ : P₂ → Space Ω),
      IsShared Δ V U₁ ∧ IsShared Δ V U₂ ∧ ∀ x, U₁ x.1 ⊔ U₂ x.2 ≤ U (seat x) := by
  obtain ⟨seat⟩ : Nonempty (P₁ × P₂ ↪ P) := Function.Embedding.nonempty_of_card_le (by simpa using enough)
  have lines {Q : Type} [Finite Q] (line : P₁ × P₂ → Q) :
      IsShared Δ V fun q => ⨅ v ∈ seat '' {x | line x = q}, U v := by
    rw [← mul_one Δ]
    refine shared.teams _ fun v => Set.ncard_le_one_iff_subsingleton.2 ?_
    rintro q ⟨x, on, rfl⟩ q' ⟨x', on', same⟩
    exact Eq.trans (Eq.symm on) (seat.injective same ▸ on')
  exact ⟨seat, _, _, lines Prod.fst, lines Prod.snd,
    fun x => sup_le (iInf₂_le (seat x) ⟨x, rfl, rfl⟩) (iInf₂_le (seat x) ⟨x, rfl, rfl⟩)⟩

variable {j : ℕ}

/-- With `l` exchanges, `p ^ ((d + 1) * l)` helpers take over `p ^ (d * d * l)` lists. -/
theorem split_tree (h : BitsSplit (j + 1)) (d Δ l c : ℕ) : ∃ c', ∀ᶠ p : ℕ in atTop,
    ∀ (Ω K P I : Type) [Finite Ω] [Field K] [Fintype K] [Fintype P] [Fintype I] (V : Space Ω) (U : P → Space Ω)
      (𝒦 : Set (Ω → 𝔽₂)) (m : ℕ) (Γ : I → Set (Ω → 𝔽₂)), Fintype.card K = p → IsShared Δ V U →
      p ^ ((d + 1) * l) ≤ Fintype.card P → Fintype.card I ≤ p ^ (d * d * l) → 0 < m → m ≤ p ^ c →
      (∀ i, IsList m (sumsAt (j + 1) c p m 𝒦 V) (Γ i)) →
      CanSplit (j + 1) c' p (m * p ^ (d * d + 3 + (d + 2) * l)) V U 𝒦 Γ := by
  induction l generalizing c with
  | zero =>
    -- The last list is read out.
    refine ⟨c + j, ?_⟩
    filter_upwards [eventually_gt_atTop 0] with p p_pos Ω K P I _ _ _ _ _ V U 𝒦 m Γ _ _ helpers few m_pos _ lists
    have : Nonempty P := Fintype.card_pos_iff.1 helpers
    have longer : m ≤ m * p ^ (d * d + 3 + (d + 2) * 0) := Nat.le_mul_of_pos_right m (by positivity)
    exact canSplit_of_digest (by omega) p_pos (by positivity)
      ((IsList.iUnion lists).mono ((Nat.mul_le_mul_right m few).trans ((one_mul m).trans_le longer))
        (sumsAt_mono (by omega) le_rfl longer le_rfl le_rfl p_pos))
      fun i => ⟨fun _ => ∅, fun _ => .empty, le_sup_of_le_left (determined_mono (Set.subset_iUnion Γ i))⟩
  | succ l ih =>
    obtain ⟨c₁, first⟩ := exchange h d (c + d * d * l) Δ
    obtain ⟨c₂, rest⟩ := ih (c + (d + 1) + c₁)
    refine ⟨c₁ + c₂, ?_⟩
    filter_upwards [first, rest, eventually_ge_atTop 2]
      with p first rest hp Ω K P I _ _ _ _ _ V U 𝒦 m Γ size shared helpers few m_pos short lists
    have p_pos : 0 < p := by omega
    have grow {a b : ℕ} (h : a ≤ b) : p ^ a ≤ p ^ b := Nat.pow_le_pow_right p_pos h
    obtain ⟨seat, U₁, U₂, rows, columns, sees⟩ := exists_rows_columns (Helper K d) (Fin (p ^ ((d + 1) * l))) shared
      (helpers.trans' (le_of_eq (by rw [card_helper, size, Fintype.card_fin]; ring)))
    obtain ⟨Γ, place, padded, rfl⟩ := exists_padded_lists (Name K d × Fin (p ^ (d * d * l)))
      (few.trans_eq (by rw [Fintype.card_prod, card_name, size, Fintype.card_fin]; ring)) lists
    obtain ⟨𝒦₁, Γ', said₁, lists', exchanged⟩ := first Ω K _ V U₁ 𝒦 m Γ size rows
      ((Fintype.card_fin _).trans_le (grow (by omega))) m_pos (short.trans (grow (by omega)))
      fun x => (padded x).mono le_rfl (sumsAt_mono (by omega) le_rfl le_rfl le_rfl le_rfl p_pos)
    obtain ⟨𝒦₂, said₂, isSplit⟩ := rest Ω K _ _ V U₂ 𝒦₁ (m * p ^ (d + 1)) Γ' size columns (by simp) (by simp)
      (by positivity) ((Nat.mul_le_mul_right _ short).trans ((pow_add p _ _).ge.trans (grow (by omega))))
      fun i => (lists' i).mono le_rfl <|
        sumsAt_mono (by omega) le_rfl (Nat.mul_le_mul_left m (Nat.le_self_pow d.succ_ne_zero p)) le_rfl le_rfl p_pos
    have total {a : ℕ} (h : a ≤ d * d + 3) :
        m * p ^ a + m * p ^ (d + 1) * p ^ (d * d + 3 + (d + 2) * l) ≤ m * p ^ (d * d + 3 + (d + 2) * (l + 1)) := by
      rw [mul_assoc, ← pow_add, Nat.mul_succ (d + 2) l]
      exact add_le_mul_pow hp (by omega) (by omega)
    refine ⟨𝒦₂, said₁.trans said₂ (total le_rfl) p_pos (by positivity), fun i => ?_⟩
    obtain ⟨Ξ, done, determined⟩ := exchanged (place i)
    exact ((done.mono le_rfl le_rfl le_rfl said₂.subset p_pos).pair (isSplit _) determined (total (by omega))
      p_pos).recast seat sees

/-- If single `(j + 1)`-sums split, then so do lists of them. -/
theorem BitsSplit.lists (h : BitsSplit (j + 1)) : ListsSplit (j + 1) := by
  intro c Δ
  obtain ⟨d, hd⟩ : ∃ d, d = 14 * c + 1 := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e, e = d * d + 3 + (d + 2) * d := ⟨_, rfl⟩
  have room : 2 * e * c ≤ d * d * d :=
    calc 2 * e * c ≤ 2 * (7 * (d * d)) * c := by gcongr; nlinarith [Nat.le_mul_self d, Nat.zero_le c]
      _ = d * d * (14 * c) := by ring
      _ ≤ d * d * d := Nat.mul_le_mul_left _ (by omega)
  obtain ⟨c', tree⟩ := split_tree h d Δ d (2 * e * c)
  refine ⟨c', ?_⟩
  filter_upwards [eventually_exists_root (κ := e) (by omega) (tree.and (eventually_gt_atTop 0)), eventually_gt_atTop 0]
    with t ⟨p, ⟨tree, p_pos⟩, ⟨a, a_pos, power⟩, lower, upper⟩ t_pos
      Ω P I _ _ _ V U 𝒦 m Γ shared helpers few m_pos short lists
  obtain ⟨𝒦', said, isSplit⟩ := tree Ω (GaloisField 2 a) P I V U 𝒦 m Γ
    (power ▸ GaloisField.fintype_card 2 a a_pos) shared
    ((Nat.pow_le_pow_right p_pos (by nlinarith [Nat.zero_le (d * d), Nat.zero_le d])).trans (lower.trans helpers))
    (few.trans ((pow_le_of_le_pow upper c).trans (Nat.pow_le_pow_right p_pos room))) m_pos
    (short.trans (pow_le_of_le_pow upper c)) fun i => (lists i).mono le_rfl (sumsAt_rescale (by omega) upper)
  have scale : p ≤ t := (Nat.le_self_pow (by omega) p).trans lower
  have length : m * p ^ (d * d + 3 + (d + 2) * d) ≤ m * t := Nat.mul_le_mul_left m (he ▸ lower)
  exact ⟨𝒦', said.mono le_rfl scale length t_pos (by positivity),
    fun i => (isSplit i).mono le_rfl scale length le_rfl t_pos⟩

/-- Proposition 9.7, by induction on the number of layers. -/
theorem listsSplit : ∀ j, ListsSplit j
  | 0 => listsSplit_zero
  | j + 1 => (listsSplit j).bits.lists

end SumsOfProducts.Splitting
