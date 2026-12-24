import TweakableRounds.Extraction.Trail

/-!
# Where to stop following a trail (Proposition 9.1, Steps 2 and 3)

We follow the trail backward, and each query that it meets from the round of the meeting on, until one of them falls into a left
entry or the trail ends. That is round `c`.
-/

noncomputable section
namespace TweakableRounds.Trail
open Finset Function Equiv Setting History

variable {τ : Setting} {o : Outcome τ} {h : History o} {t : Trail h} {ℓ : τ.ι} {g κ : ℕ}

/-- The round `c`, and a partner for each round above it. -/
structure Cut (t : Trail h) where
  c : ℕ
  partner : ℕ → τ.ι
  b_le : t.b ≤ c
  le_r : c ≤ τ.r
  /-- Equation (9.1). -/
  avoids_left : ∀ ℓ g i, t.Meets ℓ g → c < i → i ≤ g → ¬Hits (h.left i) (h.state ℓ i)
  isPartner : ∀ i, c < i → i ≤ τ.r → t.IsPartner (partner i) i
  partner_eq : ∀ i, i ∉ Ioc c τ.r → partner i = t.j
  /-- The trail ends in round `c`, or a query ℓ* that it meets has a left entry there. That query is one of the partners, unless
  they meet for the first time in round `c`. -/
  reason : c = t.b ∨ t.b < c ∧ ∃ ℓ g, t.Meets ℓ g ∧ Hits (h.left c) (h.state ℓ c) ∧
    (c < g ∧ partner g = ℓ ∨ g = c ∧ ∀ g', t.Meets ℓ g' → g' ≤ c)

/-- Step 3: the partners can be chosen so that `ℓ` is used wherever it meets the trail. -/
theorem exists_partners {c : ℕ} (b_le : t.b ≤ c) (ℓ : τ.ι) : ∃ partner : ℕ → τ.ι,
    (∀ i, c < i → i ≤ τ.r → t.IsPartner (partner i) i) ∧ (∀ i, i ∉ Ioc c τ.r → partner i = t.j) ∧
      ∀ i, c < i → t.Meets ℓ i → partner i = ℓ := by
  have (i : ℕ) : ∃ p, (c < i → i ≤ τ.r → t.IsPartner p i) ∧ (i ∉ Ioc c τ.r → p = t.j) ∧ (c < i → t.Meets ℓ i → p = ℓ) := by
    rw [mem_Ioc]
    by_cases hi : c < i ∧ i ≤ τ.r
    · by_cases meets : t.Meets ℓ i
      · exact ⟨ℓ, fun _ _ => .inl meets, absurd hi, fun _ _ => rfl⟩
      · obtain ⟨p, hp⟩ := exists_partner (b_le.trans_lt hi.1) hi.2
        exact ⟨p, fun _ _ => hp, absurd hi, fun _ h => absurd h meets⟩
    · exact ⟨t.j, fun lt le => absurd ⟨lt, le⟩ hi, fun _ => rfl, fun lt meets => absurd ⟨lt, meets.le_r⟩ hi⟩
  choose partner isPartner partner_eq prefers using this
  exact ⟨partner, isPartner, partner_eq, prefers⟩

/-- Step 2. -/
theorem nonempty_cut (t : Trail h) : Nonempty t.Cut := by
  obtain ⟨c, b_le, le_r, hc, above⟩ := exists_largest_round
    (fun i => i = t.b ∨ ∃ ℓ g, t.Meets ℓ g ∧ i ≤ g ∧ Hits (h.left i) (h.state ℓ i)) (.inl rfl) t.b_le_r
  have avoids_left (ℓ g i) (meets : t.Meets ℓ g) (lt : c < i) (le : i ≤ g) : ¬Hits (h.left i) (h.state ℓ i) :=
    fun hits => above i lt (le.trans meets.le_r) (.inr ⟨ℓ, g, meets, le, hits⟩)
  by_cases ends : c = t.b
  · obtain ⟨partner, isPartner, partner_eq, -⟩ := exists_partners b_le t.j
    exact ⟨{ c, partner, b_le, le_r, avoids_left, isPartner, partner_eq, reason := .inl ends }⟩
  obtain ⟨ℓ, g, meets, le, hits⟩ := hc.resolve_left ends
  obtain ⟨partner, isPartner, partner_eq, prefers⟩ := exists_partners b_le ℓ
  refine ⟨{ c, partner, b_le, le_r, avoids_left, isPartner, partner_eq, reason := .inr ⟨by omega, ℓ, ?_⟩ }⟩
  by_cases earlier : ∃ g', t.Meets ℓ g' ∧ c < g'
  · obtain ⟨g', meets', lt⟩ := earlier
    exact ⟨g', meets', hits, .inl ⟨lt, prefers g' lt meets'⟩⟩
  · have first (g') (meets' : t.Meets ℓ g') : g' ≤ c := not_lt.1 fun lt => earlier ⟨g', meets', lt⟩
    exact ⟨g, meets, hits, .inr ⟨le_antisymm (first g meets) le, first⟩⟩

namespace Cut

variable (cut : t.Cut)

/-- A query that meets the trail can be followed backward as far as round `c`. -/
theorem m_le (meets : t.Meets ℓ g) : o.m ℓ ≤ cut.c :=
  not_lt.1 fun lt => cut.avoids_left ℓ g _ meets lt meets.m_lt.le (t.valid.hits_left meets.done)

/-- Equation (9.3): running backward, `ℓ` has a round without a collision before it meets the trail or comes to round `c`. -/
def Isolated (ℓ : τ.ι) : Prop := ∃ i, cut.c < i ∧ i ≤ τ.r ∧ h.NonColliding ℓ i ∧ ∀ g, t.Meets ℓ g → g < i

/-- A query that falls into a left entry had a round without a collision before, because it is not bad. -/
theorem isolated_of_hits (done : ℓ ∈ h.done) (hits : Hits (h.left κ) (h.state ℓ κ)) (m_lt : o.m ℓ < κ) (b_lt : t.b < κ)
    (c_le : cut.c ≤ κ) (le_r : κ ≤ τ.r) (later : ∀ g, t.Meets ℓ g → g ≤ κ) : cut.Isolated ℓ := by
  by_contra none
  exact t.not_bad ℓ κ b_lt ⟨done, m_lt, le_r, hits, fun i lt le free =>
    none ⟨i, c_le.trans_lt lt, le, free, fun g meets => (later g meets).trans_lt lt⟩⟩

end Cut
end TweakableRounds.Trail
