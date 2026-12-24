import SumsOfProducts.Digest.Round

/-!
# The digest of one batch (Lemma 8.3)

The referee is used again and again, on teams within teams, until what is left is missed by no member.
-/

noncomputable section

namespace SumsOfProducts.PlayerSystem

variable {Ω P I J : Type} {Δ : ℕ} (S : PlayerSystem Ω P Δ)

/-- Equation (2.1). Every function of `Γ` is a function of the digest `Ψ` plus a share for each player, which is a
function of `m` polynomials of degree `d` that the player sees. -/
def Serves (m d : ℕ) (Ψ Γ : Set (Ω → 𝔽₂)) : Prop :=
  ∃ Υ : P → Set (Ω → 𝔽₂), (∀ v, IsList m (polys d (S.vars ∩ S.sees v)) (Υ v)) ∧ 𝒟 Γ ≤ 𝒟 Ψ ⊔ ⨆ v, 𝒟 (Υ v)

/-- One digest of `m` polynomials of degree `d` serves all the lists `Γ i`. -/
def HasDigest (m d : ℕ) (Γ : I → Set (Ω → 𝔽₂)) : Prop :=
  ∃ Ψ, IsList m (polys d S.vars) Ψ ∧ ∀ i, S.Serves m d Ψ (Γ i)

variable {S} {m m' d d' b k u : ℕ}

theorem Serves.mono {Ψ Γ : Set (Ω → 𝔽₂)} (h : S.Serves m d Ψ Γ) (hm : m ≤ m') (hd : d ≤ d') : S.Serves m' d' Ψ Γ :=
  h.imp fun _ ⟨lists, splits⟩ => ⟨fun v => (lists v).mono hm (polys_mono hd le_rfl), splits⟩

theorem HasDigest.mono {Γ : I → Set (Ω → 𝔽₂)} (h : S.HasDigest m d Γ) (hm : m ≤ m') (hd : d ≤ d') :
    S.HasDigest m' d' Γ :=
  h.imp fun _ ⟨list, serves⟩ => ⟨list.mono hm (polys_mono hd le_rfl), fun i => (serves i).mono hm hd⟩

/-- A digest of a digest serves the original list, so the first digest never has to be announced. -/
theorem Serves.trans {Φ Ψ Γ : Set (Ω → 𝔽₂)} (upper : S.Serves m d Φ Ψ) (lower : S.Serves m' d Ψ Γ) :
    S.Serves (m + m') d Φ Γ := by
  obtain ⟨Υ, lists, splits⟩ := upper
  obtain ⟨Υ', lists', splits'⟩ := lower
  refine ⟨fun v => Υ v ∪ Υ' v, fun v => (lists v).union (lists' v), splits'.trans (sup_le (splits.trans ?_) ?_)⟩
  · exact sup_le_sup_left (iSup_mono fun v => determined_mono Set.subset_union_left) _
  · exact le_sup_of_le_right (iSup_mono fun v => determined_mono Set.subset_union_right)

/-- After a round, join its digest to the digests of the subteams. -/
theorem HasDigest.of_round {Ψ : Set (Ω → 𝔽₂)} {Γ : I → Set (Ω → 𝔽₂)} {Γ' : Fin k → I → Set (Ω → 𝔽₂)}
    (list : IsList m (polys d S.vars) Ψ) (splits : ∀ a, 𝒟 (Γ a) ≤ 𝒟 Ψ ⊔ ⨆ i, 𝒟 (Γ' i a))
    (rest : ∀ i, S.HasDigest m' d (Γ' i)) : S.HasDigest (m + k * m') d Γ := by
  choose Ψ' list' Υ lists splits' using rest
  refine ⟨Ψ ∪ ⋃ i, Ψ' i, by simpa using list.union (.iUnion list'), fun a => ⟨fun v => ⋃ i, Υ i a v,
    fun v => (IsList.iUnion fun i => lists i a v).mono (by simp) le_rfl, (splits a).trans (sup_le ?_ ?_)⟩⟩
  · exact le_sup_of_le_left (determined_mono Set.subset_union_left)
  · exact iSup_le fun i => (splits' i a).trans <|
      sup_le_sup (determined_mono ((Set.subset_iUnion Ψ' i).trans Set.subset_union_right))
        (iSup_mono fun v => determined_mono (Set.subset_iUnion (fun i => Υ i a v) i))

/-- **Lemma 8.3.** Lists that are `(team a, r)`-seen by disjoint teams of `k ^ r` members have one digest. -/
theorem hasDigest_of_teams [Finite Ω] [Finite P] [Fintype I] {N : ℕ} (hu : 3 ≤ u) (hk : k ≤ u)
    (referee : ∀ n, 0 < n → n ≤ N → HasReferee k n u) (bits : Fintype.card I ≤ 2 ^ b) (r : ℕ) {team : I → Set P}
    {Γ : I → Set (Ω → 𝔽₂)} (disjoint : DisjointTeams team) (large : ∀ a, k ^ r ≤ (team a).ncard) (m_pos : 0 < m)
    (length : m * u ^ (5 * r) ≤ N) (short : (b + 1) ^ (3 ^ r * d * Δ) ≤ u)
    (lists : ∀ a, IsList m (S.seen (team a) r d) (Γ a)) : S.HasDigest (m * u ^ (5 * r)) (3 ^ r * d) Γ := by
  classical
  have u_pos : 0 < u := by omega
  induction r generalizing team Γ m d with
  | zero =>
    -- Any one member evaluates the gate alone.
    refine ⟨∅, .empty, fun a => ?_⟩
    obtain ⟨v, member⟩ := Set.nonempty_of_ncard_ne_zero (Nat.pos_iff_ne_zero.1 (large a))
    refine ⟨fun v' => if v' = v then Γ a else ∅, fun v' => ?_, le_sup_of_le_right (le_iSup_of_le v (by simp))⟩
    dsimp only
    split_ifs with same
    · simpa [same] using (lists a).mono le_rfl (seen_zero_le member)
    · exact .empty
  | succ r ih =>
    have degree : 3 ^ (r + 1) * d = 3 ^ r * (3 * d) := by ring
    have lower : 3 * d ≤ 3 ^ r * (3 * d) := Nat.le_mul_of_pos_left _ (by positivity)
    have grow {i j : ℕ} (h : i ≤ j) : m * u ^ i ≤ m * u ^ j := Nat.mul_le_mul_left m (Nat.pow_le_pow_right u_pos h)
    rw [degree] at short ⊢
    choose sub subteams subset large' using fun a =>
      exists_disjointTeams (Fin k) (n := k ^ r) (by simpa [pow_succ'] using large a)
    obtain ⟨Ψ, Γ', list, lists', splits⟩ := round disjoint subteams subset bits
      (short.trans' (Nat.pow_le_pow_right b.succ_pos (Nat.mul_le_mul_right Δ lower))) hu hk
      (referee m m_pos (length.trans' (Nat.le_mul_of_pos_right m (by positivity)))) lists
    have rest (i : Fin k) : S.HasDigest (m * u ^ 3 * u ^ (5 * r)) (3 ^ r * (3 * d)) (Γ' i) :=
      ih (fun a a' ne => (disjoint ne).mono (subset a i) (subset a' i)) (large' · i) (by positivity)
        (by rw [mul_assoc, ← pow_add]; exact (grow (by omega)).trans length) short (lists' i)
    refine (HasDigest.of_round (list.mono le_rfl (polys_mono lower le_rfl)) splits rest).mono ?_ le_rfl
    calc m * u ^ 4 + k * (m * u ^ 3 * u ^ (5 * r))
        ≤ m * u ^ (5 * r + 4) + u * (m * u ^ 3 * u ^ (5 * r)) := Nat.add_le_add (grow (by omega)) (by gcongr)
      _ = 2 * (m * u ^ (5 * r + 4)) := by ring
      _ ≤ u * (m * u ^ (5 * r + 4)) := Nat.mul_le_mul_right _ (by omega)
      _ = m * u ^ (5 * (r + 1)) := by ring

end SumsOfProducts.PlayerSystem
