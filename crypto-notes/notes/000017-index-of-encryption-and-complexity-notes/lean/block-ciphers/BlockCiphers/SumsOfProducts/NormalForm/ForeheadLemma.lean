import BlockCiphers.SumsOfProducts.NormalForm.ComputableQuestionsAndSplittings
import BlockCiphers.SumsOfProducts.NormalForm.TreeOfRefereeGames

/-! For large `t`, take `t^A` tuples of `lam` functions shared among at least `t` players. Functions of each tuple
split between one common tuple and tuples seen by single players, all of length `lam*t` and bounded degree
(`exists_forehead`). These tuples and the tables of the splitting are computable in polynomial time. -/

open scoped Classical

noncomputable section

namespace Pke.UNormalForm

open Pke.Unif Pke.NormalForm

universe u

/-- Computed teams and computed separating coefficients. -/
private theorem exists_teams_coeff {α : Type u} {e : α → Unif.Tree} {Ω K : α → Type} [∀ a, Coded (Ω a)]
    [∀ a, Coded (K a)] [∀ a, Fintype (K a)] {U : ∀ a, K a → Submodule F2 (Ω a → F2)} {V : ∀ a, Submodule F2 (Ω a → F2)}
    {n : α → ℕ} (N : ℕ) (tests : ∀ d, Tests e fun a => NormalForm.Poly d (V a)) (hK : Listed e K)
    (hU : USpan (ext e K) fun p => U p.1 p.2) (hV : USpan e V) (hn : PTime e n) (le : ∀ a v, U a v ≤ V a)
    (card : ∀ a, n a * n a ≤ Fintype.card (K a)) :
    ∃ (team : ∀ a, Fin (n a) → Set (K a)) (c : ∀ a, Fin (n a) → (Fin N → Fin (Nat.log 2 (n a) + 1 + 1)) → F2),
      Teams e U V team c N ∧ ∀ a j, n a ≤ (team a j).ncard := by
  obtain ⟨team, mem, hteam⟩ := PDec.exists_disjoint_subsets (B := fun _ => Set.univ) hK hn hn (.const True)
    fun a => by simpa using card a
  obtain ⟨code, hcode, inj⟩ := (Listed.fin hn).exists_code (k := fun a => Nat.log 2 (n a) + 1) (by ptime)
    fun a => by simpa using (Nat.lt_pow_succ_log_self one_lt_two _).le
  have hX : Listed e fun a => Fin N → Fin (Nat.log 2 (n a) + 1 + 1) := .piConst _ (by ptime)
  refine ⟨team, fun a => literals N (code a), ⟨tests, hK, .fin hn, hX, hU, hV, le, mem, fun a => (hteam a).1, ?_,
    fun a => separating_literals N (inj a)⟩, fun a => (hteam a).2.2⟩
  unfold literals
  ptime

/-- The forehead lemma at scale `t`, where both the words and the tables of the splitting are computed. -/
theorem exists_forehead (A Δ D₀ : ℕ) : ∃ Δ' t₀ : ℕ, ∀ ⦃α : Type u⦄ (e : α → Unif.Tree) (At K W ι : α → Type)
    [∀ a, Coded (At a)] [∀ a, Fintype (At a)] [∀ a, Coded (K a)] [∀ a, Fintype (K a)] [∀ a, Coded (W a)]
    [∀ a, Fintype (W a)] [∀ a, Coded (ι a)] [∀ a, Fintype (ι a)] (t lam : α → ℕ)
    (U : ∀ a, K a → Submodule F2 ((At a → F2) → F2)) (V : ∀ a, Submodule F2 ((At a → F2) → F2))
    (Γ : ∀ a, W a → ι a → (At a → F2) → F2),
    Listed e At → Listed e K → Listed e W → Listed e ι → PTime e t → PTime e lam →
    (PBound e fun a => (Fintype.card (At a) + 2) ^ (lam a * t a)) → (USpan (ext e K) fun p => U p.1 p.2) → USpan e V →
    (PEval (ext e fun a => W a × ι a) fun p => Γ p.1 p.2.1 p.2.2) →
    (∀ a, t₀ ≤ t a ∧ t a ≤ Fintype.card (K a) ∧ 1 ≤ lam a ∧ lam a ≤ t a ^ A ∧ Fintype.card (W a) ≤ t a ^ A ∧
      Fintype.card (ι a) ≤ lam a ∧ (∀ v, U a v ≤ V a) ∧ V a ≤ degLE _ F2 D₀ ∧ ∀ ω i, Γ a ω i ∈ Shared Δ (U a)) →
    ∃ (Ψ : ∀ a, Fin (lam a * t a) → (At a → F2) → F2) (Y : ∀ a, W a → K a → Fin (lam a * t a) → (At a → F2) → F2),
      (PEval (ext e fun a => Fin (lam a * t a)) fun p => Ψ p.1 p.2) ∧
      (PEval (ext e fun a => W a × K a × Fin (lam a * t a)) fun p => Y p.1 p.2.1 p.2.2.1 p.2.2.2) ∧
      (∀ a, (∀ i, Ψ a i ∈ NormalForm.Poly Δ' (V a)) ∧ ∀ ω v i, Y a ω v i ∈ NormalForm.Poly Δ' (U a v)) ∧
      USplits (ext e W) (fun p => Ψ p.1) (fun p => Γ p.1 p.2) fun p => Y p.1 p.2 := by
  classical
  obtain ⟨d', q, hd, hlev⟩ := exists_levels.{u} Δ (4 * A) 1
  obtain ⟨h, γ₀, hh, scale⟩ := exists_foreheadScale A (d' * Δ) q
  obtain ⟨γ₁, referees⟩ := exists_hasReferees.{u} (4 * h * (A + 1))
  obtain ⟨t₀, hroot⟩ := PTime.exists_root.{u} (k := 14 * h) (by omega) (γ₀ + γ₁)
  refine ⟨d', t₀ + Δ + 1, fun α e At K W ι _ _ _ _ _ _ _ _ t lam U V Γ hAt hK hW hι ht hlam bd hU hV hΓ H => ?_⟩
  choose t_large card_K lam_pos lam_le card_W card_ι le deg shared using H
  obtain ⟨γ, hγ, root⟩ := hroot ht fun a => by have := t_large a; omega
  replace scale (a) := scale _ (Nat.le_of_add_right_le (root a).1) _ (root a).2.1 (root a).2.2
  obtain ⟨k, τ, hk, hτ, scale, referees⟩ : ∃ k τ : α → ℕ, PTime e k ∧ PTime e τ ∧
      (∀ a, ForeheadScale A (d' * Δ) q h (t a) (k a) (τ a)) ∧
      HasReferees (ext e fun a => {l : ℕ // 1 ≤ l ∧ l ≤ lam a * t a}) (fun p => k p.1) (fun p => τ p.1) fun p => p.2 :=
    ⟨_, _, hγ.powConst 4, hγ.powConst 7, scale, referees hγ.weaken (by ptime) (by ptime) fun p =>
      ⟨Nat.le_of_add_left_le (root p.1).1, le_rfl, (Nat.le_self_pow two_ne_zero _).trans_eq (pow_mul' ..).symm,
        p.2.2.1, p.2.2.2.trans ((scale p.1).lengths _ (lam_le p.1))⟩⟩
  have degV (d a) : NormalForm.Poly d (V a) ≤ degLE _ F2 (D₀ * d) := Poly.le_degLE (deg a) d
  obtain ⟨team, c, teams, hcard⟩ := exists_teams_coeff (d' * Δ) (fun d => (Tests.deg_const hAt _).mono (degV d))
    hK hU hV (hτ.powConst h) le fun a => (scale a).teams.trans (card_K a)
  have hJ : Listed e fun a => Fin (4 * A) → Fin (τ a ^ h) := .piConst _ (by ptime)
  obtain ⟨φ, hφ⟩ := hW.exists_embedding hJ fun a => by simpa using (card_W a).trans (scale a).words
  have hΔ (a) : Δ < Nat.card (K a) := by
    have := t_large a
    have := card_K a
    rw [Nat.card_eq_fintype_card]
    omega
  have hlen (a) : lam a * (2 * k a * (4 * k a * τ a * τ a)) ^ q ≤ lam a * t a :=
    Nat.mul_le_mul_left _ (scale a).growth
  -- tuples of team numbers index the words
  have word : UWord (ext e fun a => Fin (4 * A) → Fin (τ a ^ h)) (fun p => lam p.1)
      fun p => ⋃ w : {w // φ p.1 w = p.2}, Set.range (Γ p.1 w) := by
    have table := hφ.unlam
    simp only [PEval] at hΓ
    refine (UWord.iUnion (S := fun (p : Σ a, Fin (4 * A) → Fin (τ a ^ h)) (w : {w // φ p.1 w = p.2}) =>
      Set.range (Γ p.1 w)) (n := fun p => lam p.1) (by ptime)
      (UWord.range (by ptime) (by simp only [PEval]; ptime) fun p => card_ι _)).mono fun p => ?_
    refine (Nat.mul_le_mul_right _ (Fintype.card_le_one_iff.2 fun w w' => ?_)).trans_eq (one_mul _)
    exact Subtype.ext ((φ p.1).injective (w.2.trans w'.2.symm))
  obtain ⟨Ψ, Y, hΨ, hY, good⟩ := hlev e (Γ := fun a ω => ⋃ w : {w // φ a w = ω}, Set.range (Γ a w)) teams
    (⟨hk, hτ, by ptime, referees, fun a => ⟨(scale a).one_le_k, (scale a).one_le_τ, Fintype.card_pos⟩,
      fun a => Nat.mul_le_mul_left _ (by simpa using (scale a).log)⟩ :
      Referees e _ k τ (fun a => lam a * t a) fun a => 4 * k a * τ a * τ a) hlam word
    fun a => ⟨lam_pos a, hlen a, fun j => (scale a).players.trans (hcard a j), fun ω => Set.iUnion_subset fun w =>
      Set.range_subset_iff.2 fun i => Shared.le_missed (le a) (hΔ a) (shared a w i)⟩
  -- pad to length `lam * t`
  obtain ⟨ψ, hψ, ψ_spec⟩ := (hΨ.mono hlen).exists_enum (hlam.mulNat ht)
  obtain ⟨y, hy, y_spec⟩ := ((hY.pull (e' := ext (ext e W) fun p => K p.1) (fun p => ⟨⟨p.1.1, φ p.1.1 p.1.2⟩, p.2⟩)
    (((ptree_ext.node hφ.unlam).pull Sigma.fst ptree_ext).node PTime.var)).mono
    fun p => hlen p.1.1).exists_enum (by ptime)
  have ψ_mem (a i) : ψ a i ∈ NormalForm.Poly d' (V a) :=
    ((ψ_spec a).1 i).elim (fun h => Missed.le_poly ((good a).1 h)) fun h => h ▸ Submodule.zero_mem _
  have y_mem (a w v i) : y ⟨⟨a, w⟩, v⟩ i ∈ NormalForm.Poly d' (U a v) :=
    ((y_spec _).1 i).elim (fun h => (good a).2.1 _ v h) fun h => h ▸ Submodule.zero_mem _
  refine ⟨ψ, fun a w v => y ⟨⟨a, w⟩, v⟩, hψ, ?_, fun a => ⟨ψ_mem a, y_mem a⟩, ?_⟩
  · simp only [PEval] at hy ⊢
    ptime
  refine USplits.of_splits (d := D₀ * d') (by ptime) (by ptime) (by ptime) (by ptime) (by ptime) ?_ ?_ ?_
    (fun ⟨a, w⟩ => ⟨fun i => degV _ a (ψ_mem a i), fun i => ?_,
      fun v i => degV _ a (Poly.mono le_rfl (le a v) (y_mem a w v i))⟩) ?_ fun ⟨a, w⟩ => ?_
  · simp only [PEval] at hψ ⊢
    ptime
  · simp only [PEval] at hΓ ⊢
    ptime
  · simp only [PEval] at hy ⊢
    ptime
  · exact degV _ a (Poly.mono hd le_rfl (Missed.le_poly (Shared.le_missed (le a) (hΔ a) (shared a w i))))
  · refine ((bd.pull _ ptree_ext).pow (3 * (D₀ * d' + 1))).of_le fun p => ?_
    rw [← pow_mul, ← mul_assoc, mul_comm (D₀ * d' + 1)]
    refine Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.mul_le_mul_right _ ?_)
    have := card_ι p.1
    have : lam p.1 ≤ lam p.1 * t p.1 := Nat.le_mul_of_pos_right _ (by have := t_large p.1; omega)
    simp only [Fintype.card_fin]
    omega
  · have : Nonempty (K a) := (Nat.card_pos_iff.1 (Nat.zero_lt_of_lt (hΔ a))).1
    exact (((good a).2.2 (φ a w)).mono (ψ_spec a).2
      (Set.subset_iUnion (fun w' : {w' // φ a w' = φ a w} => Set.range (Γ a w')) ⟨w, rfl⟩)
      fun v => (y_spec ⟨⟨a, w⟩, v⟩).2).splits (Set.finite_range _)

end Pke.UNormalForm
