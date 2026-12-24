import PolyMultipliers.ShortMultipliers
/-! The lemma on relations: `relations'` and `relations`. -/
open Polynomial Finset Module Submodule
open scoped Classical
namespace PolyMultLevels
variable {B E : Type} [Field B] [Field E] [Algebra B E] {Dom : Finset B} {M W : Type} [Fintype W]
  [Fintype M] {S : Finset Dom} {V : W → M → Dom → E} {κ t ν : ℕ}

lemma det_deg {Γ : Matrix W W E[X]} {d : W → ℕ} (h : ∀ l i, (Γ l i).natDegree ≤ d l) :
    Γ.det.natDegree ≤ ∑ l, d l := by
  rw [Matrix.det_apply]
  exact natDegree_sum_le_of_forall_le _ _ fun σ _ => (natDegree_smul_le _ _).trans
    ((natDegree_prod_le _ _).trans ((sum_le_sum fun i _ => h _ _).trans_eq (Equiv.sum_comp σ d)))

/-- a basis that contains a basis of each member of a flag -/
lemma flag {F : ℕ → Submodule E (W → E)} (hF : Monotone F) (ht : F t = ⊤) :
    ∃ v : W → W → E, LinearIndependent E v ∧ ∀ j ≤ t, finrank E (F j) ≤ #{l | v l ∈ F j} := by
  have : ∀ d, ∃ s : Finset (W → E), LinearIndepOn E id (s : Set (W → E)) ∧ (s : Set (W → E)) ⊆ F d ∧
      ∀ j < d, finrank E (F j) ≤ #{v ∈ s | v ∈ F j} := fun d => by
    induction d with
    | zero => exact ⟨∅, by simp, by simp, by simp⟩
    | succ d ih =>
      obtain ⟨s, h1, h2, h3⟩ := ih
      obtain ⟨b, b1, b2, b3, b4⟩ := exists_linearIndepOn_id_extension h1 h2
      lift b to Finset (W → E) using LinearIndependent.setFinite b4
      refine ⟨b, b4, b1.trans (hF d.le_succ), fun j hj => ?_⟩
      rcases (Nat.lt_succ_iff.1 hj).eq_or_lt with rfl | hj
      · rw [filter_true_of_mem (p := (· ∈ F j)) fun v hv => b1 hv]
        exact (finrank_mono b3).trans (finrank_span_finset_le_card b)
      · exact (h3 j hj).trans (card_le_card (filter_subset_filter _ b2))
  obtain ⟨s, h1, -, h3⟩ := this (t + 1)
  have ε : W ≃ s := Fintype.equivOfCardEq (le_antisymm (by have := h3 t t.lt_succ_self; rw [ht] at this; simpa using this)
    (by simpa using LinearIndependent.fintype_card_le_finrank h1))
  refine ⟨fun l => ε l, LinearIndependent.comp h1 ε ε.injective, fun j hj =>
    (h3 j (Nat.lt_succ_of_le hj)).trans (card_le_card_of_surjOn (fun l => ε l) fun v hv => ?_)⟩
  simp only [coe_filter, Set.mem_ofPred_eq] at hv
  exact ⟨ε.symm ⟨v, hv.1⟩, by simpa using hv.2, by simp⟩

theorem relations' [Infinite E] (hν : finrank E (Rel κ (t + 1) S V) + ν = Fintype.card W * (t + 1))
    (hS : κ + 1 + (t + 1) + ν ≤ #S) : ∃ ℓ : ℕ → ℕ, Antitone ℓ ∧
    (∀ d ≤ t, finrank E (Rel κ (d + 1) S V) + ∑ i ∈ range (d + 1), ℓ i = Fintype.card W * (d + 1)) ∧
    (∀ d < t, ℓ (d + 1) = ℓ d → ∀ ψ ∈ Rel κ (d + 2) S V,
      ∃ a ∈ Rel κ (d + 1) S V, ∃ b ∈ Rel κ (d + 1) S V, ψ = a + (X : E[X]) • b) ∧
    (ℓ t = 0 → ∃ Γ : Matrix W W E[X], (∀ l, Γ l ∈ Rel κ (t + 1) S V) ∧ Γ.det ≠ 0 ∧
      Γ.det.natDegree ≤ ν ∧ ∀ i, pm Γ.det (V i) ∈ RS (κ + 1 + ν) S) ∧
    ∀ j, Fintype.card W * (t + j + 1) ≤ finrank E (Rel κ (t + j + 1) S V) + ν + j * ℓ t := by
  have hP : ∀ n, finrank E (Pd n : Submodule E (W → E[X])) = Fintype.card W * n := fun n => by
    induction n with
    | zero => exact Submodule.finrank_eq_zero.2 (eq_bot_iff.2 fun ψ h => funext fun i => by
        simpa using mem_Pd.1 h i)
    | succ n ih => rw [fr_Pd, ih, mul_add_one]
  have h1 := Gn_link (κ := κ) (n := t + 1) (S := S) (V := V)
  rw [hP] at h1
  obtain ⟨α, hα⟩ := regular (ν := ν) (Gn (κ + (t + 1)) S (t + 1) V) le_sup_left (by omega) (by omega)
  have hdiv : ∀ n ≤ t, ∀ ψ ∈ Rel κ (n + 1) S V, evA α ψ = 0 →
      ∃ φ ∈ Rel κ n S V, (X - C α) • φ = ψ := fun n hn ψ hψ h0 => by
    obtain ⟨φ, hφ, rfl⟩ := div_Pd hψ.1 h0
    exact ⟨φ, ⟨hφ, hα _ (by omega) _ (Submodule.sum_mem _ fun i _ => mem_Gn i
      (deg_lt_mono (mem_Pd.1 hφ i) (by omega))) (by rw [← dot_smul]; exact hψ.2)⟩, rfl⟩
  have mono : ∀ {n m}, n ≤ m → Rel κ n S V ≤ Rel κ m S V := fun h ψ hψ => by
    simpa using Rel_smul hψ natDegree_one.le ((zero_add _).trans_le h)
  have hX : ∀ n, ∀ φ ∈ Rel κ n S V, (X - C α) • φ ∈ Rel κ (n + 1) S V := fun n φ hφ =>
    Rel_smul hφ (natDegree_X_sub_C _).le (by omega)
  obtain ⟨F, hF⟩ : ∃ F : ℕ → Submodule E (W → E), ∀ d, (Rel κ (d + 1) S V).map (evA α) = F d :=
    ⟨_, fun _ => rfl⟩
  have mF : Monotone F := fun a b h => by
    rw [← hF, ← hF]; exact Submodule.map_mono (mono (Nat.succ_le_succ h))
  have le : ∀ d, finrank E (F d) ≤ Fintype.card W := fun d => by simpa using (F d).finrank_le
  have h2 : ∀ d ≤ t + 1, finrank E (Rel κ d S V) + ∑ i ∈ range d, (Fintype.card W - finrank E (F i)) =
      Fintype.card W * d := fun d => by
    induction d with
    | zero =>
      have := finrank_mono (show Rel κ 0 S V ≤ Pd 0 from inf_le_left)
      rw [hP] at this
      simpa using this
    | succ d ih =>
      intro h
      have := le d
      rw [sum_range_succ, fr_step (hX d) (hdiv d (by omega)), hF, mul_add_one, ← ih (by omega)]
      omega
  refine ⟨fun d => Fintype.card W - finrank E (F d), fun a b h => Nat.sub_le_sub_left
    (finrank_mono (mF h)) _, fun d hd => h2 _ (by omega), fun d hd h ψ hψ => ?_, fun h => ?_, fun j => ?_⟩
  · have e : F d = F (d + 1) := eq_of_le_of_finrank_le (mF d.le_succ) (by
      have := le d; have := le (d + 1); simp only at h; omega)
    rw [← hF, ← hF] at e
    obtain ⟨a, ha, e₁⟩ := e.ge (mem_map_of_mem hψ)
    obtain ⟨φ, hφ, e₂⟩ := hdiv (d + 1) hd (ψ - a) (sub_mem hψ (mono (Nat.le_succ _) ha))
      (by rw [map_sub, e₁, sub_self])
    refine ⟨a - α • φ, sub_mem ha (smul_mem _ _ hφ), φ, hφ, ?_⟩
    rw [← sub_add_cancel ψ a, ← e₂]
    funext i
    simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul, smul_eq_C_mul]; ring
  · have ht : F t = ⊤ := eq_top_of_finrank_eq (by
      have := le t; simp only at h; rw [finrank_fintype_fun_eq_card]; omega)
    obtain ⟨v, hv, hc⟩ := flag mF ht
    have hex : ∀ l, ∃ j, v l ∈ F j := fun l => ⟨t, ht ▸ mem_top⟩
    have hd : ∀ l, Nat.find (hex l) ≤ t := fun l => Nat.find_min' _ (ht ▸ mem_top)
    choose Γ hΓ hev using fun l => (hF _).ge (Nat.find_spec (hex l))
    have hsum : ∑ l, Nat.find (hex l) ≤ ν := by
      have h3 : ∑ l, Nat.find (hex l) ≤ ∑ l, #{j ∈ range (t + 1) | v l ∉ F j} := sum_le_sum fun l _ =>
        (card_range _).ge.trans (card_le_card fun j hj => mem_filter.2 ⟨mem_range.2
          ((mem_range.1 hj).trans (Nat.lt_succ_of_le (hd l))), Nat.find_min _ (mem_range.1 hj)⟩)
      simp only [card_filter] at h3
      rw [sum_comm] at h3
      have h4 := h2 (t + 1) le_rfl
      refine h3.trans ((sum_le_sum fun j hj => ?_).trans (by omega :
        ∑ i ∈ range (t + 1), (Fintype.card W - finrank E (F i)) ≤ ν))
      have := hc j (Nat.lt_succ_iff.1 (mem_range.1 hj))
      have := card_filter_add_card_filter_not (s := univ) fun l => v l ∈ F j
      rw [card_univ] at this
      rw [← card_filter]
      omega
    have hdeg : ∀ l i, (Γ l i).natDegree ≤ Nat.find (hex l) := fun l i => by
      rcases (deg_lt_iff _ _).1 (mem_Pd.1 (hΓ l).1 i) with h | h
      · simp [h]
      · omega
    refine ⟨Matrix.of Γ, fun l => mono (Nat.succ_le_succ (hd l)) (hΓ l), fun e => ?_,
      (det_deg hdeg).trans hsum, fun i => ?_⟩
    · have := (evalRingHom α).map_det (Matrix.of Γ)
      rw [e, map_zero, show (evalRingHom α).mapMatrix (Matrix.of Γ) = Matrix.of v from
        Matrix.ext fun l i => congrFun (hev l) i] at this
      exact ((Matrix.isUnit_iff_isUnit_det _).1 (Matrix.linearIndependent_rows_iff_isUnit.1 hv)).ne_zero
        this.symm
    · rw [← dot_single, show Pi.single i (Matrix.of Γ).det = ∑ l, (Matrix.of Γ).adjugate i l • Γ l from
        funext fun j => by
          simpa [Matrix.mul_apply, Matrix.one_apply, Pi.single_apply, eq_comm] using
            congrFun₂ (Matrix.of Γ).adjugate_mul i j, map_sum]
      refine Submodule.sum_mem _ fun l _ => ?_
      have := det_deg (Γ := (Matrix.of Γ).updateRow l (Pi.single i 1))
        (d := Function.update (fun l => Nat.find (hex l)) l 0) fun l' j => by
          by_cases h : l' = l
          · by_cases h' : j = i <;> simp [h, h']
          · simpa [h] using hdeg l' j
      rw [sum_update_of_mem (mem_univ _), sdiff_singleton_eq_erase, ← Matrix.adjugate_apply] at this
      rw [← add_sum_erase _ _ (mem_univ l)] at hsum
      rw [dot_smul]
      exact pm_mem (hΓ l).2 this (by omega)
  · induction j with
    | zero => simpa using hν.ge
    | succ j ih =>
      have := (fr_le (hX (t + j + 1))).1
      rw [hF] at this
      have := finrank_mono (mF (show t ≤ t + j + 1 by omega))
      have := le t
      rw [show t + (j + 1) = t + j + 1 from rfl, add_one_mul, mul_add_one _ (t + j + 1)]
      simp only at ih ⊢
      omega

theorem relations [Infinite E] {k : ℕ} (hk : 1 ≤ k) {R : ℕ → Submodule E (W → E[X])}
    (hR : ∀ d ψ, ψ ∈ R d ↔ (∀ i, (ψ i).degree ≤ d) ∧
      Fits (k + d) S fun c x => ∑ i, ev (ψ i) x * V i c x)
    (hν : finrank E (R t) + ν = Fintype.card W * (t + 1)) (hS : k + (t + 1) + ν ≤ #S) :
    ∃ ℓ : ℕ → ℕ, Antitone ℓ ∧
    (∀ d ≤ t, finrank E (R d) + ∑ i ∈ range (d + 1), ℓ i = Fintype.card W * (d + 1)) ∧
    (∀ d < t, ℓ (d + 1) = ℓ d → ∀ ψ ∈ R (d + 1), ∃ a ∈ R d, ∃ b ∈ R d, ψ = a + (X : E[X]) • b) ∧
    (ℓ t = 0 → ∃ Γ : Matrix W W E[X], (∀ l, Γ l ∈ R t) ∧ Γ.det ≠ 0 ∧ Γ.det.natDegree ≤ ν ∧
      ∀ i, Fits (k + ν) S fun c x => ev Γ.det x * V i c x) ∧
    ∀ j, Fintype.card W * (t + j + 1) ≤ finrank E (R (t + j)) + ν + j * ℓ t := by
  obtain ⟨κ, rfl⟩ : ∃ κ, k = κ + 1 := ⟨k - 1, by omega⟩
  obtain rfl : R = fun d => Rel κ (d + 1) S V := funext fun d => Submodule.ext fun ψ => by
    rw [hR, show κ + 1 + d = κ + (d + 1) by omega, show (fun c x => ∑ i, ev (ψ i) x * V i c x) =
      dot V ψ by funext c x; simp [dot]]
    refine and_congr_left' (Iff.trans (forall_congr' fun i => ?_) mem_Pd.symm)
    rw [← mem_degreeLE, ← mem_degreeLT, degreeLT_succ_eq_degreeLE]
  exact relations' hν hS
end PolyMultLevels
