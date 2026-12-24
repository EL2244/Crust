import Vrf.Vole.Count.Proof.Writes
/-! # An opened leaf with a second seed -/
noncomputable section
namespace Vrf.Vole.Count
open Classical Common Qrom Function Gadget Shape
open scoped ENNReal
variable {Ω α : Type} {S : Shape} {R : Rel S.K S.Wit S.Pad} {X : Space (S := S)}

theorem law_leaf (σ : X.Salt) (i) (j : Idx (S.n i)) (s : S.Seed) : Pt.law (R := R) (.leaf σ i j s) = unif (S.Tape i) := rfl
theorem law_node (σ : X.Salt) (p : X.N) (s : S.Seed) : Pt.law (R := R) (.node σ p s) = unif X.NO := rfl
theorem tsum_ind_mem {β : Type} (s : Finset β) : ∑' x, ind (x ∈ s) = s.card := by
  rw [tsum_eq_sum (s := s) fun b hb => ind_neg hb, Finset.sum_congr rfl fun b hb => ind_pos hb]; simp
theorem first_share {A B : Type} [Fintype A] [Nonempty A] [Fintype B] [Nonempty B] (a : A) :
    ∑' t : A × B, unif (A × B) t * ind (t.1 = a) = (Fintype.card A : ℝ≥0∞)⁻¹ := by
  have := mean_unif_prod fun t : A × B => ind (t.1 = a)
  simp only [mean_const, mean_ind_eq] at this
  exact this.trans (PMF.uniformOfFintype_apply a)
/-- The point of a spot. -/
abbrev Spot.pt (x : Spot X) : Pt R X := .leaf x.1 x.2.1.1 x.2.1.2 x.2.2
theorem Spot.pt_inj : Injective (Spot.pt (R := R) (X := X)) := by
  rintro ⟨σ, ⟨i, j⟩, s⟩ ⟨σ', ⟨i', j'⟩, s'⟩ e
  cases e; rfl

theorem leaf_inner (x : Spot X) (P Q : Prop) (c : S.Com) :
    ∑' t : S.Tape x.2.1.1, 2⁻¹ * chance (Pt.law (R := R)) [⟨x.pt, t⟩] * ind ((P ∧ t.1 = c) ∧ Q) ≤
      2⁻¹ * (Fintype.card S.Com : ℝ≥0∞)⁻¹ * ind Q := by
  rw [← first_share (B := Bits S.Tail × (S.Mask → Idx (S.n x.2.1.1))) c, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_right]
  refine ENNReal.tsum_le_tsum fun t => ?_
  simp only [chance, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, law_leaf, mul_assoc, ← ind_and]
  gcongr
  exact ind_mono fun h => ⟨h.1.2, h.2⟩

theorem leaves5b : Leaves5b := by
  intro Ω α S R X τ tab put o opened n f lo hn ε
  have h0 : 0 ≤ ε := by positivity
  have hE : (Fintype.card S.Seed : ℝ≥0∞) * (2⁻¹ * (Fintype.card S.Com : ℝ≥0∞)⁻¹) = .ofReal ε := by
    rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_mul (by norm_num), div_eq_mul_inv,
      ENNReal.mul_inv (by simp) (by simp)]
    simp
  have c : ∀ i : Σ x : Spot X, S.Seed × S.Tape x.2.1.1, ∀ z ∈ keys (V := Pt.Ans (R := R)) [⟨i.1.pt, i.2.2⟩], o z :=
    fun i z hz => by obtain rfl : z = i.1.pt := by simpa using hz
                     exact lo _ rfl
  have s : Serves (leafPlanting tab put opened) τ tab (fun w y => Shared (tab w) (opened y)) isLeaf ε (2 * n * ε) := by
    refine ⟨writes_covers f c ?_, fun w z hz => writes_off f c w fun i h => hz ?_, fun w z => (writes_load f c w z).trans ?_,
      fun w y => (writes_heap w y).le.trans ?_⟩
    · rintro u y ⟨⟨σ, p, k⟩, hx, k', ne, e⟩
      refine ⟨{⟨(σ, p, k), k', tab u (.leaf σ _ p.2 k)⟩, ⟨(σ, p, k'), k, tab u (.leaf σ _ p.2 k')⟩}, ?_, fun i hi => ?_⟩
      · rw [Finset.card_pair fun h => ne (congrArg (·.1.2.2) h).symm]
        simp [ENNReal.mul_inv_cancel]
      · have key : ∀ a b : S.Seed, a ≠ b → ∀ g : Tab R X, (∀ z, z ∉ [Pt.leaf σ _ p.2 b] → g z = tab u z) →
            leafCom g σ _ p.2 a = leafCom (tab u) σ _ p.2 a := fun a b ab g h => by
          unfold leafCom; rw [h _ (by simpa using ab)]
        rcases Finset.mem_insert.1 hi with rfl | hi
        · exact ⟨by simp, by simp, fun g h => ⟨⟨ne, (e.symm.trans (key _ _ ne g h).symm :)⟩, .inl hx⟩⟩
        · obtain rfl := Finset.mem_singleton.1 hi
          exact ⟨by simp, by simp, fun g h => ⟨⟨ne.symm, (e.trans (key _ _ ne.symm g h).symm :)⟩, .inr hx⟩⟩
    · obtain rfl : z = i.1.pt := by simpa using h
      rfl
    · rw [ENNReal.tsum_sigma']
      have one : ∀ x : Spot X, ∑' b : S.Seed × S.Tape x.2.1.1, 2⁻¹ * chance (Pt.law (R := R)) [⟨x.pt, b.2⟩] *
          ind ((b.1 ≠ x.2.2 ∧ b.2.1 = leafCom (tab w) x.1 _ x.2.1.2 b.1) ∧ z ∈ [x.pt]) ≤ .ofReal ε * ind (z = x.pt) := fun x => by
        rw [ENNReal.tsum_prod']
        refine (ENNReal.tsum_le_tsum fun k => leaf_inner x (k ≠ x.2.2) (z ∈ [x.pt]) (leafCom (tab w) x.1 _ x.2.1.2 k)).trans ?_
        simp [tsum_fintype, ← hE, mul_assoc]
      refine (ENNReal.tsum_le_tsum one).trans ?_
      by_cases h : ∃ x : Spot X, z = x.pt
      · obtain ⟨x, rfl⟩ := h
        rw [tsum_eq_single x fun x' n => by rw [ind_neg fun e => n (Spot.pt_inj e).symm, mul_zero]]
        simp [ind_pos]
      · simp [ind_neg, not_exists.1 h]
    · rw [ENNReal.tsum_sigma']
      let sw : Spot X × S.Seed → Spot X × S.Seed := fun b => ((b.1.1, b.1.2.1, b.2), b.1.2.2)
      have cnt : ∑' b : Spot X × S.Seed, ind (b.1 ∈ opened y) ≤ n * Fintype.card S.Seed := by
        rw [ENNReal.tsum_prod', ENNReal.tsum_comm]
        simp only [tsum_ind_mem]
        rw [tsum_fintype, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, mul_comm]
        gcongr; exact_mod_cast hn y
      have cnt' : ∑' b : Spot X × S.Seed, ind ((sw b).1 ∈ opened y) ≤ n * Fintype.card S.Seed :=
        ((Involutive.toPerm sw fun _ => rfl).tsum_eq fun b => ind (b.1 ∈ opened y)).le.trans cnt
      calc _ ≤ ∑' x : Spot X, ∑' k : S.Seed, 2⁻¹ * (Fintype.card S.Com : ℝ≥0∞)⁻¹ *
              (ind (x ∈ opened y) + ind ((x.1, x.2.1, k) ∈ opened y)) := ENNReal.tsum_le_tsum fun x => by
            rw [ENNReal.tsum_prod']
            exact ENNReal.tsum_le_tsum fun k => (leaf_inner x (k ≠ x.2.2) (x ∈ opened y ∨ (x.1, x.2.1, k) ∈ opened y)
              (leafCom (tab w) x.1 _ x.2.1.2 k)).trans (mul_le_mul_right (ind_or_le _ _) _)
        _ = 2⁻¹ * (Fintype.card S.Com : ℝ≥0∞)⁻¹ * (∑' b : Spot X × S.Seed, ind (b.1 ∈ opened y) +
              ∑' b : Spot X × S.Seed, ind ((sw b).1 ∈ opened y)) := by
            rw [← ENNReal.tsum_add, ← ENNReal.tsum_mul_left]
            exact (ENNReal.tsum_prod' (f := fun b : Spot X × S.Seed => 2⁻¹ * (Fintype.card S.Com : ℝ≥0∞)⁻¹ *
              (ind (b.1 ∈ opened y) + ind ((sw b).1 ∈ opened y)))).symm
        _ ≤ 2⁻¹ * (Fintype.card S.Com : ℝ≥0∞)⁻¹ * (n * Fintype.card S.Seed + n * Fintype.card S.Seed) := by gcongr
        _ = _ := by
            rw [ENNReal.ofReal_mul (by positivity), ← hE, ENNReal.ofReal_mul (by norm_num)]
            simp; ring
  refine ⟨s, fun p j q d h k => s.wins h0 (by positivity) lo (by push_cast; rfl) k, fun a b => ?_⟩
  simp only [ε, a, b]; norm_num
end Vrf.Vole.Count
