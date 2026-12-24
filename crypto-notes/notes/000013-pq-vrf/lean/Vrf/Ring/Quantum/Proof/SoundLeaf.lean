import Vrf.Vole.Count.Proof.Leaf
/-! # An opened leaf with a second seed, for commitments that are read from any points

The proof of Vrf.Vole.Count.leaves5b, for other oracles. -/
noncomputable section
namespace Vrf.Ring
open Classical Common Qrom Function Vrf.Vole.Count
open scoped ENNReal
variable {Ω α Z Pos K C : Type} {V : Z → Type} {ν : (z : Z) → PMF (V z)} [Fintype K] [Fintype C] [Nonempty C] {pt : Pos × K → Z}
  {read : (x : Pos × K) → V (pt x) → C}

theorem twin_serves (inj : Injective pt) (law : ∀ x c, ∑' t, ν (pt x) t * ind (read x t = c) ≤ (Fintype.card C : ℝ≥0∞)⁻¹)
    {τ : PMF Ω} {tab put o} (f : Fresh τ tab put ν o) {m : Z → Bool} (hm : ∀ x, m (pt x)) (mo : ∀ z, m z → o z)
    (opened : α → Finset (Pos × K)) {n : ℕ} (hn : ∀ y, (opened y).card ≤ n) : let ε : ℝ := Fintype.card K / (2 * Fintype.card C)
    ∃ P, Serves P τ tab (fun w y => ∃ x ∈ opened y, ∃ s, s ≠ x.2 ∧ read (x.1, s) (tab w _) = read x (tab w _)) m ε (2 * n * ε) := by
  intro ε
  have h0 : 0 ≤ ε := by positivity
  have hE : (Fintype.card K : ℝ≥0∞) * (2⁻¹ * (Fintype.card C : ℝ≥0∞)⁻¹) = .ofReal ε := by
    rw [ENNReal.ofReal_div_of_pos (by have := Fintype.card_pos (α := C); positivity), ENNReal.ofReal_mul (by norm_num), div_eq_mul_inv,
      ENNReal.mul_inv (by simp) (by simp)]
    simp
  have inner (x : Pos × K) (P Q : Prop) (c : C) : ∑' t : V (pt x), 2⁻¹ * chance ν [⟨pt x, t⟩] * ind ((P ∧ read x t = c) ∧ Q) ≤
      2⁻¹ * (Fintype.card C : ℝ≥0∞)⁻¹ * ind Q := by
    refine le_trans ?_ (mul_le_mul_left (mul_le_mul_right (law x c) _) _)
    rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_right]
    refine ENNReal.tsum_le_tsum fun t => ?_
    simp only [chance, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, mul_assoc, ← ind_and]
    gcongr
    exact ind_mono fun h => ⟨h.1.2, h.2⟩
  have c : ∀ i : Σ x : Pos × K, K × V (pt x), ∀ z ∈ keys (V := V) [⟨pt i.1, i.2.2⟩], o z :=
    fun i z hz => by obtain rfl : z = pt i.1 := by simpa using hz
                     exact mo _ (hm _)
  refine ⟨writes (ι := Σ x : Pos × K, K × V (pt x)) tab put ν 2⁻¹ (fun c => [⟨pt c.1, c.2.2⟩])
    (fun g c => c.2.1 ≠ c.1.2 ∧ read c.1 c.2.2 = read (c.1.1, c.2.1) (g _)) fun _ c y => c.1 ∈ opened y ∨ (c.1.1, c.2.1) ∈ opened y,
    writes_covers f c ?_, fun w z hz => writes_off f c w fun i h => hz ?_, fun w z => (writes_load f c w z).trans ?_,
      fun w y => (writes_heap w y).le.trans ?_⟩
  · rintro u y ⟨⟨p, k⟩, hx, k', ne, e⟩
    refine ⟨{⟨(p, k), k', tab u _⟩, ⟨(p, k'), k, tab u _⟩}, ?_, fun i hi => ?_⟩
    · rw [Finset.card_pair fun h => ne (congrArg (·.1.2) h).symm]
      simp [ENNReal.mul_inv_cancel]
    · have key : ∀ a b : K, a ≠ b → ∀ g : Table V, (∀ z, z ∉ [pt (p, b)] → g z = tab u z) →
          read (p, a) (g _) = read (p, a) (tab u _) := fun a b ab g h => by
        rw [h _ (by simpa [inj.eq_iff] using ab)]
      rcases Finset.mem_insert.1 hi with rfl | hi
      · exact ⟨by simp, by simp, fun g h => ⟨⟨ne, (e.symm.trans (key _ _ ne g h).symm :)⟩, .inl hx⟩⟩
      · obtain rfl := Finset.mem_singleton.1 hi
        exact ⟨by simp, by simp, fun g h => ⟨⟨ne.symm, (e.trans (key _ _ ne.symm g h).symm :)⟩, .inr hx⟩⟩
  · obtain rfl : z = pt i.1 := by simpa using h
    exact hm _
  · rw [ENNReal.tsum_sigma']
    have one : ∀ x : Pos × K, ∑' b : K × V (pt x), 2⁻¹ * chance ν [⟨pt x, b.2⟩] *
        ind ((b.1 ≠ x.2 ∧ read x b.2 = read (x.1, b.1) (tab w _)) ∧ z ∈ [pt x]) ≤ .ofReal ε * ind (z = pt x) := fun x => by
      rw [ENNReal.tsum_prod']
      refine (ENNReal.tsum_le_tsum fun k => inner x (k ≠ x.2) (z ∈ [pt x]) (read (x.1, k) (tab w _))).trans ?_
      simp [tsum_fintype, ← hE, mul_assoc]
    refine (ENNReal.tsum_le_tsum one).trans ?_
    by_cases h : ∃ x, z = pt x
    · obtain ⟨x, rfl⟩ := h
      rw [tsum_eq_single x fun x' n => by rw [ind_neg fun e => n (inj e).symm, mul_zero]]
      simp [ind_pos]
    · simp [ind_neg, not_exists.1 h]
  · rw [ENNReal.tsum_sigma']
    let sw : (Pos × K) × K → (Pos × K) × K := fun b => ((b.1.1, b.2), b.1.2)
    have cnt : ∑' b : (Pos × K) × K, ind (b.1 ∈ opened y) ≤ n * Fintype.card K := by
      rw [ENNReal.tsum_prod', ENNReal.tsum_comm]
      simp only [tsum_ind_mem]
      rw [tsum_fintype, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, mul_comm]
      gcongr; exact_mod_cast hn y
    have cnt' : ∑' b : (Pos × K) × K, ind ((sw b).1 ∈ opened y) ≤ n * Fintype.card K :=
      ((Involutive.toPerm sw fun _ => rfl).tsum_eq fun b => ind (b.1 ∈ opened y)).le.trans cnt
    calc _ ≤ ∑' x : Pos × K, ∑' k : K, 2⁻¹ * (Fintype.card C : ℝ≥0∞)⁻¹ *
            (ind (x ∈ opened y) + ind ((x.1, k) ∈ opened y)) := ENNReal.tsum_le_tsum fun x => by
          rw [ENNReal.tsum_prod']
          exact ENNReal.tsum_le_tsum fun k => (inner x (k ≠ x.2) (x ∈ opened y ∨ (x.1, k) ∈ opened y)
            (read (x.1, k) (tab w _))).trans (mul_le_mul_right (ind_or_le _ _) _)
      _ = 2⁻¹ * (Fintype.card C : ℝ≥0∞)⁻¹ * (∑' b : (Pos × K) × K, ind (b.1 ∈ opened y) +
            ∑' b : (Pos × K) × K, ind ((sw b).1 ∈ opened y)) := by
          rw [← ENNReal.tsum_add, ← ENNReal.tsum_mul_left]
          exact (ENNReal.tsum_prod' (f := fun b : (Pos × K) × K => 2⁻¹ * (Fintype.card C : ℝ≥0∞)⁻¹ *
            (ind (b.1 ∈ opened y) + ind ((sw b).1 ∈ opened y)))).symm
      _ ≤ 2⁻¹ * (Fintype.card C : ℝ≥0∞)⁻¹ * (n * Fintype.card K + n * Fintype.card K) := by gcongr
      _ = _ := by
          rw [ENNReal.ofReal_mul (by positivity), ← hE, ENNReal.ofReal_mul (by norm_num)]
          simp; ring
end Vrf.Ring
