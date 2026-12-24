import ModThree.Background.Cube
import ModThree.Rank.Multiplication

/-!
# Giving a hard function a leading term (Step 1 of Theorem 5.1)

We declare that `f` has degree `D`, and take a basis adapted to the resulting filtration `G_j`. In it the leading part of
multiplication by `f` has rank at least `r(f) 2^B`.
-/

noncomputable section

namespace ModThree

open Finset Module Algebra Submodule

variable {ι I K W : Type} [Field K] [AddCommGroup W] [Module K W]

/-! ## Adapted bases -/

/-- For each `j`, the basis vectors of degree at most `j` span `F j`. -/
def Adapted (b : Basis I K W) (deg : I → ℤ) (F : ℤ → Submodule K W) : Prop := ∀ j, F j = span K (b '' {i | deg i ≤ j})

theorem Adapted.mem_iff {b : Basis I K W} {deg : I → ℤ} {F : ℤ → Submodule K W} (adapted : Adapted b deg F) {j : ℤ} {g : W} :
    g ∈ F j ↔ ∀ i, j < deg i → b.repr g i = 0 := by
  simp only [adapted j, b.mem_span_image, Finsupp.support_subset_iff, Set.mem_ofPred_eq, not_le]

theorem exists_adapted [FiniteDimensional K W] {F : ℤ → Submodule K W} (mono : Monotone F) (bot : ∀ j < 0, F j = ⊥) {t : ℕ}
    (top : F t = ⊤) : ∃ (I : Type) (_ : Fintype I) (b : Basis I K W) (deg : I → ℤ), Adapted b deg F := by
  classical
  have stage (t : ℕ) : ∃ (s : Set W) (deg : W → ℤ), LinearIndepOn K id s ∧ (∀ v ∈ s, deg v < t ∧ v ∈ F (deg v)) ∧
      ∀ j < (t : ℤ), F j ≤ span K {v ∈ s | deg v ≤ j} := by
    induction t with
    | zero => exact ⟨∅, 0, linearIndepOn_empty _ _, by simp, fun j hj => (bot j hj).trans_le bot_le⟩
    | succ t ih =>
      obtain ⟨s, deg, independent, mem, spans⟩ := ih
      obtain ⟨s', inside, sub, spans', independent'⟩ :=
        exists_linearIndepOn_id_extension (t := F t) independent fun v hv => mono (mem v hv).1.le (mem v hv).2
      refine ⟨s', fun v => if v ∈ s then deg v else t, independent', fun v hv => ?_, fun j hj => ?_⟩
      · have : v ∈ F t := inside hv
        grind
      · obtain lt | rfl : j < t ∨ j = t := by omega
        · exact (spans j lt).trans (span_mono fun v hv => ⟨sub hv.1, by simpa [hv.1] using hv.2⟩)
        · exact le_trans spans' (span_mono fun v hv => ⟨hv, by have := mem v; grind⟩)
  obtain ⟨s, deg, independent, mem, spans⟩ := stage (t + 1)
  have spans (j : ℤ) : F j ≤ span K {v ∈ s | deg v ≤ j} := by
    rcases le_total j t with h | h
    · exact spans j (by omega)
    · exact (le_top.trans top.ge).trans ((spans t (by omega)).trans (span_mono fun v hv => ⟨hv.1, hv.2.trans h⟩))
  obtain ⟨b, hb⟩ : ∃ b : Basis s K W, ∀ v, b v = v :=
    ⟨.mk independent (top.ge.trans ((spans t).trans (span_mono fun v hv => ⟨⟨v, hv.1⟩, rfl⟩))), by simp⟩
  refine ⟨s, FiniteDimensional.fintypeBasisIndex b, b, fun v => deg v, fun j => le_antisymm ?_ (span_le.2 ?_)⟩
  · exact (spans j).trans (span_mono fun v hv => ⟨⟨v, hv.1⟩, hv.2, hb _⟩)
  · rintro _ ⟨v, low, rfl⟩
    exact hb v ▸ mono low (mem v v.2).2

variable [Fintype I] [DecidableEq I]

theorem Adapted.raises {Ω : Type} {b : Basis I K (Ω → K)} {deg : I → ℤ} {F : ℤ → Submodule K (Ω → K)}
    (adapted : Adapted b deg F) {g : Ω → K} {d : ℤ} (maps : ∀ j, ∀ h ∈ F j, g * h ∈ F (j + d)) :
    Raises deg (leftMulMatrix b g) d := fun i j lt => by
  rw [leftMulMatrix_eq_repr_mul]
  refine adapted.mem_iff.1 (maps _ _ (adapted.mem_iff.2 fun k lt => ?_)) i lt
  rw [b.repr_self_apply, ite_eq_right (by rintro rfl; omega)]

/-! ## The spaces `V_j` and `G_j` -/

variable {D : ℕ} {f : (ι → Bool) → Bool} {g : (ι → Bool) → K} {j : ℤ}

theorem V_natCast (d : ℕ) : V ι K d = lowDegreeIn cubePoint d := ite_eq_right (by omega)
theorem V_of_neg (h : j < 0) : V ι K j = ⊥ := ite_eq_left h
theorem G_of_neg (h : j < 0) : G K D f j = ⊥ := by simp [G, V_of_neg h, V_of_neg (by omega : j - D < 0)]
theorem V_le_G : V ι K j ≤ G K D f j := le_sup_left

theorem V_mono : Monotone (V ι K) := fun i j le => by
  unfold V
  split_ifs <;> first | exact bot_le | omega | exact lowDegreeIn_mono (by omega)

theorem G_mono : Monotone (G K D f) := fun _ _ le => sup_le_sup (V_mono le) (map_mono (V_mono (by omega)))

theorem mem_G : g ∈ G K D f j ↔ ∃ u ∈ V ι K j, ∃ v ∈ V ι K (j - D), ∀ x, g x = u x + bit (f x) * v x := by
  refine mem_sup.trans (exists_congr fun u => and_congr_right fun _ =>
    ⟨?_, fun ⟨v, hv, eq⟩ => ⟨_, ⟨v, hv, rfl⟩, (funext eq).symm⟩⟩)
  rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
  exact ⟨v, hv, fun _ => rfl⟩

theorem variable_mul_mem_V (i : ι) (hg : g ∈ V ι K j) : (fun x => bit (x i)) * g ∈ V ι K (j + 1) := by
  rcases lt_or_ge j 0 with neg | nonneg
  · obtain rfl : g = 0 := by simpa [V_of_neg neg] using hg
    simp
  · obtain ⟨d, rfl⟩ := Int.eq_ofNat_of_zero_le nonneg
    rw [V_natCast] at hg
    rw [show (d + 1 : ℤ) = (1 + d : ℕ) by omega, V_natCast]
    exact (hasCubeDegreeLE_bit i).mul hg

/-- A variable still raises degrees by at most one. -/
theorem variable_mul_mem_G (i : ι) (hg : g ∈ G K D f j) : (fun x => bit (x i)) * g ∈ G K D f (j + 1) := by
  obtain ⟨u, hu, v, hv, eq⟩ := mem_G.1 hg
  exact mem_G.2 ⟨_, variable_mul_mem_V i hu, _, V_mono (by omega) (variable_mul_mem_V i hv), fun x => by simp [eq]; ring⟩

/-- Since `f² = f`, multiplication by `f` raises degrees by at most `D`. -/
theorem self_mul_mem_G (hg : g ∈ G K D f j) : (fun x => bit (f x)) * g ∈ G K D f (j + D) := by
  obtain ⟨u, hu, v, hv, eq⟩ := mem_G.1 hg
  exact mem_G.2 ⟨0, zero_mem _, u + v, add_mem (V_mono (by omega) hu) (V_mono (by omega) hv), fun x => by
    cases h : f x <;> simp [eq, h]⟩

variable [Fintype ι]

/-- Whatever `G` gains over `V` in degree `j` lies in the image of the leading block that ends in degree `j`. -/
theorem finrank_G_le {b : Basis I K ((ι → Bool) → K)} {deg : I → ℤ} (adapted : Adapted b deg (G K D f)) (j : ℤ) :
    finrank K (G K D f j) + finrank K (V ι K (j - 1)) ≤ finrank K (G K D f (j - 1)) + finrank K (V ι K j) +
      (leadingBlock deg (leftMulMatrix b fun x => bit (f x)) D (j - D)).rank := by
  have raises := adapted.raises fun _ _ => self_mul_mem_G
  -- The part of degree exactly `j`. It identifies `G_j / G_{j-1}` with a space of coordinates.
  let part : ((ι → Bool) → K) →ₗ[K] I → K := .pi fun i => if deg i = j then b.coord i else 0
  have part_apply (g i) : part g i = if deg i = j then b.repr g i else 0 := by by_cases h : deg i = j <;> simp [part, h]
  have kernel : G K D f j ⊓ LinearMap.ker part = G K D f (j - 1) := by
    ext g
    simp only [Submodule.mem_inf, LinearMap.mem_ker, funext_iff, part_apply, adapted.mem_iff, Pi.zero_apply]
    grind
  have image : (G K D f j).map part ≤
      (V ι K j).map part ⊔ LinearMap.range (leadingBlock deg (leftMulMatrix b fun x => bit (f x)) D (j - D)).mulVecLin := by
    rw [G, Submodule.map_sup]
    refine sup_le_sup_left ?_ _
    rintro _ ⟨_, ⟨h, low, rfl⟩, rfl⟩
    refine ⟨b.repr h, funext fun i => ?_⟩
    rw [part_apply, LinearMap.mulLeft_apply, ← leftMulMatrix_mulVec_repr]
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, leadingBlock, Matrix.of_apply]
    clear kernel part_apply
    split_ifs
    · exact sum_congr rfl fun k _ => by have := raises i k; have := adapted.mem_iff.1 (V_le_G low) k; grind
    · exact sum_eq_zero fun k _ => by grind
  have dim_G := finrank_map_add_finrank_inf_ker part (G K D f j)
  have dim_V := finrank_map_add_finrank_inf_ker part (V ι K j)
  have := (Submodule.finrank_mono image).trans (Submodule.finrank_add_le_finrank_add_finrank _ _)
  have := Submodule.finrank_mono (le_inf (V_mono (by omega : j - 1 ≤ j)) (V_le_G.trans (kernel.ge.trans inf_le_right)))
  rw [kernel] at dim_G
  unfold Matrix.rank
  omega

/-! ## Leading parts of functions -/

/-- There is a basis with degrees, in which every variable raises degrees by at most one, and `g` raises them by at most
`D` and has the leading part `N`. -/
def HasLeadingPart (g : (ι → Bool) → K) (D : ℕ) (N : Matrix I I K) : Prop :=
  ∃ (b : Basis I K ((ι → Bool) → K)) (deg : I → ℤ), (∀ i, Raises deg (leftMulMatrix b fun x => bit (x i)) 1) ∧
    Raises deg (leftMulMatrix b g) D ∧ leadingPart deg (leftMulMatrix b g) D = N

theorem HasLeadingPart.card_eq {N : Matrix I I K} : HasLeadingPart g D N → Fintype.card I = 2 ^ Fintype.card ι
  | ⟨b, _⟩ => by classical simp [card_index b]

/-- A polynomial of lower degree drops out of the leading part. -/
theorem HasLeadingPart.rank_le [DecidableEq ι] [DecidableEq K] {N : Matrix I I K} {P : (ι → Bool) → K} {d : ℕ}
    (h : HasLeadingPart g (d + 1) N) (hP : HasCubeDegreeLE P d) : N.rank ≤ hammingNorm (P + g) := by
  obtain ⟨b, deg, vars, raises, rfl⟩ := h
  refine (raises.rank_leadingPart_le_add (raises_of_degree vars hP) (by omega)).trans_eq ?_
  rw [add_comm, ← map_add, rank_leftMulMatrix]

variable (K) in
/-- **Step 1: a single block.** The leading part squares to zero, and has at least `r(f) 2^B` pairs. -/
theorem one_block (pos : 0 < D) (f : (ι → Bool) → Bool) :
    ∃ (I : Type) (_ : Fintype I) (_ : DecidableEq I) (N : Matrix I I K),
      HasLeadingPart (fun x => bit (f x)) D N ∧ N * N = 0 ∧ gain K D f * Fintype.card I ≤ N.rank := by
  classical
  obtain ⟨I, _, b, deg, adapted⟩ := exists_adapted (F := G K D f) G_mono (fun _ => G_of_neg) (t := Fintype.card ι)
    (eq_top_iff.2 fun g _ => V_le_G ((V_natCast _).ge (hasCubeDegreeLE_card g)))
  have raises := adapted.raises fun _ _ => self_mul_mem_G
  have steps := finrank_G_le adapted
  set A := leftMulMatrix b fun x => bit (f x)
  refine ⟨I, inferInstance, inferInstance, leadingPart deg A D,
    ⟨b, deg, fun i => adapted.raises fun _ _ => variable_mul_mem_G i, raises, rfl⟩, ?_, ?_⟩
  · have idempotent : A * A = A := by
      rw [← map_mul]
      exact congrArg _ (funext fun x => by cases h : f x <;> simp [h])
    rw [← raises.leadingPart_mul raises, idempotent, raises.leadingPart_eq_zero (by omega)]
  · have telescoped (t : ℤ) : ∃ s : Finset ℤ, (∀ j ∈ s, j ≤ t - D) ∧
        finrank K (G K D f t) ≤ finrank K (V ι K t) + ∑ j ∈ s, (leadingBlock deg A D j).rank := by
      induction h : (t + 1).toNat generalizing t with
      | zero => exact ⟨∅, by simp, by rw [G_of_neg (by omega)]; simp⟩
      | succ m ih =>
        obtain ⟨s, below, bound⟩ := ih (t - 1) (by omega)
        refine ⟨insert (t - D) s, by grind, ?_⟩
        rw [sum_insert fun mem => by have := below _ mem; omega]
        have := steps t
        omega
    rw [show (Fintype.card I : ℝ) = 2 ^ Fintype.card ι by simp [card_index b], ← le_div_iff₀ (by positivity)]
    refine ciSup_le fun t => div_le_div_of_nonneg_right (sub_le_iff_le_add'.2 ?_) (by positivity)
    obtain ⟨s, -, bound⟩ := telescoped t
    have blocks := (raises_leadingPart (deg := deg) (A := A) (D := D)).sum_rank_leadingBlock_le s
    simp only [leadingBlock_leadingPart] at blocks
    exact_mod_cast bound.trans (Nat.add_le_add_left blocks _)

end ModThree
