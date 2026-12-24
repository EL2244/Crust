import Leaf
/-! The four leaves as instances; the objects exist; the honest prover passes. -/
open Polynomial Finset Module PolyMultLevels
open scoped Classical NNReal
namespace TowerLevels
variable {B K F Pos Col O St : Type} [Field B] [Field K] [Field F] [Algebra B K] [Algebra K F]
  [Algebra B F] [IsScalarTower B K F] [Algebra (ZMod 2) K] [Fintype B] [Fintype F] [CharP F 2]
  [Fintype Pos] {Dom : Finset B}

/-- `w, H, r, t, A`, then bits of seeds, `ζ`, points (merging coin included), all unground.
Rows V, S with ground 0, 13, 13 or 15 (target 132); rows V, S with ground 0, 17, 17 or 15 (target 136). -/
def leafRows : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
  [(644, 81, 176, 25, 1878, 133, 133 - 13, 132 - 13), (596, 87, 186, 25, 1985, 132, 132 - 13, 132 - 15),
   (644, 99, 208, 26, 2225, 137, 136 - 17, 136 - 17), (596, 107, 218, 27, 2441, 137, 136 - 17, 136 - 15)]

theorem leafRows_numbers : ∀ x ∈ leafRows, let (w, H, r, t, A, a, b, c) := x
    1 ≤ w ∧ 0 < H ∧ max (2 ^ 4 * H + 3 * r) (2 ^ 4 * H + 1) ≤ A ∧ A ≤ t * 2048 ∧ t * 2048 ≤ 2 ^ 16 ∧
    (w / 2 ^ 64 : ℚ) ^ (r + 1) * (ch (t * 2048) (2 ^ 4 * H + r + (r + 1)) /
      ch (A - (r + 1)) (2 ^ 4 * H + r)) ≤ 1 / 2 ^ a ∧
    ((H + r - 1 : ℕ) / 2 ^ 128 : ℚ) ≤ 1 / 2 ^ b ∧
    ((max A (2 ^ 4 * H + 127 + r) - 1 : ℕ) / t : ℚ) ^ t / 2048 ^ t + t / 2 ^ 128 ≤ 1 / 2 ^ c := by
  decide +kernel

theorem leaf_rows (hB : Fintype.card B = 2 ^ 16) (h8 : finrank B F = 8) {w H r t As a b c : ℕ}
    (hx : (w, H, r, t, As, a, b, c) ∈ leafRows) (Λ : Leaf B K F Pos Dom w H r t) (hn : #Dom = t * 2048)
    (hm : ∀ q, #(Λ.str q) = 2048) (off : St → Col → K) (row : St → Col → Fin w → B)
    {π : St → Proto O} {cl : O → End F w} {Rel : St → Table B ((Fin w × Unit) × (Fin 4 → Bool)) H → Prop}
    (s1 : ∀ st, S1 (Rel st) (π st) (fun o j => (cl o).y j.1.1 * (cl o).y' j.2) fun o => (cl o).adm)
    {later : St → Λ.View O → Proto Prop} (hl : ∀ st (p : Λ.View O), p.g.degree < (2 ^ 4 * H + r : ℕ) →
      p.g₂.degree < (2 ^ 4 * H + 127 : ℕ) → ¬ p.merged (cl p.o) → (later st p).RBR Not)
    (A : Solver (2 ^ 4 * H) r Dom (Fin w) Unit) (pr : Projection B H) :
    (Λ.proto off row π cl (1 / 2 ^ a) (1 / 2 ^ b) (1 / 2 ^ c) later A pr).Knowledge Rel := by
  obtain ⟨n1, n2, n3, -, -, x, y, z⟩ := leafRows_numbers _ hx
  have hF : Fintype.card F = 2 ^ 128 := by rw [card_eq_pow_finrank (K := B), hB, h8, ← pow_mul]
  simp only [← Rat.cast_le (K := ℝ), ch_eq] at x y z
  refine Λ.knowledge h8 n1 n2 n3 ?_ ?_ ?_ off row s1 hl A pr
  · rw [hn, bin]
    generalize 64 = u at x ⊢
    push_cast at x ⊢
    exact x
  · rw [hF]
    generalize 128 = u at y ⊢
    generalize H + r - 1 = v at y ⊢
    push_cast at y ⊢
    exact y
  · simp only [hF, hm, prod_const, card_fin]
    generalize 128 = u at z ⊢
    generalize max As (2 ^ 4 * H + 127 + r) - 1 = v at z ⊢
    push_cast at z ⊢
    exact z

/-- The honest prover passes: clear checks (unless `ζ ∈ K`) and the merged claim, for any mask `f₀`. -/
theorem Leaf.honest (h8 : finrank B F = 8) {w H r t : ℕ} (Λ : Leaf B K F Pos Dom w H r t)
    (f : Fin w → B[X]) (hf : ∀ i, (f i).degree < (2 ^ 4 * H : ℕ)) (f₀ : K[X])
    (h₀ : f₀.degree < (2 ^ 4 * H + r : ℕ)) (ans : Pos → ZMod 2) :
    ∃ g : K[X], g.degree < (2 ^ 4 * H + r : ℕ) ∧ ∀ (o : O) (c : End F w),
      let h := fold (fun j : (Fin w × Unit) × _ => c.y j.1.1 * c.y' j.2) fun j => Λ.σ.cmp (f j.1.1) j.2
      h.degree < H ∧ ∀ ζ : F, ζ ^ Fintype.card B ^ 4 ≠ ζ → ∃ g₂ : B[X], g₂.degree < (2 ^ 4 * H + 127 : ℕ) ∧
        ∀ x γ, let p : Λ.View O := ⟨ev f₀, fun i => ev (f i), ans, g, o, h, ζ, g₂, x, γ⟩
          (h ∈ c.adm → p.clear c) ∧ p.merged c := by
  have c2 : CharP K 2 := (algebraMap K F).charP (algebraMap K F).injective 2
  have c3 : CharP B 2 := (algebraMap B F).charP (algebraMap B F).injective 2
  have hz : ∀ i, (Λ.z ans i).natDegree ≤ r := fun i => natDegree_sum_le_of_forall_le _ _ fun j _ =>
    (natDegree_C_mul_le _ _).trans
      (natDegree_map_le.trans ((natDegree_eq_of_degree_eq_some (cantor_deg _)).trans_le j.is_le))
  refine ⟨f₀ + ∑ i, Λ.z ans i * (f i).map (algebraMap B K), deg_add_lt h₀ (deg_sum_lt _ fun i _ =>
    deg_mul_lt (hz i) (by rw [degree_map]; exact hf i) le_rfl), fun o c => ⟨?_, fun ζ hζ => ?_⟩⟩
  · exact deg_sum_lt _ fun j _ => deg_mul_lt (natDegree_C _).le
      (by rw [degree_map]; exact Λ.σ.cmp_deg (hf _) _) le_rfl
  have hg := generator_off h8 hζ
  obtain ⟨-, a, b, -⟩ := clear_check_complete Λ.σ (realisation_dual Λ.σ hg (tower_dual Λ.σ_eq Λ.basis_eq)
    fun j : (Fin w × Unit) × _ => c.y j.1.1 * c.y' j.2) (fun i => hf i.1) (∅ : Finset Dom)
  rw [show finrank B F * 2 ^ 4 - 1 = 127 by rw [h8]; rfl] at a
  simp only [Λ.top] at b
  refine ⟨_, a, fun x γ => ?_⟩
  intro p
  refine ⟨fun h => ⟨h, hζ, b⟩, sum_eq_zero fun q _ => ?_⟩
  have e1 : p.target c (p.x q) = ev p.g₂ (p.x q).1 := by
    rw [← Λ.point c p hg]
    simp only [p, ev_sum, ev_mul]
  have e2 : ev p.g (p.x q).1 = p.U₀ (p.x q) +
      ∑ i, ev (Λ.z p.ans i) (p.x q).1 * algebraMap B K (p.U i (p.x q)) := by
    simp only [p, ev_add, ev_sum, ev_mul, ev_map]
  rw [e1, add_right_comm, ← e2, CharTwo.add_self_eq_zero, CharTwo.add_self_eq_zero]
  simp

/-- Fields of `2^16, 2^64, 2^128` elements in a tower, a domain and a leaf of each shape exist. -/
theorem leaf_exists (w H r t : ℕ) (h : t * 2048 ≤ 2 ^ 16) : ∃ (B K F : Type) (_ : Field B) (_ : Field K)
    (_ : Field F) (_ : Algebra B K) (_ : Algebra K F) (_ : Algebra B F) (_ : IsScalarTower B K F)
    (_ : Algebra (ZMod 2) K) (_ : Fintype B) (_ : Fintype K) (_ : Fintype F) (_ : CharP F 2) (Dom : Finset B)
    (Λ : Leaf B K F (Fin (r + 1) × Bool × Fin 64) Dom w H r t), Fintype.card B = 2 ^ 16 ∧
      Fintype.card K = 2 ^ 64 ∧ finrank B F = 8 ∧ #Dom = t * 2048 ∧ (∀ q, #(Λ.str q) = 2048) ∧
      ∃ ζ : F, ζ ^ Fintype.card B ^ 4 ≠ ζ := by
  let B := GaloisField 2 16
  let K := FiniteField.Extension B 2 4
  have : CharP K 2 := charP_of_injective_algebraMap (algebraMap B K).injective 2
  let F := FiniteField.Extension K 2 2
  let _ : Algebra B F := ((algebraMap K F).comp (algebraMap B K)).toAlgebra
  have tw : IsScalarTower B K F := .of_algebraMap_eq' rfl
  have fB : Fintype B := Fintype.ofFinite _
  have fK : Fintype K := Fintype.ofFinite _
  have fF : Fintype F := Fintype.ofFinite _
  have hB : Fintype.card B = 2 ^ 16 := by rw [← Nat.card_eq_fintype_card, GaloisField.card 2 16 (by norm_num)]
  have k4 : finrank B K = 4 := FiniteField.finrank_extension _ _ _
  have k2 : finrank K F = 2 := FiniteField.finrank_extension _ _ _
  have hK : Fintype.card K = 2 ^ 64 := by rw [card_eq_pow_finrank (K := B), hB, k4, ← pow_mul]
  have hF : Fintype.card F = 2 ^ 128 := by rw [card_eq_pow_finrank (K := K), hK, k2, ← pow_mul]
  obtain ⟨Dom, -, hD⟩ := exists_subset_card_eq (s := (univ : Finset B)) (h.trans hB.ge)
  have ε : Dom ≃ Fin t × Fin 2048 := Fintype.equivOfCardEq (by simp [hD])
  obtain ⟨σ, s1, s2⟩ := tower_split (B := B) 4
  have hb : finrank (ZMod 2) K = 64 := Nat.pow_right_injective le_rfl (by
    simpa [hK] using (Module.card_eq_pow_finrank (K := ZMod 2) (V := K)).symm)
  obtain ⟨v, hv⟩ : ∃ v : F, v ∉ Set.range (algebraMap K F) := by
    by_contra hn
    have := Fintype.card_le_of_surjective (algebraMap K F) fun v => not_not.1 (not_exists.1 hn v)
    rw [hK, hF] at this
    norm_num at this
  refine ⟨B, K, F, _, _, _, _, _, _, tw, _, fB, fK, fF,
    charP_of_injective_algebraMap (algebraMap K F).injective 2, Dom,
    ⟨_, (Module.finBasisOfFinrankEq _ _ hb).linearIndependent, id, fun _ _ => id, σ, s1, s2, v, hv,
      fun q => {x | (ε x).1 = q}, fun q q' h => disjoint_filter.2 fun x _ a b => h (a.symm.trans b)⟩,
    hB, hK, by rw [← finrank_mul_finrank B K F, k4, k2], hD, fun q => ?_, ?_⟩
  · rw [← card_map ε.toEmbedding, show Finset.map ε.toEmbedding _ = {q} ×ˢ univ by
      ext x; simp [eq_comm, Prod.ext_iff]]
    simp
  · by_contra hn
    have e : 1 < Fintype.card B ^ 4 := by rw [hB]; norm_num
    obtain ⟨bad, b1, b2⟩ := roots_bad (FiniteField.X_pow_card_sub_X_ne_zero F e)
      (FiniteField.X_pow_card_sub_X_natDegree_eq F e).le
    have := (card_le_card fun ζ _ => b2 ζ (by
      rw [eval_sub, eval_pow, eval_X, not_not.1 (not_exists.1 hn ζ), sub_self])).trans (a := #(univ : Finset F)) b1
    rw [card_univ, hF, hB] at this
    norm_num at this
end TowerLevels
