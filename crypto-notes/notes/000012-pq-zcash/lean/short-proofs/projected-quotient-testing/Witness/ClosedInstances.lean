import Statements
import LayerCertificates
import StaggeredTestRows
/-! Parameter rows of each law and two block folds, with no open hypothesis. -/
open Polynomial Finset Module
open scoped Classical NNReal
namespace ProjQuotientTest.Witness
open PolyMultLevels (Proto IsGenerator LastRound)

/-- The first row of the running example fits and holds, and meets the other hypotheses of `row_unpacked` and `row_points`. -/
theorem example_row : ∃ (ρ : Row) (B K : Type) (_ : Field B) (_ : Fintype B) (_ : Field K) (_ : Fintype K)
    (_ : Algebra B K) (Dom : Finset B) (𝒮 : Short B K (Fin 211) 73 211) (tot prod : ℕ), ρ.Fits ∧ ρ.Holds ∧
    (ρ.n, ρ.d, ρ.L, ρ.A, ρ.t₁, ρ.tγ, ρ.tq) = (230685, 413, 32, 729, (1, 128), (1, 125), (1, 108)) ∧
    Fintype.card B = ρ.Q ∧ #Dom = ρ.n ∧ finrank B K = ρ.c ∧ ρ.law = .unpacked 73 211 tot prod ∧ Nonempty 𝒮.Coins ∧
    𝒮.Classes ∧ 𝒮.Unpacked ∧ ∑ l, #(𝒮.A l) ≤ tot ∧ prod ≤ ∏ l, #(𝒮.A l) ∧ ρ.pts = .independent #Dom 13 := by
  obtain ⟨B, K, _, _, _, _, _, Dom, 𝒮, hB, hK, hn, h1, h2, h3, hs, -⟩ := running_example_exists
  have h := Row.sound_all group0_ok _ List.mem_cons_self
  exact ⟨_, B, K, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, Dom, 𝒮, _, _, h.1, h, rfl, hB, hn, hK, rfl, h1, h2, h3,
    by simp only [hs, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, le_refl],
    by simp only [hs, prod_const, card_univ, Fintype.card_fin, le_refl], hn ▸ rfl⟩

abbrev B0 : Type := GaloisField 2 32
abbrev F0 : Type := FiniteField.Extension B0 2 4
noncomputable instance : Fintype B0 := .ofFinite _
noncomputable instance : Fintype F0 := .ofFinite _
lemma rank_F0 : finrank B0 F0 = 4 := FiniteField.finrank_extension _ _ _
noncomputable abbrev Z0 : Finset F0 := {ζ | IsGenerator B0 ζ}
lemma card_Z0 : 2 ^ 128 ≤ #Z0 + 2 ^ 65 := by
  have := gen_card (B := B0) (K := F0)
  rw [rank_F0, ← Nat.card_eq_fintype_card, GaloisField.card 2 32 (by norm_num)] at this
  exact this
lemma err_Z0 : ((25 : ℕ) : ℝ) / #Z0 ≤ (1 / 2 ^ 123 : ℝ≥0) := by
  have h : (2 : ℝ) ^ 128 ≤ #Z0 + 2 ^ 65 := by exact_mod_cast card_Z0
  push_cast
  rw [div_le_div_iff₀ (by linarith) (by positivity)]
  linarith

lemma card_B0 : Fintype.card B0 = 2 ^ 32 := Nat.card_eq_fintype_card.symm.trans (GaloisField.card 2 32 (by norm_num))
lemma extension (n : ℕ) [NeZero n] : ∃ (K : Type) (_ : Field K) (_ : Fintype K) (_ : Algebra B0 K), finrank B0 K = n :=
  ⟨FiniteField.Extension B0 2 n, inferInstance, .ofFinite _, inferInstance, FiniteField.finrank_extension _ _ _⟩
section
variable (x : Fin 230685 → B0)
/-- `row_long` at the row with one sample of degree 354 and powers. -/
theorem example_row_long : ∃ (K : Type) (_ : Field K) (_ : Fintype K) (_ : Algebra B0 K), finrank B0 K = 354 ∧
    ∀ U : Fin 230685 → Fin 211 → B0, Names (R := fun o : K × K => AEval B0 K o.1) 413 x U
      (fun o i => AEval.of B0 K o.1 (o.2 ^ (i : ℕ))) 1 729 174 3 4 ∅ (dy (1, 128)) (dy (1, 125)) := by
  obtain ⟨K, _, _, _, hK⟩ := extension 354
  refine ⟨K, inferInstance, inferInstance, inferInstance, hK, fun U => ?_⟩
  have h := row_long (x := x) (U := U) (c₀ := 210) (ψ := fun (y : K) (i : Fin 211) => y ^ (i : ℕ))
    (example_rows_hold _ (.tail _ (.tail _ (.head _)))) card_B0 (by simp) ∅ hK rfl delta_pow
  exact h

/-- `row_classes` at the row with 95 classes. -/
theorem example_row_classes : ∃ 𝒮 : Short B0 F0 (Fin 211) 95 211, ∀ U,
    Names 413 x U 𝒮.psi 1 729 174 3 4 ∅ (dy (1, 128)) (dy (1, 125)) := by
  obtain ⟨𝒮, -, -, c, s⟩ := classes_exists (B := B0) (K := F0) (ℓ := 95) (a := fun i : Fin 211 => i) (fun i => i.2)
    (lam := fun _ => 1) (fun t =>
      have : Subsingleton {i : Fin 211 // (i : ℕ) = t} := ⟨fun a b => Subtype.ext (Fin.ext (a.2.trans b.2.symm))⟩
      (linearIndependent_subsingleton_index_iff _).2 fun _ => one_ne_zero) (c := 2) rank_F0 (fun _ => 44739242)
    (fun _ => by norm_num) (by rw [card_B0]; simp)
  replace s : ∀ l, #(𝒮.A l) = 44739242 * 2 ^ 96 := fun l => by
    rw [s, Module.card_eq_pow_finrank (K := B0), rank_F0, card_B0]; norm_num
  exact ⟨𝒮, fun U => row_classes (example_rows_more _ (.head _)) card_B0 (by simp) ∅ rank_F0 𝒮 rfl c
    (by simp only [s, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, le_refl])
    (by simp only [s, prod_const, card_univ, Fintype.card_fin, le_refl])⟩

/-- `row_one_set` at the row with 78 samples, four rows packed at each of 53 exponents. -/
theorem example_row_one_set : ∃ 𝒮 : Short B0 F0 (Fin 53 × Fin (finrank B0 F0)) 78 53, ∀ U,
    Names 413 x U 𝒮.psi 1 729 174 3 4 ∅ (dy (1, 128)) (dy (1, 125)) := by
  obtain ⟨lam, l⟩ := packing_exists (B := B0) (K := F0) 53
  obtain ⟨𝒮, -, -, m, s, b⟩ := one_set_exists (ℓ := 78) (fun i : Fin 53 × Fin (finrank B0 F0) => i.1.2) l
  rw [card_B0, rank_F0] at b
  exact ⟨𝒮, fun U => row_one_set (example_rows_more _ (.tail _ (.head _))) card_B0 (by simp) ∅ rank_F0 𝒮 rfl
    (by norm_num) s (by omega)⟩
end

/-- `row_points_refused` at the third set of Appendix A: 8 points drawn from 2^23 values, of which 2^20 name no point. -/
theorem example_row_refused : ∃ Dom : Finset B0, #Dom = 7340032 ∧
    LastRound (fun x : Fin 8 → Dom ⊕ Fin (2 ^ 20) => {p | ∃ q, x q = .inl p ∨ (x q).isRight}) 608 (dy (1, 110)) := by
  obtain ⟨Dom, -, hn⟩ := exists_subset_card_eq (s := (univ : Finset B0)) (n := 7340032) (by rw [card_univ, card_B0]; norm_num)
  exact ⟨Dom, hn, row_points_refused (table_rows_hold _ (.tail _ (.tail _ (.head _))))
    (by rw [hn, Fintype.card_fin]; rfl) (by rw [hn]; norm_num)⟩

/-- `row_staggered` at the supplement's set 1, with the whole field of 2^23 elements as the domain. -/
theorem example_row_staggered (w : ℕ) : ∃ (B K : Type) (_ : Field B) (_ : Fintype B) (_ : Field K) (_ : Fintype K)
    (_ : Algebra B K), Fintype.card B = 2 ^ 23 ∧ finrank B K = 348 ∧ ∀ U : B → Fin w → B,
      NamesStaggered 449 id U (univ : Finset K) 708 219 4 5 75
        (2 ^ (-(1704 / 10 : ℝ))) (2 ^ (-(1166 / 10 : ℝ))) (2 ^ (-(1129 / 10 : ℝ))) := by
  have := Fintype.ofFinite (GaloisField 2 23)
  have := Fintype.ofFinite (FiniteField.Extension (GaloisField 2 23) 2 348)
  have hB : Fintype.card (GaloisField 2 23) = 2 ^ 23 :=
    Nat.card_eq_fintype_card.symm.trans (GaloisField.card 2 23 (by norm_num))
  have hK := FiniteField.finrank_extension (GaloisField 2 23) 2 348
  refine ⟨_, _, _, _, _, ‹_›, _, hB, hK, fun U => ?_⟩
  have := row_staggered (x := id) (U := U) (staggered_rows_hold _ List.mem_cons_self) hB hB.le hK
  simpa using this

/-- The fold of 211 rows of 18 components, for any weights `y` and at every generator. -/
theorem example_folding (y : Fin 211 × Fin 18 → F0) : ∃ (Φ : F0 → B0[X] → F0) (Mu : F0 → Fin 211 → B0[X]),
    Z0.Nonempty ∧ ∀ ζ ∈ Z0, Folding (monomials B0 18) ζ (fun j => C (y j)) (Φ ζ) (Mu ζ) := by
  choose! Φ Mu h using fun ζ (h : ζ ∈ Z0) =>
    fold_exists (σ := monomials B0 18) (mem_filter.1 h).2 fun j => C (y j)
  exact ⟨Φ, Mu, card_pos.1 (by have := card_Z0; omega), h⟩

/-- The hypotheses of `block_fold_defect` hold together: weights 1, the zero rows and the false value `h = 1`. -/
theorem example_defect : ∃ ζ ∈ Z0, ∃ (Φ : B0[X] → F0) (Mu : Fin 211 → B0[X]) (g : B0[X]),
    Folding (monomials B0 18) ζ (fun _ => C 1) Φ Mu ∧
    (Psi (monomials B0 18) (φ := ((1, 0) : Vec B0 (Fin 211))) monic_one 1 fun _ => C 1).eval ζ ≠ 0 ∧ Φ g = (1 : F0[X]).eval ζ := by
  obtain ⟨Φ, Mu, ⟨ζ, hζ⟩, h⟩ := example_folding fun _ => 1
  have d := Delta_spec (monomials B0 18) (monic_one (R := B0))
  have c : (monomials B0 18).cmp 0 = 0 := by
    have := (monomials B0 18).cmp_asm 0
    rwa [show (monomials B0 18).asm 0 = 0 by simp [PolyMultLevels.Split.asm]] at this
  refine ⟨ζ, hζ, Φ ζ, Mu ζ, _, h ζ hζ, ?_, ((h ζ hζ).weight 0 0).trans (by simp)⟩
  simp [Psi, Ptil, c, d.1.natDegree_eq_zero.1 (by simpa using d.2.1)]

/-- `reading_part` for the claim `(∑ y_j f_j)(χ) = z`: the prover sends `h`, and the verifier checks `h(χ) = z`. -/
theorem example_reading_part (y : Fin 211 × Fin 18 → F0) (χ z : F0) : ∃ Φ Mu,
    (∀ ζ ∈ Z0, Folding (monomials B0 18) ζ (fun j => C (y j)) (Φ ζ) (Mu ζ)) ∧
    SoundFF 413 3 (foldEnds (monomials B0 18) Z0 (fun h : degreeLT F0 23 => h.1.eval χ = z) (·.1) (fun _ => Φ) fun _ => Mu)
      (readPart (monomials B0 18) 23) (fun f => (PolyMultLevels.fold y f).eval χ = z)
      (foldRound (monomials B0 18) Z0 (.send _ .done) (1 / 2 ^ 123)) := by
  obtain ⟨Φ, Mu, -, h⟩ := example_folding y
  exact ⟨Φ, Mu, h, reading_part (y := fun _ => y) rfl (fun _ => h) (fun o => mem_degreeLT.1 o.2)
    (by rw [finrank_self]; exact err_Z0) fun f _ n o a e => n (e ▸ a)⟩

/-- `reading_modulus` for the claim `∑ y_j f_j(χ) = z`, read modulo the minimal polynomial of a generator `χ`. -/
theorem example_reading_modulus (y : Fin 211 × Fin 18 → F0) (χ : Z0) (z : F0) : ∃ Φ Mu,
    (∀ ζ ∈ Z0, Folding (monomials B0 18) ζ (fun j => C (y j)) (Φ ζ) (Mu ζ)) ∧
    SoundFF 413 3 (foldEnds (monomials B0 18) Z0 (fun h : degreeLT F0 23 => h.1.eval χ.1 = z) (·.1) (fun _ => Φ) fun _ => Mu)
      (readMod (monomials B0 18) (minpoly B0 χ.1))
      (fun f => ∑ j, y j * AdjoinRoot.lift (algebraMap B0 F0) χ.1 (minpoly.aeval B0 χ.1) (f j) = z)
      (foldRound (monomials B0 18) Z0 (.send _ .done) (1 / 2 ^ 123)) := by
  obtain ⟨Φ, Mu, -, h⟩ := example_folding y
  refine ⟨Φ, Mu, h, reading_modulus (H := 22) (e := 0) (y := fun _ j => C (y j)) (fun p hp hd => ?_) (fun _ => h)
    (fun o => PolyMultLevels.natDegree_le_pred (mem_degreeLT.1 o.2)) (fun _ _ => (natDegree_C _).le)
    (by rw [finrank_self]; exact err_Z0) fun f n o a e => n ?_⟩
  · exact rank_F0.ge.trans (Nat.le_of_dvd hp.natDegree_pos (fold_dvd (L := F0) (by simp) (mem_filter.1 χ.2).2 hp hd))
  · have := eval_eq_zero_of_dvd_of_eval_eq_zero e (x := χ.1) (by rw [eval_map_algebraMap, minpoly.aeval])
    rw [eval_sub, a, sub_eq_zero] at this
    simp only [this, eval_finsetSum, eval_mul, eval_C, eval_map]
    exact sum_congr rfl fun j _ => congrArg _ (AdjoinRoot.lift_mk _ _)
end ProjQuotientTest.Witness
#print axioms ProjQuotientTest.Witness.example_row
#print axioms ProjQuotientTest.Witness.example_row_long
#print axioms ProjQuotientTest.Witness.example_row_classes
#print axioms ProjQuotientTest.Witness.example_row_one_set
#print axioms ProjQuotientTest.Witness.example_row_refused
#print axioms ProjQuotientTest.Witness.example_defect
#print axioms ProjQuotientTest.Witness.example_reading_part
#print axioms ProjQuotientTest.Witness.example_reading_modulus
