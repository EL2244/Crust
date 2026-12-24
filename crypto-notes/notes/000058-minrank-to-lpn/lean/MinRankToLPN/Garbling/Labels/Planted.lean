import MinRankToLPN.Conventions.Estimation
import MinRankToLPN.Conventions.Mixing
import Shared.LinearAlgebra.Determinant
import Shared.Probability.Part

/-!
# Random bilinear equations with a planted solution (the proof of Lemma 9.6)

The Kipnis–Shamir forms of a MinRank instance vanish at a hidden point. Keep one more row than the rank `v`. With probability above 1/4
the last `v` rows of the left factor of the noise are independent, and then the forms are *uniform* among those that vanish at the point.
The estimation lemma lets us condition on this event.
-/

noncomputable section
namespace MinRankToLPN.Labels
open Complexity Cryptography PlainMinRank Conditioning Matrix

variable {J : Type} [Fintype J] {v m b n : ℕ}

/-- The coefficients of a function of two strings that is affine in each. -/
abbrev Form (v : ℕ) : Type := Option (Fin v) → Option (Fin v) → F2

/-- A string with the constant 1 in front. -/
def withOne (y : Str v) (i : Option (Fin v)) : F2 := i.elim 1 y

theorem dotProduct_withOne (e : Option (Fin v) → F2) (y : Str v) : e ⬝ᵥ withOne y = e none + (fun i => e (some i)) ⬝ᵥ y := by
  simp [dotProduct, withOne, Fintype.sum_option]

/-- The value of a form at `(y, s)`. -/
def value (y s : Str v) : Form v →ₗ[F2] F2 :=
  F2.linearMap (.mk' (fun Q => (fun i => Q i ⬝ᵥ withOne s) ⬝ᵥ withOne y) fun Q Q' => by
    simp only [Pi.add_apply, add_dotProduct]
    exact add_dotProduct _ _ _)

/-- Uniform forms that vanish at one uniform point. -/
def planted (v : ℕ) (J : Type) [Fintype J] : Law (J → Form v) :=
  (unif (Str v)).bind fun y => (unif (Str v)).bind fun s => (coset (LinearMap.ker (value y s)) 0).iid J

/-- The form of one column. Here `p` holds that column of the public matrices and of the right factor of the noise. -/
def columnForm (L : Option (Fin v) → Str v) (s : Str v) (p : (Option (Fin v) → Str v) × Str v) : Form v :=
  fun i k => k.elim (p.1 i ⬝ᵥ s + L i ⬝ᵥ p.2) (p.1 i)

/-- If the left factor consists of an invertible matrix and the combination `y` of its rows, then the form of a column is uniform among
those that vanish at `(y, s)`. -/
theorem law_columnForm {X : Mat v v} (hX : IsUnit X) (y s : Str v) :
    law (columnForm (fun i => i.elim (y ᵥ* X) X) s) = coset (LinearMap.ker (value y s)) 0 := by
  have image (e : Option (Fin v) → F2) : e ⬝ᵥ withOne y = 0 ↔ ∃ r, ∀ i, i.elim (y ᵥ* X) X ⬝ᵥ r = e i := by
    have key (r : Str v) : y ᵥ* X ⬝ᵥ r = X *ᵥ r ⬝ᵥ y := by rw [← dotProduct_mulVec, dotProduct_comm]
    rw [dotProduct_withOne]
    constructor
    · obtain ⟨r, hr⟩ := mulVec_surjective_iff_isUnit.2 hX fun i => e (some i)
      exact fun zero => ⟨r, Option.rec ((key r).trans (hr ▸ (CharTwo.add_eq_zero.1 zero).symm)) (congrFun hr)⟩
    · rintro ⟨r, hr⟩
      simp only [← hr, Option.elim, key]
      exact ZModModule.add_self _
  have vanishes (Q : Form v) : Q ∈ LinearMap.ker (value y s) ↔ (fun i => Q i ⬝ᵥ withOne s) ⬝ᵥ withOne y = 0 := LinearMap.mem_ker
  refine law_eq_coset _ (fun p p' => funext fun i => funext fun k => ?_) fun Q => ((vanishes Q).trans (image _)).trans ⟨?_, ?_⟩
  · cases k <;> simp [columnForm, add_dotProduct, dotProduct_add, add_add_add_comm]
  · rintro ⟨r, hr⟩
    refine ⟨(fun i k => Q i (some k), r), funext fun i => funext (Option.rec ?_ fun _ => rfl)⟩
    simp only [columnForm, hr, dotProduct_withOne, Option.elim_none]
    rw [← add_assoc, add_add_cancel_middle]
  · rintro ⟨p, rfl⟩
    exact ⟨p.2, fun i => ((dotProduct_withOne _ _).trans (add_add_cancel_middle _ _)).symm⟩

/-- The forms of Lemma 9.2, on the chosen rows and columns. They are a rearrangement of some entries of the instance. -/
def forms (row : Option (Fin v) ↪ Fin m) (col : J × Fin n ↪ Fin b) :
    (Fin v → Mat m b) × (Fin 1 → Mat m b) →+ (J → Fin n → Form v) :=
  .mk' (fun p j c i k => k.elim (p.2 0) p.1 (row i) (col (j, c))) fun _ _ => by funext j c i k; cases k <;> rfl

omit [Fintype J] in
theorem exists_entries {I : Type} (row : I ↪ Fin m) (col : J × Fin n ↪ Fin b) (f : J → Fin n → I → F2) :
    ∃ A : Mat m b, ∀ j c i, A (row i) (col (j, c)) = f j c i :=
  ⟨Function.extend row (fun i => Function.extend col (fun p => f p.1 p.2 i) 0) 0, fun j c i => by
    rw [row.injective.extend_apply, col.injective.extend_apply]⟩

omit [Fintype J] in
/-- So the forms of a uniform instance are uniform. -/
theorem forms_surjective (row : Option (Fin v) ↪ Fin m) (col : J × Fin n ↪ Fin b) : Function.Surjective (forms row col) := by
  intro Q
  choose A hA using fun k => exists_entries row col fun j c i => Q j c i k
  exact ⟨(fun k => A (some k), fun _ => A none), by funext j c i k; cases k <;> exact hA _ j c i⟩

/-- The chosen columns of the public matrices and of the right factor of the noise. -/
def columns (row : Option (Fin v) ↪ Fin m) (col : J × Fin n ↪ Fin b) (p : (Fin v → Mat m b) × (Fin 1 → Mat v b)) (j : J) (c : Fin n) :
    (Option (Fin v) → Str v) × Str v := (fun i k => p.1 k (row i) (col (j, c)), fun k => p.2 0 k (col (j, c)))

/-- They are independent and uniform. -/
theorem law_columns (row : Option (Fin v) ↪ Fin m) (col : J × Fin n ↪ Fin b) :
    law (columns row col) = ((unif _).iid (Fin n)).iid J := by
  have : Finite ((Option (Fin v) → Str v) × Str v) := inferInstance
  rw [← unif_fun, ← unif_fun]
  refine law_of_surjective (AddMonoidHom.mk' (columns row col) fun _ _ => rfl) fun p => ?_
  choose A hA using fun k => exists_entries row col fun j c i => (p j c).1 i k
  obtain ⟨R, hR⟩ := exists_entries (.refl _) col fun j c => (p j c).2
  exact ⟨(A, fun _ => R), by funext j c; exact Prod.ext (funext fun i => funext fun k => hA k j c i) (funext (hR j c))⟩

omit [Fintype J] in
theorem forms_instance (row : Option (Fin v) ↪ Fin m) (col : J × Fin n ↪ Fin b) (L : Mat m v) (s : Fin 1 → Str v)
    (p : (Fin v → Mat m b) × (Fin 1 → Mat v b)) : forms row col (p.1, fun i => codeword p.1 (s i) + L * p.2 i) =
      fun j c => columnForm (fun i => L (row i)) (s 0) (columns row col p j c) := by
  funext j c i k
  cases k with
  | some k => rfl
  | none =>
    change (∑ k, s 0 k • p.1 k) (row i) (col (j, c)) + (L * p.2 0) (row i) (col (j, c)) =
      ∑ k, p.1 k (row i) (col (j, c)) * s 0 k + ∑ k, L (row i) k * p.2 0 k (col (j, c))
    rw [Matrix.sum_apply, Matrix.mul_apply]
    exact congrArg (· + _) (Finset.sum_congr rfl fun k _ => mul_comm (s 0 k) _)

/-- The forms of a real instance are independent, given the left factor of the noise and the secret. -/
theorem law_forms (row : Option (Fin v) ↪ Fin m) (col : J × Fin n ↪ Fin b) :
    (supportLearning m b v v 1).map (forms row col) =
      (unif _).bind fun L => (unif _).bind fun s => ((law (columnForm L s)).iid (Fin n)).iid J := by
  have reorder : supportLearning m b v v 1 = (unif (Mat m v)).bind fun L => (unif (Fin 1 → Str v)).bind fun s =>
      law fun p : (Fin v → Mat m b) × (Fin 1 → Mat v b) => (p.1, fun i => codeword p.1 (s i) + L * p.2 i) := by
    unfold supportLearning
    same_law
  have independent (L : Option (Fin v) → Str v) (s : Str v) :
      (law fun p j c => columnForm L s (columns row col p j c)) = ((law (columnForm L s)).iid (Fin n)).iid J := by
    rw [← law_map (columns row col) fun z j c => columnForm L s (z j c), law_columns]
    simp only [law, Law.iid, Law.pi_map]
  rw [reorder, ← law_restrict (Ω := Str v) row.injective, ← law_apply (K := fun _ : Fin 1 => Str v) 0]
  simp only [Law.bind_map, law_bind, law_map, forms_instance, independent]
  rfl

/-- If MinRank is hard for two runs of the attacker, then planted forms look uniform. -/
theorem near_planted {𝒟 : Tests} {ε δ : ℝ} {q : ℕ} (hard : (twice 𝒟).Near ε (supportLearning m b v v 1) (unif _)) (rows : v < m)
    (cols : Fintype.card J * (q + 2) ≤ b) (hδ : 0 ≤ δ) (bound : 12 * (ε + Fintype.card J / 2 ^ q) ≤ δ ^ 2) :
    𝒟.Near (Fintype.card J / 2 ^ q + δ) (planted v J) (unif _) := by
  obtain ⟨row⟩ := Function.Embedding.nonempty_of_card_le (α := Option (Fin v)) (β := Fin m) (by simp; omega)
  obtain ⟨col⟩ := Function.Embedding.nonempty_of_card_le (α := J × Fin (q + 2)) (β := Fin b) (by simpa using cols)
  -- Take `q + 2` columns for each form that we want, and combine them at random.
  have near := (hard.map _ ((AffineIn.refl _).additive _ (map_add (forms row col)))).congr (law_forms row col)
    (law_of_surjective _ (forms_surjective row col))
  refine estimation (I := Unit) (R := fun _ => Law.pure) (n := 1 * 4) (mix_twice (K := F2) near)
    (fun _ => ⟨.of_coins (.pure ()) (fun x _ => x) fun _ => .refl _, rfl⟩) ?_ (by norm_num) hδ (by simp; linarith)
  -- Condition on the last `v` rows `X` of the left factor being independent.
  have split : (law fun (p : Mat v v × Str v) (i : Option (Fin v)) => i.elim p.2 p.1) = unif _ :=
    law_of_surjective (AddMonoidHom.mk' (fun (p : Mat v v × Str v) (i : Option (Fin v)) => i.elim p.2 p.1)
      fun _ _ => by funext i; cases i <;> rfl) fun L => ⟨(fun i => L (some i), L none), by funext i; cases i <;> rfl⟩
  rw [← split, law_prod, Law.bind_bind]
  refine Hits.bind (good := IsUnit) (by norm_num) zero_le_one (by linarith [quarter_lt_pr_isUnit (n := Fin v) (K := F2)])
    fun X hX => .self ⟨.pure (), ?_⟩
  -- The first row of the left factor is a uniform combination `y` of the others.
  rw [← law_comp (law_of_surjective (AddMonoidHom.mk' (· ᵥ* X) (add_vecMul X)) (vecMul_surjective_iff_isUnit.2 hX))]
  simp only [Law.pure_bind, Law.bind_pure, law_bind, Law.bind_bind, AddMonoidHom.mk'_apply, law_columnForm hX]
  refine Close.bind _ fun y => Close.bind _ fun s => ?_
  simpa using mix_cosets (q := q) (fun _ : J => LinearMap.ker (value y s)) fun _ _ => 0

end MinRankToLPN.Labels
