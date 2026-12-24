import BeyondAlekhnovich.Conventions.Sums

/-!
# Products, and uniform border noise

Uniform border noise with arms `u` and `v` is a sum of `u + v` independent families with a border of width one. So the
arms add when independent noises are added.
-/

noncomputable section
namespace BeyondAlekhnovich
open Complexity Cryptography Filter Shared

section
variable {J R C U W : Type} [Fintype U] [Fintype W]

/-- The **product** `P Q` of Section 6, whose member `j` is `P₁ Q₁ⱼ + Q₂ⱼ P₂`. It is bilinear (Lemma 9.4(c)). -/
def borderProduct :
    Matrix R U F2 × Matrix W C F2 →ₗ[F2] (J → Matrix U C F2) × (J → Matrix R W F2) →ₗ[F2] J → Matrix R C F2 :=
  F2.linearMap <| .mk' (fun P => F2.linearMap <| .mk' (fun Q j => P.1 * Q.1 j + Q.2 j * P.2) fun Q Q' => funext fun j =>
      show P.1 * (Q.1 j + Q'.1 j) + (Q.2 j + Q'.2 j) * P.2 = P.1 * Q.1 j + Q.2 j * P.2 + (P.1 * Q'.1 j + Q'.2 j * P.2) by
        rw [Matrix.mul_add, Matrix.add_mul, add_add_add_comm])
    fun P P' => LinearMap.ext fun Q => funext fun j =>
      show (P.1 + P'.1) * Q.1 j + Q.2 j * (P.2 + P'.2) = P.1 * Q.1 j + Q.2 j * P.2 + (P'.1 * Q.1 j + Q.2 j * P'.2) by
        rw [Matrix.mul_add, Matrix.add_mul, add_add_add_comm]

@[simp] theorem borderProduct_apply (P : Matrix R U F2 × Matrix W C F2) (Q : (J → Matrix U C F2) × (J → Matrix R W F2))
    (j : J) : borderProduct P Q j = P.1 * Q.1 j + Q.2 j * P.2 := rfl

end

/-- The factors of a product that are common to all members. -/
abbrev Arms (N u v : ℕ) : Type := Matrix (Fin N) (Fin u) F2 × Matrix (Fin v) (Fin N) F2

/-- The other factors, which fill the border. -/
abbrev Filling (J N u v : ℕ) : Type := (Fin J → Matrix (Fin u) (Fin N) F2) × (Fin J → Matrix (Fin N) (Fin v) F2)

variable (J N u v : ℕ)

theorem uniformBorder_eq_bind :
    uniformBorder J N u v = (unif (Arms N u v)).bind fun P => law fun Q : Filling J N u v => borderProduct P Q :=
  Law.ext' fun φ => by simp only [Law.ex_bind, ex_law, ex_unif_pair]; rfl

theorem uniformBorder_eq_law :
    uniformBorder J N u v = law fun p : Arms N u v × Filling J N u v => borderProduct p.1 p.2 := by
  rw [uniformBorder_eq_bind, law_prod]

theorem smul_law_eq {Ω V : Type} [Finite Ω] [Nonempty Ω] [AddCommGroup V] (k : ℕ) (X : Ω → V) :
    k • law X = law fun ω : Fin k → Ω => ∑ i, X (ω i) := by
  simpa only [Fintype.card_fin, Law.iid, ← law_pi_eq_pi, law_map] using card_smul_law (Fin k) (law X)

/-- Uniform noise whose border is a single row, in some basis. -/
def oneRow : Law (Fin J → Mat N) := law fun (p : Str N × (Fin J → Str N)) j => Matrix.of fun r c => p.1 r * p.2 j c

/-- Uniform noise whose border is a single column, in some basis. -/
def oneColumn : Law (Fin J → Mat N) := law fun (p : Str N × (Fin J → Str N)) j => Matrix.of fun r c => p.2 j r * p.1 c

theorem uniformBorder_eq_smul : uniformBorder J N u v = u • oneRow J N + v • oneColumn J N := by
  let rows : Matrix (Fin N) (Fin u) F2 × (Fin J → Matrix (Fin u) (Fin N) F2) ≃ (Fin u → Str N × (Fin J → Str N)) :=
    ⟨fun p i => (fun r => p.1 r i, fun j => p.2 j i), fun ω => (.of fun r i => (ω i).1 r, fun j => .of fun i => (ω i).2 j),
      fun _ => rfl, fun _ => rfl⟩
  let columns : Matrix (Fin v) (Fin N) F2 × (Fin J → Matrix (Fin N) (Fin v) F2) ≃ (Fin v → Str N × (Fin J → Str N)) :=
    ⟨fun p i => (p.1 i, fun j r => p.2 j r i), fun ω => (.of fun i => (ω i).1, fun j => .of fun r i => (ω i).2 j r),
      fun _ => rfl, fun _ => rfl⟩
  have first : u • oneRow J N =
      law fun (p : Matrix (Fin N) (Fin u) F2 × (Fin J → Matrix (Fin u) (Fin N) F2)) j => p.1 * p.2 j := by
    rw [oneRow, smul_law_eq, ← law_equiv rows]
    exact law_congr fun p => funext fun j => Matrix.ext fun r c => by rw [Finset.sum_apply, Matrix.sum_apply]; rfl
  have second : v • oneColumn J N =
      law fun (p : Matrix (Fin v) (Fin N) F2 × (Fin J → Matrix (Fin N) (Fin v) F2)) j => p.2 j * p.1 := by
    rw [oneColumn, smul_law_eq, ← law_equiv columns]
    exact law_congr fun p => funext fun j => Matrix.ext fun r c => by rw [Finset.sum_apply, Matrix.sum_apply]; rfl
  refine Law.ext' fun φ => ?_
  simp only [first, second, uniformBorder_eq_bind, ex_add_law, Law.ex_bind, ex_law, ex_unif_pair]
  exact Law.ex_congr _ fun _ => Law.ex_comm ..

/-- The arms of independent noises add. -/
theorem uniformBorder_add (u' v' : ℕ) :
    uniformBorder J N u v + uniformBorder J N u' v' = uniformBorder J N (u + u') (v + v') := by
  simp only [uniformBorder_eq_smul, add_nsmul]
  exact add_add_add_comm ..

variable {J} in
/-- Members may be omitted. -/
theorem uniformBorder_map_comp {J' : ℕ} {f : Fin J' → Fin J} (hf : f.Injective) :
    ((uniformBorder J N u v).map fun E j => E (f j)) = uniformBorder J' N u v := by
  have fewer (M : Type) [Finite M] [Nonempty M] : (law fun (Q : Fin J → M) j => Q (f j)) = unif (Fin J' → M) := by
    rw [← unif_map, unif_fun, unif_fun]
    exact Law.pi_map_comp _ hf
  have both : (law fun Q : Filling J N u v => (fun j => Q.1 (f j), fun j => Q.2 (f j))) = unif (Filling J' N u v) := by
    rw [← unif_prod_unif, ← fewer, ← fewer, ← law_pair]
  rw [uniformBorder_eq_bind, uniformBorder_eq_bind, Law.bind_map]
  exact Law.bind_congr _ fun P => law_comp both fun Q => borderProduct P Q

end BeyondAlekhnovich
