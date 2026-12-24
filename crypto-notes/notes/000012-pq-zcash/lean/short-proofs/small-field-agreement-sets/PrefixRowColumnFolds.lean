import FullLevelSoundness
/-! The main statement: Π₀ is any prefix, then the row folds, then the column folds. -/
open Polynomial Finset Module PolyMultLevels
open scoped Classical NNReal
namespace ShortAgreementSets
variable {K F Pos O Y R St Wit Msg : Type} [Field K] [Field F] [Algebra K F] [Algebra (ZMod 2) K] [Fintype K]
  [Fintype F] [CharP F 2] [Fintype Pos] [Fintype R] {Dom : Finset K}

/-- n rounds of a message and a uniform challenge in F, each with label ε -/
noncomputable def rounds (ε : ℝ≥0) : (n : ℕ) → ((Fin n → Msg × F) → O) → Proto O
  | 0, k => .done (k ![])
  | n + 1, k => .send Msg fun m => .coin ε (univ : Finset F) fun ξ =>
    rounds ε n fun t => k (Fin.cons (m, ξ.1) t)

/-- eq(θ; b) in characteristic 2 -/
def eq2 {n : ℕ} (t : Fin n → Msg × F) (b : Fin n → Bool) : F := ∏ j, bif b j then (t j).2 else 1 + (t j).2

lemma folds_rounds (ε : ℝ≥0) (a n : ℕ) (y : O → R → F) (c : R → F) (b : R → Fin n → Bool)
    (k : (Fin n → Msg × F) → O) (h : ∀ t i, y (k t) i = c i * eq2 t (b i)) : Folds a y (rounds ε n k)
      (rounds (ε + a / Fintype.card F) n k) n fun i => .C (c i) * eqP F (b i) := by
  rw [show (a / Fintype.card F : ℝ≥0) = a * (1 : ℕ) / #(univ : Finset F) by simp]
  induction n generalizing c with
  | zero => simpa [eqP, eq2, rounds, h] using Folds.done (a := a) (y := y) (k ![])
  | succ n ih =>
    refine .send fun m => .fold 1 (fun i => (MvPolynomial.degreeOf_C_mul_le _ _ _).trans
      ((MvPolynomial.degreeOf_prod_le _ _ _).trans ((sum_le_sum (g := fun j => if 0 = j then 1 else 0)
        fun j _ => ?_).trans (by simp)))) fun ξ => ?_
    · rw [← MvPolynomial.degreeOf_X (R := F)]
      split_ifs
      · rfl
      · exact (MvPolynomial.degreeOf_sub_le _ _ _).trans (by simp)
    · convert ih (fun i => c i * if b i 0 then ξ.1 else 1 - ξ.1) (fun i => Fin.tail (b i)) _ fun t i => ?_
        using 2 with i
      · cases e : b i 0 <;> simp [eqP, Fin.prod_univ_succ, e, Fin.tail, apply_ite, mul_assoc] <;>
          exact Or.inl (Or.inl rfl)
      · cases e : b i 0 <;> simp [h, eq2, Fin.prod_univ_succ, e, Fin.tail, mul_assoc, CharTwo.sub_eq_add]

omit [Fintype F] [CharP F 2] [Fintype R] in
lemma folds_pre {a n : ℕ} {y : O → R → F} {f f' : Y → Proto O} {v} (h : ∀ x, Folds a y (f x) (f' x) n v)
    (pre : Proto Y) : Folds a y (pre.bind f) (pre.bind f') n v := by
  induction pre with
  | done x => exact h x
  | send _ _ ih => exact .send ih
  | coin _ _ _ ih => exact .other ih

variable (Λ : Level K F Pos Dom) {n₁ : ℕ}
/-- Π₀: the prefix (the points of the level below), n₁ row folds with label εr, l column folds with εc -/
noncomputable def pi0 (Msg : Type) (n₁ : ℕ) (pre : Proto Y) (εr εc : ℝ≥0) :
    Proto ((Y × (Fin n₁ → Msg × F)) × (Fin Λ.l → Msg × F)) :=
  seq (pre.bind fun x => rounds εr n₁ fun t => (x, t)) fun _ => rounds εc Λ.l id

/-- its claim: y'_i = v_j eq(θ; b) for i = (b, j), the column challenges, any set 𝒞 -/
noncomputable def claim (e : Fin Λ.w × Unit ≃ (Fin n₁ → Bool) × Fin 3) (v : Basis (Fin 3) K F)
    (err : (Y × (Fin n₁ → Msg × F)) × (Fin Λ.l → Msg × F) → F[X] → F)
    (o : (Y × (Fin n₁ → Msg × F)) × (Fin Λ.l → Msg × F)) : Claim F Λ.w Λ.l :=
  ⟨fun i => v (e (i, ())).2 * eq2 o.1.2 (e (i, ())).1, fun j => (o.2 j).2, err o⟩

variable (e : Fin Λ.w × Unit ≃ (Fin n₁ → Bool) × Fin 3) (v : Basis (Fin 3) K F) {past : Proto St}
  {pre : St → Proto Y} {ε : ℝ≥0} {err : St → (Y × (Fin n₁ → Msg × F)) × (Fin Λ.l → Msg × F) → F[X] → F}
  {ext : St → Table K (Fin Λ.w × (Fin Λ.l → Bool)) Λ.H → Option Wit} {Rel : St → Wit → Prop}
  (hc : (Λ.inClear past (fun a => pi0 Λ Msg n₁ (pre a) ε ε) (fun a => claim Λ e v (err a)) ext).Knowledge Rel)
  {later : St → Λ.View _ → Proto Prop}
  (hl : ∀ a p, p.Short → ¬ p.merged (claim Λ e v (err a) p.o) → (later a p).RBR Not) (Off : Set (Dom → K))
  (A : Solver (2 ^ Λ.l * Λ.H) Λ.r Dom (Fin Λ.w) Unit) (pr : Projection K Λ.H) (hK : Fintype.card K = 2 ^ 64)
include hc hl hK

/-- **Shape with 34816 points.** If the scheme with the array in clear is knowledge sound, so is the full scheme, with
seed 2^-137, rows + 325/|F|, columns + 2^52/|F|, ζ 2^-148, points 2^-118 (18 grinding bits). -/
theorem folds_small_shape (hn : #Dom = 34816) (hm : ∀ q, #(Λ.str q) = 2048)
    (h : (Λ.b, Λ.w, Λ.l, Λ.H, Λ.r, Λ.t) = (64, 24, 3, 25, 37, 17)) :
    (concreteLevel' Λ past (fun a => pi0 Λ Msg n₁ (pre a) (ε + (325 : ℕ) / Fintype.card F)
      (ε + (2 ^ 52 : ℕ) / Fintype.card F)) (fun a => claim Λ e v (err a)) ext Off
      (1 / 2 ^ 137) (1 / 2 ^ 148) (1 / 2 ^ 118) later A pr 326).Knowledge Rel := by
  obtain ⟨c, hc'⟩ : ∃ c : ℕ, c = 2 ^ 52 := ⟨_, rfl⟩
  obtain ⟨As, hA⟩ : ∃ As : ℕ, As = 326 := ⟨_, rfl⟩
  rw [← hc', show 325 = As - 1 by omega, ← hA]
  have r1 := fun a => folds_pre (fun x => folds_rounds ε (As - 1) n₁
    (fun (o : Y × (Fin n₁ → Msg × F)) (i : Fin Λ.w × Unit) => v (e (i.1, ())).2 * eq2 o.2 (e (i.1, ())).1)
    (fun i => v (e i).2) (fun i => (e i).1) (fun t => (x, t)) fun _ _ => rfl) (pre a)
  have r2 := folds_rounds (Msg := Msg) (F := F) ε c Λ.l eq2 1 (fun u => u) id (by simp)
  simp only [Pi.one_apply, map_one, one_mul] at r2
  exact sharp_setSmall Λ (by simpa using finrank_eq_card_basis v) (θ := fun _ o j => (o j).2) (err := err)
    (π₁ := fun a => (pre a).bind fun x => rounds ε n₁ fun t => (x, t)) (π₂ := fun _ _ => rounds ε Λ.l id)
    (y := fun _ o i => v (e (i, ())).2 * eq2 o.2 (e (i, ())).1) hc hl Off A pr e v r1 (fun _ _ => r2)
    hK hn hm (by simp only [Prod.mk.injEq] at h ⊢; simp only [h, hA, hc', and_self])

/-- **Shape with 131072 points.** Seed 2^-137, rows + 766/|F|, columns + 2^51/|F|, ζ 2^-141, points 2^-122 (14 bits). -/
theorem folds_large_shape (hn : #Dom = 131072) (hm : ∀ q, #(Λ.str q) = 8192)
    (h : (Λ.b, Λ.w, Λ.l, Λ.H, Λ.r, Λ.t) = (64, 48, 4, 28, 92, 16)) :
    (concreteLevel' Λ past (fun a => pi0 Λ Msg n₁ (pre a) (ε + (766 : ℕ) / Fintype.card F)
      (ε + (2 ^ 51 : ℕ) / Fintype.card F)) (fun a => claim Λ e v (err a)) ext Off
      (1 / 2 ^ 137) (1 / 2 ^ 141) (1 / 2 ^ 122) later A pr 767).Knowledge Rel := by
  obtain ⟨c, hc'⟩ : ∃ c : ℕ, c = 2 ^ 51 := ⟨_, rfl⟩
  obtain ⟨As, hA⟩ : ∃ As : ℕ, As = 767 := ⟨_, rfl⟩
  rw [← hc', show 766 = As - 1 by omega, ← hA]
  have r1 := fun a => folds_pre (fun x => folds_rounds ε (As - 1) n₁
    (fun (o : Y × (Fin n₁ → Msg × F)) (i : Fin Λ.w × Unit) => v (e (i.1, ())).2 * eq2 o.2 (e (i.1, ())).1)
    (fun i => v (e i).2) (fun i => (e i).1) (fun t => (x, t)) fun _ _ => rfl) (pre a)
  have r2 := folds_rounds (Msg := Msg) (F := F) ε c Λ.l eq2 1 (fun u => u) id (by simp)
  simp only [Pi.one_apply, map_one, one_mul] at r2
  exact sharp_setLarge Λ (by simpa using finrank_eq_card_basis v) (θ := fun _ o j => (o j).2) (err := err)
    (π₁ := fun a => (pre a).bind fun x => rounds ε n₁ fun t => (x, t)) (π₂ := fun _ _ => rounds ε Λ.l id)
    (y := fun _ o i => v (e (i, ())).2 * eq2 o.2 (e (i, ())).1) hc hl Off A pr e v r1 (fun _ _ => r2)
    hK hn hm (by simp only [Prod.mk.injEq] at h ⊢; simp only [h, hA, hc', and_self])
#print axioms folds_small_shape
#print axioms folds_large_shape
end ShortAgreementSets
