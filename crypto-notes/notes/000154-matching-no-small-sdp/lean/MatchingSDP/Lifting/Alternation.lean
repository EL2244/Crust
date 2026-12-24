import MatchingSDP.Lifting.SquareRoots

/-!
# Averages and roots in turn (Section 5.6, Steps 1 and 2)

This is the key to the proof. A psd matrix depends on many tables, and each table hides a few bits at a place that only
a key reveals. We average over one table, which gives a psd matrix for each value of its bits. These matrices are close,
so square roots merge them into one psd matrix that is not much larger. The new matrix depends on the other tables but
not on their keys. We are therefore in the original situation with one table fewer.
-/

noncomputable section

namespace MatchingSDP

open Finset Matrix

/-- A way to hide `d` bits in a random table, given a key. -/
structure Gadget (Key Table : Type) (d : ℕ) where
  /-- The paper's `Q_φ(s)`: the distribution of the table when the key is `φ` and the bits are `s`. -/
  encode : Key → Bits d → Law Table
  /-- The paper's `ν`: the distribution under which we measure the size of a function of the table. -/
  reference : Law Table

variable {Key Table : Type} [Finite Key] [Nonempty Key] {d : ℕ} {α γ Λ ρ : ℝ}

/-- For a random key, the average of *any* function `F` of the table is of moderate size, and it hardly changes with the
hidden bits. More decoys make `γ` smaller and leave `α` as it is. -/
structure Gadget.Hides (g : Gadget Key Table d) (α γ : ℝ) : Prop where
  size : ∀ F, ((unif Key).ex fun φ => (g.encode φ ⊥).ex F ^ 2) ≤ α * g.reference.ex fun x => F x ^ 2
  change : ∀ s F, ((unif Key).ex fun φ => ((g.encode φ s).ex F - (g.encode φ ⊥).ex F) ^ 2) ≤
    γ * g.reference.ex fun x => F x ^ 2

/-- The factor by which a round can raise the norm. A small `γ` compensates for `Λ`, however large that is. -/
def roundCost (d : ℕ) (α γ Λ : ℝ) : ℝ := √α + (2 ^ d - 1) * (Λ ^ 2 * √γ)

theorem roundCost_nonneg : 0 ≤ roundCost d α γ Λ :=
  add_nonneg (Real.sqrt_nonneg α) (mul_nonneg (sub_nonneg.2 (one_le_pow₀ one_le_two)) (by positivity))

theorem sq_mul_sqrt_le_half (h : 4 * Λ ^ 4 * γ ≤ 1) : Λ ^ 2 * √γ ≤ 1 / 2 := by
  rw [← Real.sqrt_sq (sq_nonneg Λ), ← Real.sqrt_mul (sq_nonneg _)]
  exact Real.sqrt_le_iff.2 ⟨by norm_num, by linarith⟩

/-- A bound on the mean square of each entry is a bound on the Frobenius norm. -/
theorem rms_norm_le {X Y m : Type} [Fintype m] {μ : Law X} {ν : Law Y} {A : X → Matrix m m ℝ} {B : Y → Matrix m m ℝ}
    (h : ∀ i j, (μ.ex fun x => A x i j ^ 2) ≤ α * ν.ex fun y => B y i j ^ 2) :
    rms μ (‖A ·‖_F) ≤ √α * rms ν (‖B ·‖_F) := by
  rw [rms, rms, ← Real.sqrt_mul' _ (ν.ex_nonneg _ fun _ => sq_nonneg _)]
  simp only [frobeniusNorm_sq_real, Law.ex_sum, mul_sum]
  exact Real.sqrt_le_sqrt (sum_le_sum fun i _ => sum_le_sum fun j _ => h i j)

/-- **One round.** Average over one table, and merge the averages. -/
theorem Gadget.Hides.round {g : Gadget Key Table d} (hides : g.Hides α γ) (hΛ : Λ ≠ 0) (hρ : roundCost d α γ Λ ≤ ρ)
    {m : Type} [Fintype m] (A : Table → Matrix m m ℝ) (psd : ∀ x, (A x).PosSemidef) :
    ∃ W : Key → Matrix (Bits d × m) (Bits d × m) ℝ, (∀ φ, (W φ).PosSemidef) ∧
      (∀ φ s, average (g.encode φ s) A = compress (weight Λ s) (W φ)) ∧
      ((unif Key).ex fun φ => ‖W φ‖_F ^ 2) ≤ ρ ^ 2 * g.reference.ex fun x => ‖A x‖_F ^ 2 := by
  let F (φ : Key) (s : Bits d) := average (g.encode φ s) A
  choose W psdW merged norm using fun φ => exists_merge hΛ (F φ) fun _ => posSemidef_average psd
  refine ⟨W, psdW, merged, ?_⟩
  rw [← rms_sq, ← rms_sq, ← mul_pow]
  refine pow_le_pow_left₀ (rms_nonneg _) ?_ 2
  set β := rms g.reference (‖A ·‖_F)
  calc rms (unif Key) (‖W ·‖_F)
      ≤ rms (unif Key) fun φ => ‖F φ ⊥‖_F + Λ ^ 2 * ∑ s ∈ univ.erase ⊥, ‖F φ s - F φ ⊥‖_F :=
        rms_mono (fun _ => frobeniusNorm_nonneg _) norm
    _ ≤ rms (unif Key) (‖F · ⊥‖_F) + Λ ^ 2 * ∑ s ∈ univ.erase ⊥, rms (unif Key) fun φ => ‖F φ s - F φ ⊥‖_F := by
        refine (rms_add_le _ _).trans (add_le_add le_rfl ?_)
        rw [rms_const_mul (sq_nonneg Λ)]
        exact mul_le_mul_of_nonneg_left (rms_sum_le ..) (sq_nonneg Λ)
    _ ≤ √α * β + Λ ^ 2 * ∑ _s ∈ univ.erase (⊥ : Bits d), √γ * β := by
        gcongr with s
        exacts [rms_norm_le fun _ _ => hides.size _, rms_norm_le fun _ _ => hides.change s _]
    _ = roundCost d α γ Λ * β := by
        rw [sum_erase_eq_sub (mem_univ _)]
        simp [roundCost]
        ring
    _ ≤ ρ * β := mul_le_mul_of_nonneg_right hρ (rms_nonneg _)

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The tensor product of the vectors `weight Λ (s u)`. -/
def weights (Λ : ℝ) (s σ : V → Bits d) : ℝ := ∏ u, weight Λ (s u) (σ u)

theorem compress_weights_succ {v : ℕ} {m : Type} (s : Fin (v + 1) → Bits d)
    (W : Matrix ((Fin v → Bits d) × Bits d × m) ((Fin v → Bits d) × Bits d × m) ℝ) :
    compress (weight Λ (s 0)) (compress (weights Λ (Fin.tail s)) W) =
      compress (weights Λ s) (.of fun a b => W (Fin.tail a.1, a.1 0, a.2) (Fin.tail b.1, b.1 0, b.2)) := by
  have sum_cons (f : (Fin (v + 1) → Bits d) → ℝ) : ∑ σ, f σ = ∑ t, ∑ σ, f (Fin.cons t σ) :=
    ((Fin.consEquiv fun _ => Bits d).sum_comp f).symm.trans (Fintype.sum_prod_type _)
  ext
  simp only [compress, of_apply, sum_cons, mul_sum, Fin.cons_zero, Fin.tail_cons]
  refine sum_congr rfl fun t _ => sum_comm.trans ?_
  simp only [weights, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, Fin.tail]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

/-- All the tables are gone. For each tuple `φ` of keys, the averages of `A` are read off from one psd matrix `W φ`, in
which the hidden bits appear only as weights. Its norm exceeds that of `A` by at most a factor `ρ` for each table. -/
structure Merged (g : V → Gadget Key Table d) (Λ ρ : ℝ) {m : Type} [Fintype m] (A : (V → Table) → Matrix m m ℝ)
    (W : (V → Key) → Matrix ((V → Bits d) × m) ((V → Bits d) × m) ℝ) : Prop where
  psd : ∀ φ, (W φ).PosSemidef
  average_eq : ∀ φ s, average (.pi fun u => (g u).encode (φ u) (s u)) A = compress (weights Λ s) (W φ)
  norm_le : (((unif Key).iid V).ex fun φ => ‖W φ‖_F ^ 2) ≤
    (ρ ^ 2) ^ Fintype.card V * (Law.pi fun u => (g u).reference).ex fun x => ‖A x‖_F ^ 2

/-- An average over independent samples, with the first sample innermost. -/
theorem ex_pi_cons {X : Type} {v : ℕ} (μ : Fin (v + 1) → Law X) (f : (Fin (v + 1) → X) → ℝ) :
    (Law.pi μ).ex f = (Law.pi fun u : Fin v => μ u.succ).ex fun x => (μ 0).ex fun x₀ => f (Fin.cons x₀ x) := by
  rw [Law.pi_finCons, Law.ex_comm]
  rfl

/-- **The rounds, one after another.** -/
theorem exists_merged_fin (hΛ : Λ ≠ 0) (hρ : roundCost d α γ Λ ≤ ρ) {v : ℕ} (g : Fin v → Gadget Key Table d)
    (hides : ∀ u, (g u).Hides α γ) {m : Type} [Fintype m] (A : (Fin v → Table) → Matrix m m ℝ)
    (psd : ∀ x, (A x).PosSemidef) : ∃ W, Merged g Λ ρ A W := by
  induction v generalizing m with
  | zero =>
    let e := Equiv.uniqueProd m (Fin 0 → Bits d)
    refine ⟨fun _ => (A Fin.elim0).submatrix e e, fun _ => (psd _).submatrix e, fun φ s => ?_, ?_⟩
    · ext
      simp [Law.pi_of_isEmpty _ (Fin.elim0 : Fin 0 → Table), compress, weights, e]
    · simp [Law.pi_of_isEmpty _ (Fin.elim0 : Fin 0 → Table), frobeniusNorm_submatrix_equiv]
  | succ v ih =>
    -- One round on the first table, for each value `x` of the others.
    choose A' psd' first norm using fun x => (hides 0).round hΛ hρ (fun x₀ => A (Fin.cons x₀ x)) fun _ => psd _
    -- The result `A' x φ₀` does not depend on the other keys, so the remaining rounds apply to it.
    choose W rest using fun φ₀ => ih (fun u => g u.succ) (fun _ => hides _) (A' · φ₀) (psd' · φ₀)
    let e : (Fin (v + 1) → Bits d) × m ≃ (Fin v → Bits d) × Bits d × m :=
      ⟨fun a => (Fin.tail a.1, a.1 0, a.2), fun a => (Fin.cons a.2.1 a.1, a.2.2), fun _ => by simp, fun _ => by simp⟩
    refine ⟨fun φ => (W (φ 0) (Fin.tail φ)).submatrix e e, fun _ => ((rest _).psd _).submatrix e, fun φ s => ?_, ?_⟩
    · let others := Law.pi fun u : Fin v => (g u.succ).encode (Fin.tail φ u) (Fin.tail s u)
      calc _ = average others fun x => compress (weight Λ (s 0)) (A' x (φ 0)) := by
            simp only [← first]
            exact Matrix.ext fun _ _ => ex_pi_cons ..
        _ = compress (weight Λ (s 0)) (average others (A' · (φ 0))) := by
            ext
            simp only [average_apply, compress, of_apply, Law.ex_sum, Law.ex_const_mul]
        _ = compress (weight Λ (s 0)) (compress (weights Λ (Fin.tail s)) (W (φ 0) (Fin.tail φ))) := by
            rw [(rest _).average_eq]
        _ = _ := compress_weights_succ ..
    · rw [ex_pi_cons, ex_pi_cons, Law.ex_comm]
      simp only [frobeniusNorm_submatrix_equiv, Fin.cons_zero, Fin.tail_cons]
      refine (Law.ex_mono _ fun φ₀ => (rest φ₀).norm_le).trans ?_
      rw [Law.ex_const_mul, Law.ex_comm, Fintype.card_fin, Fintype.card_fin, pow_succ _ v, mul_assoc,
        ← Law.ex_const_mul _ (ρ ^ 2)]
      exact mul_le_mul_of_nonneg_left (Law.ex_mono _ norm) (by positivity)

/-- The same for any finite set of tables, which we first number. -/
theorem exists_merged (hΛ : Λ ≠ 0) (hρ : roundCost d α γ Λ ≤ ρ) (g : V → Gadget Key Table d)
    (hides : ∀ u, (g u).Hides α γ) {m : Type} [Fintype m] (A : (V → Table) → Matrix m m ℝ)
    (psd : ∀ x, (A x).PosSemidef) : ∃ W, Merged g Λ ρ A W := by
  let node := (Fintype.equivFin V).symm
  obtain ⟨W, hW⟩ := exists_merged_fin hΛ hρ (g ∘ node) (fun _ => hides _) (fun x => A (x ∘ node.symm)) fun _ => psd _
  let numbered : (V → Bits d) ≃ (Fin (Fintype.card V) → Bits d) := node.symm.arrowCongr (.refl _)
  let e := numbered.prodCongr (.refl m)
  have renumber {X : Type} (μ : V → Law X) (f : (V → X) → ℝ) :
      (Law.pi μ).ex f = (Law.pi fun i => μ (node i)).ex fun x => f (x ∘ node.symm) := by
    simp [← Law.pi_map_comp μ node.injective, Function.comp_def]
  refine ⟨fun φ => (W (φ ∘ node)).submatrix e e, fun _ => (hW.psd _).submatrix e, fun φ s => ?_, ?_⟩
  · refine Eq.trans (Matrix.ext fun _ _ => renumber ..) ((hW.average_eq (φ ∘ node) (s ∘ node)).trans ?_)
    have same (σ) : weights Λ (s ∘ node) (numbered σ) = weights Λ s σ := node.prod_comp fun u => weight Λ (s u) (σ u)
    ext
    simp [compress, ← numbered.sum_comp, same, e]
  · rw [renumber, renumber]
    simpa [frobeniusNorm_submatrix_equiv, Function.comp_def] using hW.norm_le

end MatchingSDP
