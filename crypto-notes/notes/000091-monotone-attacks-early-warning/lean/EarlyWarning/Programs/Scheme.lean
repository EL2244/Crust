import EarlyWarning.Correctness.Messages
import EarlyWarning.Programs.Calculus

/-! # The time to sample an error vector, and to compute a syndrome and a codeword -/

noncomputable section
namespace EarlyWarning
open Matrix

variable {ops : Set (ℕ → ℕ → ℕ)} {α : Type} [Words α]

/-- An error is drawn as two words, and added by comparing its position with every position. -/
theorem samples_addError :
    Samples ops (fun e : ErrorVector => (unif Error).map fun a => (Pi.single a.1 a.2 + e : ErrorVector)) (2 ^ 21 + 4) := by
  obtain ⟨position⟩ : Nonempty (Fin (2 ^ 16) ≃ Position) := ⟨(Fintype.equivFinOfCardEq card_position).symm⟩
  have add := Computes.pi (α := ErrorVector × Fin (2 ^ 16) × 𝔽) fun i : Position =>
    (((Computes.wiring fun _ => position.symm i).decideEq (.wiring fun x => x.2.1)).ite (.wiring fun x => x.2.2)
      (.wiring fun _ => 0)).add (.wiring fun x => x.1 i)
  refine (((Samples.unif (Fin (2 ^ 16) × 𝔽)).map
    (g := fun (e : ErrorVector) a i => (if position.symm i = a.1 then a.2 else 0) + e i) add).mono ?_).congr fun e => ?_
  · rw [card_position]
    norm_num
  · rw [unif_map, unif_map, ← law_equiv (position.prodCongr (.refl 𝔽))]
    exact law_congr fun a => funext fun i => by simp [Pi.single_apply, Equiv.symm_apply_eq]

theorem samples_χ {v : ℕ} (hv : v ≤ t) : Samples ops (fun _ : α => χ v) (0.76 * 2 ^ 30) := by
  have (v : ℕ) : Samples ops (fun _ : α => χ v) (v * (2 ^ 21 + 4)) := by
    induction v with
    | zero => simpa using (Computes.wiring fun _ : α => (0 : ErrorVector)).samples
    | succ v ih =>
      refine ((ih.bind (g := fun _ e => (unif Error).map fun a => (Pi.single a.1 a.2 + e : ErrorVector))
        (samples_addError.comp_wiring fun p : α × ErrorVector => p.2)).mono (by push_cast; linarith)).congr fun _ => ?_
      rw [χ_succ]
      exact Law.bind_comm _ _ _
  have few : (v : ℝ) ≤ 384 := by exact_mod_cast t_eq ▸ hv
  exact (this v).mono (by norm_num; linarith)

/-- `A s + s'`, for `e = (s, s')`. -/
theorem computes_syndrome : Computes (fun x : Square × ErrorVector => x.1 *ᵥ (x.2 ∘ .inl) + x.2 ∘ .inr) (2 ^ 31 + 2 ^ 16) := by
  have product := (Computes.wiring fun x : Square × ErrorVector => x.1).mulVec (.wiring fun x i => x.2 (.inl i))
  have sum := product.vectorAdd (.wiring fun x i => x.2 (.inr i))
  exact sum.mono (by rw [Fintype.card_fin, k_eq]; norm_num)

theorem computes_encode : Computes encode (2 ^ 20) := by
  have value (x : ZMod M) : Computes (fun P : Secret => (Polynomial.ofFn K P).eval x) _ :=
    ((Computes.wiring fun P : Secret => P).dotProduct (.wiring fun _ (d : Fin K) => x ^ (d : ℕ))).congr fun P => by
      simp only [dotProduct, Polynomial.ofFn_eq_sum_monomial, Polynomial.eval_finsetSum, Polynomial.eval_monomial]
  refine (Computes.pi fun i : Fin J => Computes.pi fun j : Fin J =>
    (Computes.table fun x : ZMod M => (x.val : 𝔽)).comp (value (i * J + j : ℕ))).mono ?_
  simp only [Fintype.card_fin, ZMod.card, size_zmod]
  norm_num [J_eq, K_eq, M_eq]

theorem IsWiring.transpose {ι κ β : Type} [Fintype ι] [Fintype κ] [Words β] {A : α → Matrix ι κ β} (h : IsWiring A) :
    IsWiring fun x => (A x)ᵀ := .matrix fun i j => h.entry j i

theorem IsWiring.toRows₁ {ι ι' κ β : Type} [Fintype ι] [Fintype ι'] [Fintype κ] [Words β] {A : α → Matrix (ι ⊕ ι') κ β}
    (h : IsWiring A) : IsWiring fun x => (A x).toRows₁ := .matrix fun i j => h.entry (.inl i) j

end EarlyWarning
