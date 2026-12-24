import EKEM.FourCodes.Finish.Pairs
import EKEM.Costs.Instance
import EKEM.Machine.Feasible
import EKEM.Scheme.FirstObject

/-! # From a procedure on codes to a solver

The solver reads the two codes, runs the procedure, and writes down the mask. -/

noncomputable section
namespace EKEM
open Complexity Finish
set_option synthInstance.maxSize 2048

variable {α β γ : Type} [Bits α] [Bits β] [Bits γ] {c : Computer} {s t m ℓ k : ℕ}

theorem Feasible.after {g : β → Law γ} {f : α → β} (hg : Feasible c g t) (hf : Straight f s) :
    Feasible c (fun x => g (f x)) (2 * (s + 2 * len α + len β + 3) + t) :=
  hg.comp (.of_straight hf)

theorem Feasible.before {f : α → Law β} {g : α × β → γ} (hf : Feasible c f t) (hg : Straight g s) :
    Feasible c (fun x => (f x).map fun y => g (x, y)) (t + 2 * (s + 2 * len (α × β) + len γ + 3)) :=
  hf.bind (.of_straight hg)

theorem Feasible.between {δ : Type} [Bits δ] {f : β → Law γ} {g : α → β} {h : γ → δ} {u : ℕ} (hf : Feasible c f t)
    (hg : Straight g s) (hh : Straight h u) (small : s + u + 4 * (len α + len β + len γ + len δ) + 6 ≤ 2 ^ 52) :
    Feasible c (fun x => (f (g x)).map h) (t + 2 ^ 53) :=
  ((hf.after hg).before (hh.comp (.free Prod.snd))).mono (by rw [len_prod]; omega)

theorem dim_image_applyFirst (μ : Mask m) (Y : Code (m + ℓ)) : LinearCode.dim (image μ.applyFirst Y) = Y.dim :=
  finrank_image (μ.isLinear_applyFirst ℓ) fun x _ y _ eq => funext fun i => by
    have same := applyFirst_links μ x i
    rw [eq, applyFirst_links] at same
    split_ifs at same
    exacts [neg_injective same.symm, same.symm]

theorem exists_writer (m ℓ : ℕ) : ∃ write : (Fin (m + ℓ) → Link (m + ℓ)) → Fin (m * (len (Fin m) + 1)) → Bool,
    Straight write (m * 4) ∧ ∀ μ, List.ofFn (write (links μ ℓ)) = describeMask μ := by
  classical
  have link (i : Fin m) := Straight.free fun g : Fin (m + ℓ) → Link (m + ℓ) => g (i.castAdd ℓ)
  obtain ⟨write, cost, eq⟩ := (StraightString.flatMap (List.finRange m) fun i _ =>
    (((link i).then_free (·.1)).binary_fin (Nat.clog 2 m)).append
      (((link i).then_free (·.2)).small fun p (_ : Fin 1) => decide p).ofFn).cast (b :=
        m * (len (Fin m) + 1)) (t := m * 4)
    (by simp) (by simp)
  exact ⟨write, cost, fun μ => (eq _).trans (by simp [links, describeMask])⟩

set_option exponentiation.threshold 1024 in
theorem Feasible.solver {solve : Code (m + ℓ) × Code (m + ℓ) → Law (Fin (m + ℓ) → Link (m + ℓ))}
    (cost : Feasible c solve t)
    (hN : m + ℓ ≤ 20000) (room : 2 * k ≤ m + ℓ) {P : ℕ} (fast : t + 2 ^ 54 ≤ 2 ^ P) (hP : P ≤ 1000) :
    ∃ A : Program Empty, c.Runs A ∧ A.QueriesFit (2 * maxQuery) ∧ A.CostsAtMost solverSteps (2 ^ P) ∧
      ((unif (Mask m)).ex fun μ => (randomCode (m + ℓ) k).ex fun Y =>
        (solve (Y, image μ.applyFirst Y)).mass (links μ ℓ)) ≤
        solves A m ℓ k := by
  have read := straight_readCode (k := k) hN (by omega)
      (Straight.free fun x : Fin (12 * ((m + ℓ) * k)) → Bool => x).ofFn
  obtain ⟨write, free, written⟩ := exists_writer m ℓ
  have input := Nat.mul_le_mul hN (show k ≤ 10000 by omega)
  have output := Nat.mul_le_mul (show m ≤ 20000 by omega)
      (Nat.add_le_add_right (len_fin_le (show m ≤ 2 ^ 15 by omega)) 1)
  have whole := cost.between ((read 0).pair (read (6 * ((m + ℓ) * k)))) free
    (by add_up using [input, output, len_fin_le (show m + ℓ ≤ 2 ^ 15 by omega), hN])
  obtain ⟨A, runs, fits, within, good⟩ := whole.exists_solver
    (le_trans (b := 2 ^ P) (by linarith only [fast]) (pow_le_pow_right₀ one_le_two (hP.trans (by omega)))) (by omega)
      ((randomCode (m + ℓ) k).prod (unif (Mask m)))
    (fun x => describeCode x.1 ++ describeCode (image x.2.applyFirst x.1))
    (fun x => describeMask '' {μ' : Mask m | image μ'.applyFirst x.1 = image x.2.applyFirst x.1})
    (by rintro _ _ ⟨μ, -, rfl⟩; rw [← written, List.length_ofFn])
  refine ⟨A, runs, fits, within.imp fun _ h => ⟨h.1.trans (by linarith only [input, output, fast]), h.2⟩,
    le_trans ?_ good⟩
  rw [Law.ex_prod, Law.ex_comm]
  refine Law.ex_mono_support _ fun Y hY => Law.ex_mono _ fun μ => ?_
  have dim := ((mem_support_randomCode room).1 hY).2
  simp only [← first_eq_ofFn, Law.pr_map]
  rw [readCode_describe dim fun i lt => ?_, readCode_describe ((dim_image_applyFirst μ Y).trans dim) fun i lt => ?_]
  · exact Law.pr_mono _ fun g eq => ⟨μ, rfl, by rw [eq, written]⟩
  all_goals simp [padded_first, padded_append, length_describeCode, dim, lt]; omega

end EKEM
