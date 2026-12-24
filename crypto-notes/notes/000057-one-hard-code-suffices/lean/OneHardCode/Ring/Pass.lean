import OneHardCode.Ring.Programs

/-!
# One pass over the key

A link of the ring exists in one version for each value of one segment of the key, so it can depend on only one segment. The mask
that is handed from node to node must depend on the whole key. It is therefore a *stack*: a product of sparse matrices, one for
each segment. A pass takes the matrices off the stack of one node, and piles up the stack of the next node as it goes.
-/

noncomputable section
namespace OneHardCode.Planting
open Complexity Fintype

variable {D V P K : Type} [Fintype D] [AddCommGroup V] [Module F2 V] [AddCommGroup P] {A : Set V} {g u s c : ℕ} {d₀ : D}

/-- The matrices `Φ k`, given by their columns, applied to a unit vector. `Φ 0` is on top. -/
def stack (Φ : Fin g → D → D → F2) (d₀ : D) : D → F2 := Fin.foldr g (fun k v => codeword (Φ k) v) (unit d₀)

@[simp] theorem stack_zero (Φ : Fin 0 → D → D → F2) : stack Φ d₀ = unit d₀ := Fin.foldr_zero _ _

theorem stack_succ (Φ : Fin (g + 1) → D → D → F2) : stack Φ d₀ = codeword (Φ 0) (stack (fun k => Φ k.succ) d₀) :=
  Fin.foldr_succ _ _

theorem stack_identity : stack (fun _ : Fin g => unit) d₀ = unit d₀ := by
  induction g <;> simp [stack_succ, *]

theorem stack_smul (b : Fin g → F2) (Φ : Fin g → D → D → F2) : stack (fun k d => b k • Φ k d) d₀ = (∏ k, b k) • stack Φ d₀ := by
  induction g with
  | zero => simp
  | succ g ih =>
    rw [stack_succ, stack_succ, ih, Fin.prod_univ_succ, codeword_smul]
    rcases F2.eq_zero_or_one (b 0) with e | e <;> simp [e, codeword_def]

/-- Each matrix multiplies the weight by `u`. This is why the key must have few segments. -/
theorem sparse_stack {Φ : Fin g → D → D → F2} (h : ∀ k d, Sparse u (Φ k d)) : Sparse (u ^ g) (stack Φ d₀) := by
  induction g with
  | zero => simpa using sparse_unit d₀
  | succ g ih => rw [stack_succ, pow_succ]; exact (ih fun k => h k.succ).combination (h 0)

/-- A program builds a stack from the bottom up. -/
theorem Program.stack {Φ : P × (K → F2) → Fin g → D → D → F2} (pos : 0 < u) (sparse : ∀ x k d, Sparse u (Φ x k d))
    (h : ∀ k d, Program (fun x => Φ x k d) s c) (d₀ : D) :
    Program (fun x => Planting.stack (Φ x) d₀) (1 + g * (card D * s)) (1 + g * (u ^ g * c)) := by
  induction g with
  | zero => simpa using output d₀
  | succ g ih =>
    refine (((ih (fun x k => sparse x k.succ) fun k => h k.succ).continue_sparse (fun x => sparse_stack fun k => sparse x k.succ)
      (h 0)).mono (by rw [Nat.succ_mul, add_assoc]) ?_).congr fun x => (stack_succ _).symm
    rw [add_assoc, ← Nat.succ_mul]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right pos g.le_succ))) 1

/-- **A pass.** The table `M k` is indexed by the two stacks after `k` steps. Link `k` exchanges `Φ k` applied to the first index
of `M k` for the next matrix of `Ψ` applied to the second index of `M (k + 1)`. Few links then exchange the two whole stacks. -/
theorem pass (pos : 0 < u) (M : ℕ → D → D → V) {Φ Ψ : Fin g → D → D → F2} (hΦ : ∀ k d, Sparse u (Φ k d))
    (hΨ : ∀ k d, Sparse u (Ψ k d))
    (links : ∀ (k : Fin g) d d', SumOf A c (codeword (fun d => M k d d') (Φ k d) + codeword (M (k + 1) d) (Ψ k.rev d'))) (d₀ : D) :
    SumOf A (g * (u ^ g * c)) (codeword (fun d => M 0 d d₀) (stack Φ d₀) + codeword (M g d₀) (stack Ψ d₀)) := by
  -- For the induction, the second stack starts from any sparse vector `v`, and its matrices come in the order of the steps.
  suffices ∀ (Ψ : Fin g → D → D → F2) w v, Sparse w v → (∀ k d, Sparse u (Ψ k d)) →
      (∀ (k : Fin g) d d', SumOf A c (codeword (fun d => M k d d') (Φ k d) + codeword (M (k + 1) d) (Ψ k d'))) →
      SumOf A (g * (u ^ g * (w * c))) (codeword (fun d => codeword (M 0 d) v) (stack Φ d₀) +
        codeword (M g d₀) (Fin.foldl g (fun v k => codeword (Ψ k) v) v)) by
    simpa only [codeword_unit, one_mul, Fin.foldl_rev fun k v => codeword (Ψ k) v, stack] using
      this (fun k => Ψ k.rev) 1 _ (sparse_unit d₀) (fun k => hΨ k.rev) links
  clear links hΨ Ψ
  induction g generalizing M with
  | zero => exact fun _ _ _ _ _ _ => (SumOf.zero _).congr (by simp [F2.module_add_self])
  | succ g ih =>
    intro Ψ w v hv hΨ links
    have first := (sparse_stack (d₀ := d₀) fun k : Fin g => hΦ k.succ).combination fun d => hv.combination (links 0 d)
    have rest := ih (fun k => M (k + 1)) (fun k => hΦ k.succ) (fun k => Ψ k.succ) _ _ (hv.combination (hΨ 0))
      (fun k => hΨ k.succ) fun k => links k.succ
    refine ((first.add rest).mono ?_).congr ?_
    · have := Nat.le_mul_of_pos_right (u ^ g * (w * c)) pos
      rw [pow_succ]
      linarith
    · simp only [stack_succ, Fin.foldl_succ, codeword_plus, codeword_codeword, Fin.val_zero, codeword_comm (M 0)]
      rw [add_assoc, add_add_cancel_left, codeword_comm]

end OneHardCode.Planting
