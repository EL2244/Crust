import OneHardCode.Pads.Words
import OneHardCode.Pads.Routing

/-!
# Larger matrices

To factor a larger matrix, cut it into cells, factor each cell, and pack the products into one. The cells are treated from
the highest level down, so the cross terms that fall on a cell are known in time to be subtracted from it. The remainders are
packed in the same way, as products of two thin matrices. The secret becomes longer, but the number of factors stays the
same.
-/

noncomputable section
namespace OneHardCode.Pads
open Complexity Fintype Matrix
open scoped Kronecker

/-- Hiding the cells one after the other. -/
theorem Triangular.hides {ι P S V : Type} [Fintype ι] [AddCommGroup P] [AddCommGroup V] [Nonempty S] {level : ι → ℕ}
    {M : (ι → P × S) → ι → V} {U : P × S → V} {ε : ℝ} (triangular : Triangular level M U)
    (h : Hides ε fun v p => ∃ s, v = U (p, s)) :
    Hides (card ι * ε) fun (v : ι → V) (p : ι → P) => ∃ s : ι → S, ∀ β, v β = M (fun γ => (p γ, s γ)) β := by
  classical
  suffices ∀ T : Finset ι, Hides (T.card * ε) fun (v : ι → V) (p : ι → P) =>
      ∃ s : ι → S, ∀ β ∈ T, v β = M (fun γ => (p γ, s γ)) β by
    simpa using this .univ
  intro T
  induction T using Finset.induction_on_min_value level with
  | empty => exact (Hides.const 0 fun _ => ⟨Classical.arbitrary _, by simp⟩).mono (by simp)
  | insert last T new lowest ih => ?_
  replace lowest : ∀ β ∈ insert last T, level last ≤ level β := by simpa using lowest
  have others : Hides (T.card * ε) fun (v : ι → V) (p : ι → P) => ∃ (rest : V) (s : ι → S),
      (∀ β ∈ T, v β = M (fun γ => (p γ, s γ)) β) ∧
        v last = rest + (M (fun γ => (p γ, s γ)) last - U (p last, s last)) :=
    ih.imp fun v p ⟨s, h⟩ => ⟨_, s, h, (sub_add_cancel _ _).symm⟩
  rw [Finset.card_insert_of_notMem new, Nat.cast_succ, add_mul, one_mul]
  refine (others.seq h).map id (fun p γ => if γ = last then p.2 else p.1 γ) ?_
  rintro v ⟨p, p'⟩ ⟨_, ⟨s, done, rest⟩, s', rfl⟩
  refine ⟨fun γ => if γ = last then s' else s γ, fun β hβ => ?_⟩
  have same := triangular β (fun γ => (p γ, s γ)) (fun γ => (if γ = last then p' else p γ, if γ = last then s' else s γ))
    fun γ high => by simp [show γ ≠ last from fun e => (lowest β hβ).not_gt (e ▸ high)]
  by_cases e : β = last
  · subst e
    simp only [ite_true] at same
    exact rest.trans (by rw [same, add_sub_cancel])
  · simp only [ite_eq_right e, sub_left_inj] at same
    exact (done β (Finset.mem_of_mem_insert_of_ne hβ e)).trans same

variable {G Pos Pos' S m w : Type} [Fintype G] [Fintype Pos] [DecidableEq Pos] [Fintype Pos'] [Fintype m] [Fintype w]
  [DecidableEq w] {level : G × G → ℕ} {K k r : ℕ}

omit [Fintype m] in
theorem Routing.carries_word {T : Type} (A : Routing level Pos K) (L : Matrix m w F2) (X Z : T → ℕ → Matrix w w F2)
    (le : 2 * k < K) :
    A.Carries (2 * k + 1)
      (fun x => A.enter L * word (fun i => A.pack (2 * i) fun β => X (x β) i) (fun i => A.pack (2 * i + 1) fun β => Z (x β) i) k)
      fun x => L * word (X x) (Z x) k := by
  induction k with
  | zero => exact (A.carries_enter L).step le (X · 0)
  | succ k ih =>
    simp only [word, ← Matrix.mul_assoc]
    exact ((ih (by omega)).step (by omega) (Z · k)).step le (X · (k + 1))

/-- A block matrix is the packed product of its cells, up to the packed remainders. -/
theorem Routing.hides [Nonempty S] {Z : S → Matrix w w F2} {L : Matrix m w F2} {R : Matrix w m F2} {ε : ℝ}
    (A : Routing level Pos (2 * k + 1)) (B : Routing level Pos' 2)
    (h : Hides ε fun (U : Matrix m m F2) (X : ℕ → Matrix w w F2) => ∃ ψ, (U + L * word X (fun _ => Z ψ) k * R).rank ≤ r) :
    Hides (card (G × G) * ε) fun (U : Matrix (G × m) (G × m) F2) (X : G × G → ℕ → Matrix w w F2) => ∃ ψ : G × G → S,
      (U + A.enter L * word (fun i => A.pack (2 * i) fun β => X β i) (fun i => A.pack (2 * i + 1) fun β => Z (ψ β)) k *
        A.leave R).rank ≤ card Pos' * r := by
  have := Classical.decEq m
  let Data := (ℕ → Matrix w w F2) × S × Matrix m (Fin r) F2 × Matrix (Fin r) m F2
  have products := (A.carries_word (k := k) L (fun x : Data => x.1) (fun x _ => Z x.2.1) (by omega)).triangular R
  have remainders := (((B.carries_enter (1 : Matrix m m F2)).step (by omega) fun x : Data => x.2.2.1).step (by omega)
    fun x => x.2.2.2).triangular (1 : Matrix m m F2)
  refine ((products.add remainders).hides (h.imp fun U X ⟨ψ, low⟩ => ?_)).comap cell fun U X ⟨s, eq⟩ => ⟨fun β => (s β).1, ?_⟩
  · obtain ⟨E, E', eq⟩ := rank_le_iff_exists_mul.1 low
    exact ⟨(ψ, E, E'), by simp only [Matrix.one_mul, Matrix.mul_one, ← eq]; cancel_pairs⟩
  · refine (rank_le_card_iff_exists_mul.2 ⟨B.enter (1 : Matrix m m F2) * B.pack 0 fun β => (s β).2.1,
      (B.pack 1 fun β => (s β).2.2) * B.leave (1 : Matrix m m F2), ?_⟩).trans_eq (by simp)
    rw [← Matrix.mul_assoc]
    ext x y
    exact (congrArg (· + _) (congrFun₂ (eq (x.1, y.1)) x.2 y.2)).trans (add_add_cancel_middle _ _)

omit [DecidableEq Pos] in
/-- The packed secret factors of all steps are submatrices of one matrix, which has the same copies. -/
theorem Routing.exists_secret {h b b' : ℕ} (A : Routing level Pos K) [Nonempty Pos] (t : ℕ)
    (fits : 2 ^ h * (card Pos * 2 ^ b) ≤ 2 ^ b') :
    ∃ all : (G × G → Square b) → Square b', Affine all ∧ ∀ i < 2 ^ h, ∃ f, ∀ F,
      (A.pack (2 * i + 1) fun β => F β ⊗ₖ (1 : Square t)) = (all F ⊗ₖ (1 : Square t)).submatrix f f := by
  obtain ⟨name⟩ := Function.Embedding.nonempty_of_card_le (α := Fin (2 ^ h) × Pos × Fin (2 ^ b)) (β := Fin (2 ^ b'))
    (by simpa using fits)
  obtain ⟨read, inverse⟩ := name.injective.hasLeftInverse
  let all (F : G × G → Square b) : Square b' := .of fun x y => A.pack (2 * (read x).1 + 1) F (read x).2 (read y).2
  refine ⟨all, (AffineIn.refl _).additive all fun _ _ => ?_,
    fun i lt => ⟨fun x => (name (⟨i, lt⟩, x.1, x.2.1), x.2.2), fun F => ?_⟩⟩
  · simp only [all, pack_add]
    rfl
  · ext x y
    show _ = all F (name (⟨i, lt⟩, x.1, x.2.1)) (name (⟨i, lt⟩, y.1, y.2.1)) * (1 : Square t) x.2.2 y.2.2
    simp only [all, of_apply]
    rw [inverse, inverse]
    simp only [kroneckerMap_apply, of_apply, pack, Finset.sum_mul, ite_mul, zero_mul]

/-- A product for each cell gives a product for the block matrix, with as many secret factors. -/
theorem Writes.blocks [Nonempty S] [Nonempty Pos] {κ x h c b b' t : ℕ} {Γ : S → Square b}
    (H : Writes (fun U : Matrix m m F2 => U) (fun ψ => Γ ψ ⊗ₖ (1 : Square t)) k r (loss κ x))
    (A : Routing level Pos (2 * k + 1)) (B : Routing level Pos' 2) (few : k ≤ 2 ^ h) (cells : card (G × G) ≤ 2 ^ c)
    (fits : 2 ^ h * (card Pos * 2 ^ b) ≤ 2 ^ b') :
    ∃ all : (G × G → Square b) → Square b', Affine all ∧
      Writes (fun U : Matrix (G × m) (G × m) F2 => U) (fun ψ : G × G → S => all (fun β => Γ (ψ β)) ⊗ₖ (1 : Square t)) k
        (card Pos' * r) (loss κ (x + c + h + 4 * (b' + t) + 2)) := by
  obtain ⟨L, R, H⟩ := H
  obtain ⟨all, affine, holds⟩ := A.exists_secret t fits
  have narrow : card (Pos × Fin (2 ^ b) × Fin (2 ^ t)) ≤ card (Fin (2 ^ b') × Fin (2 ^ t)) := by
    simp only [card_prod, card_fin, ← mul_assoc]
    exact Nat.mul_le_mul_right _ ((Nat.le_mul_of_pos_left _ (Nat.two_pow_pos h)).trans fits)
  let Pub := G × G → ℕ → Matrix (Fin (2 ^ b) × Fin (2 ^ t)) (Fin (2 ^ b) × Fin (2 ^ t)) F2
  have packed : Affine fun (X : Pub) i => A.pack (2 * i) fun β => X β i := .pi fun i =>
    AffineIn.additive (f := fun (X : Pub) β => X β i) (by affine) (A.pack (2 * i)) A.pack_add
  have word := IsWord.word (Z := fun ψ : G × G → S => all (fun β => Γ (ψ β)) ⊗ₖ (1 : Square t)) (k := k) (k' := 1)
    (G := fun _ ψ i => A.pack (2 * i + 1) fun β => Γ (ψ β) ⊗ₖ (1 : Square t)) narrow packed fun i lt =>
      let ⟨f, eq⟩ := holds i (lt.trans_le few)
      IsWord.secret.submatrix f f fun _ ψ => eq fun β => Γ (ψ β)
  rw [Nat.mul_one] at word
  exact ⟨all, affine, ((word.sandwich (A.enter L) (A.leave R) fun _ _ => rfl).writes (y := h + 1) (W := b' + t)
    ((A.hides B H).mono (mul_loss_le cells)) (by omega) (by simp [pow_add])).mono le_rfl (by omega)⟩

/-- **Larger matrices** (Lemma 11.3). Another `H` index bits cost `2H` bits of the secret, and only about `√H` bits of
width and rank. -/
theorem Factored.larger {κ x l W a s h H D δ : ℕ} (F : Factored (fun U : Square l => U) W a s h r (loss κ x))
    (grid : H ≤ D * D) (overhead : (h + 6) * (D + 1) ≤ δ) :
    Factored (fun U : Square (l + H) => U) (W + H + δ) (a + H + δ) (s + 2 * H + δ) h (2 ^ (H + δ) * r)
      (loss κ (x + 6 * (W + H + δ))) := by
  obtain ⟨b, t, k, S, Γ, acts, narrow, short, few, affine, F⟩ := F
  obtain ⟨c, enough, small, levels⟩ := exists_grid grid
  obtain ⟨A⟩ := exists_routing (K := 2 * k + 1) D (Nat.two_pow_pos c) (by omega)
  obtain ⟨B⟩ := exists_routing D (Nat.two_pow_pos c) two_pos
  replace overhead : (h + 2) * D + h + 4 * D + 6 ≤ δ := by linarith only [overhead]
  have : D ≤ (h + 2) * D := Nat.le_mul_of_pos_left D (by omega)
  have points : card (Grid D (2 ^ c)) = 2 ^ (c * D) := by simp [pow_mul]
  have positions {K y : ℕ} (le : K ≤ 2 ^ y) :
      card (Grid D (K * 2 ^ c) × Fin (D * (2 ^ c) ^ 2 + 1)) ≤ 2 ^ (y * D + c * D + (3 * D + 2)) := by
    simp only [card_prod, card_fun, card_fin, mul_pow]
    exact mul_le_two_pow (mul_le_two_pow (pow_mul 2 y D ▸ Nat.pow_le_pow_left le D) (pow_mul 2 c D).ge) levels
  have cells : card (Grid D (2 ^ c) × Grid D (2 ^ c)) ≤ 2 ^ (c * D + c * D) := by rw [card_prod, points, pow_add]
  have steps : 2 * k + 1 ≤ 2 ^ (h + 2) := by have := Nat.two_pow_pos h; rw [pow_add]; omega
  have := Nonempty.intro (A.pos 0 (0, 0))
  obtain ⟨all, linear, writes⟩ := F.blocks (b' := b + H + δ) A B few cells
    ((mul_le_two_pow le_rfl (mul_le_two_pow (positions steps) le_rfl)).trans (two_pow_le (by omega)))
  have blocks : Factored (fun U : Matrix (Grid D (2 ^ c) × Fin (2 ^ l)) (Grid D (2 ^ c) × Fin (2 ^ l)) F2 => U) (W + H + δ)
      (a + H + δ) (s + 2 * H + δ) h (2 ^ (H + δ) * r) (loss κ (x + 6 * (W + H + δ))) := by
    refine ⟨b + H + δ, t, k, .of F2 (Grid D (2 ^ c) × Grid D (2 ^ c) → S), fun ψ => all fun β => Γ (ψ β), by omega, by omega,
      ?secret, few, ?affine, writes.mono (Nat.mul_le_mul_right r ?rank) (by omega)⟩
    case secret => exact (dim_fun (X := S)).trans_le ((mul_le_two_pow cells short).trans (two_pow_le (by omega)))
    case affine => exact (AffineIn.pi fun β => affine.through (fun ψ : _ → S => ψ β) (by affine)).map linear
    case rank => exact (positions (K := 2) (y := 1) le_rfl).trans (two_pow_le (by omega))
  have room : card (Fin (2 ^ (l + H))) ≤ card (Grid D (2 ^ c) × Fin (2 ^ l)) := by
    rw [card_prod, points, card_fin, card_fin, ← pow_add]
    exact two_pow_le (by omega)
  obtain ⟨L, R, store, -, stored⟩ := exists_extension room room
  exact blocks.sandwich store L R stored

end OneHardCode.Pads
