import OneHardCode.Hinting.Degree

/-!
# Formulas as products of matrices

A step of a program reads one bit of the key, and adds a multiple of one register to others. To add `f g` times a register to
another, add `f` times it to a free register, add `g` times that to the target, and clear it.

This takes the place of the graph in the paper's Lemma 12.2, whose vertices are our registers.
-/

noncomputable section
namespace OneHardCode.Hinting
open Complexity Fintype Matrix

variable {𝒦 W : Type} [AddCommGroup W] {n m r len len' free : ℕ}

/-- A step: the bit of the key that it reads, and its matrix as a function of the seed and of this bit. -/
abbrev Step (𝒦 W : Type) (n : ℕ) : Type := 𝒦 × (W → F2 → Matrix (Fin n) (Fin n) F2)

/-- The product of the steps, the last one first. -/
def product (steps : List (Step 𝒦 W n)) (p : W × (𝒦 → F2)) : Matrix (Fin n) (Fin n) F2 :=
  (steps.map fun s => s.2 p.1 (p.2 s.1)).reverse.prod

/-- At most `len` steps, which are affine in the seed, change the registers by `F`. -/
def Steps (len : ℕ) (F : W × (𝒦 → F2) → (Fin n → F2) → Fin n → F2) : Prop :=
  ∃ steps : List (Step 𝒦 W n), steps.length ≤ len ∧ (∀ s ∈ steps, Affine s.2) ∧ ∀ p v, v ᵥ* product steps p = F p v

theorem Steps.andThen {F G : W × (𝒦 → F2) → (Fin n → F2) → Fin n → F2} (h : Steps len F) (h' : Steps len' G) :
    Steps (len + len') fun p v => G p (F p v) := by
  obtain ⟨first, short, linear, eq⟩ := h
  obtain ⟨second, short', linear', eq'⟩ := h'
  exact ⟨second ++ first, by simp; omega, fun s mem => (List.mem_append.1 mem).elim (linear' s) (linear s),
    fun p v => by simp only [← eq, ← eq', product, List.map_append, List.reverse_append, List.prod_append, vecMul_vecMul]⟩

theorem Steps.one (k : 𝒦) (i : Fin n) (a : W → F2 → Fin n → F2) (h : Affine a := by affine) :
    Steps 1 fun (p : W × (𝒦 → F2)) v => v + v i • a p.1 (p.2 k) := by
  refine ⟨[(k, fun seed b => 1 + of fun i' j => if i' = i then a seed b j else 0)], le_rfl, ?_, fun p v => ?_⟩
  · simp only [List.mem_singleton, forall_eq]
    affine
  · simp only [product, List.map, List.reverse_singleton, List.prod_cons, List.prod_nil, mul_one, vecMul_add, vecMul_one]
    exact congrArg _ (funext fun j => by simp [vecMul, dotProduct])

theorem formula_pos {f : W → F2} (h : Formula f m) : 0 < m := by induction h <;> omega

/-- If the registers from `free` on are zero, then `len` steps add `g` times register `i` to the others. -/
structure Adds (free : ℕ) (i : Fin n) (g : W × (𝒦 → F2) → Fin n → F2) (len : ℕ) : Prop where
  avoids : ∀ p (s : Fin n), s = i ∨ free ≤ s → g p s = 0
  steps : ∃ F, Steps len F ∧ ∀ p v, (∀ s : Fin n, free ≤ s → v s = 0) → F p v = v + v i • g p

namespace Adds
variable {i j : Fin n} {g g' : W × (𝒦 → F2) → Fin n → F2}

theorem congr (h : Adds free i g len) (le : len ≤ len') (eq : ∀ p, g' p = g p) : Adds free i g' len' :=
  funext eq ▸ ⟨h.avoids, h.steps.imp fun _ h => ⟨Exists.imp (fun _ h => ⟨h.1.trans le, h.2⟩) h.1, h.2⟩⟩

theorem add (h : Adds free i g len) (h' : Adds free i g' len') : Adds free i (fun p => g p + g' p) (len + len') := by
  obtain ⟨avoids, F, steps, eq⟩ := h
  obtain ⟨avoids', F', steps', eq'⟩ := h'
  refine ⟨fun p s hs => by simp [avoids p s hs, avoids' p s hs], _, steps.andThen steps', fun p v clean => ?_⟩
  rw [eq p v clean, eq' p _ fun s hs => by simp [clean s hs, avoids p s (.inr hs)]]
  simp [avoids p i (.inl rfl), add_assoc]

theorem sum {ι : Type} (s : Finset ι) {g : ι → W × (𝒦 → F2) → Fin n → F2} (h : ∀ k, Adds free i (g k) len) :
    Adds free i (fun p => ∑ k ∈ s, g k p) (s.card * len) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨by simp, fun _ v => v, ⟨[], by simp [product]⟩, by simp⟩
  | insert k s new ih =>
    exact ((h k).add ih).congr (by rw [Finset.card_insert_of_notMem new, Nat.succ_mul]; omega) fun _ => Finset.sum_insert new

theorem single_avoids (ne : i ≠ j) (used : j < free) (c : F2) (s : Fin n) (h : s = i ∨ free ≤ s) :
    (c • Pi.single j 1 : Fin n → F2) s = 0 := by
  simp [Pi.single_apply, show s ≠ j from fun e => by subst e; omega]

/-- An affine function takes one step for each bit of the key, and one for the seed. -/
theorem of_affine [Module F2 W] [Fintype 𝒦] [Nonempty 𝒦] {f : W × (𝒦 → F2) → F2} (h : Affine f) (ne : i ≠ j) (hj : j < free) :
    Adds free i (fun p => f p • Pi.single j 1) (card 𝒦 + 1) := by
  classical
  have one (k : 𝒦) (a : W → F2 → F2) (linear : Affine a) : Adds free i (fun p => a p.1 (p.2 k) • Pi.single j 1) 1 :=
    have step := Steps.one k i fun seed b => (a seed b • Pi.single j 1 : Fin n → F2)
    ⟨fun _ => single_avoids ne hj _, _, step, fun _ _ _ => by with_reducible rfl⟩
  obtain ⟨ℓ, c, h⟩ := h
  have split (p : W × (𝒦 → F2)) : f p = ∑ k, p.2 k • ℓ (0, Pi.single k 1) + (ℓ (p.1, 0) + c) := by
    simp only [← ZMod.map_smul ℓ, ← map_sum, ← add_assoc, ← map_add, h]
    exact congrArg (ℓ · + c) (Prod.ext (by simp [Prod.fst_sum]) (by simpa [Prod.snd_sum] using pi_eq_sum_univ' p.2))
  exact ((sum Finset.univ fun k => one k (fun _ b => b • ℓ (0, Pi.single k 1)) (.const _)).add
    (one (Classical.arbitrary 𝒦) (fun seed _ => ℓ (seed, 0) + c) (by affine))).congr (by simp) fun p => by
      rw [split, add_smul, Finset.sum_smul]

/-- A product passes through the first free register `s`, which one more step clears. -/
theorem mul [Nonempty 𝒦] {f f' : W × (𝒦 → F2) → F2} {s : Fin n} (h : Adds (s + 1) i (fun p => f p • Pi.single s 1) len)
    (h' : Adds (s + 1) s (fun p => f' p • Pi.single j 1) len') (ne : i ≠ j) (hj : j.1 < s) :
    Adds s i (fun p => (f p * f' p) • Pi.single j 1) (len + len' + 1) := by
  obtain ⟨avoids, F, steps, eq⟩ := h
  obtain ⟨-, F', steps', eq'⟩ := h'
  refine ⟨fun _ => single_avoids ne hj _, _,
    (steps.andThen steps').andThen (.one (Classical.arbitrary 𝒦) s (fun _ _ => Pi.single s 1) (.const _)), fun p v clean => ?_⟩
  rw [eq p v fun s hs => clean s (by omega), eq' p _ fun s hs => by
    rw [Pi.add_apply, Pi.smul_apply, clean s (by omega), avoids p s (.inr hs), smul_zero, add_zero]]
  simp only [Pi.add_apply, Pi.smul_apply, clean s le_rfl, Pi.single_apply, ite_true, ite_eq_right (show s ≠ j by omega), smul_eq_mul,
    mul_one, mul_zero, zero_add, add_zero, mul_smul]
  exact add_right_comm .. |>.trans (congrArg (· + _) (add_add_cancel_right _ _))

/-- A formula needs one free register for each leaf. -/
theorem of_formula [Module F2 W] [Fintype 𝒦] [Nonempty 𝒦] {f : W × (𝒦 → F2) → F2} (h : Formula f m) (ne : i ≠ j) (hi : i < free)
    (hj : j < free) (room : free + m ≤ n) : ∃ len < (card 𝒦 + 2) * m, Adds free i (fun p => f p • Pi.single j 1) len := by
  induction h generalizing i j free with
  | leaf h => exact ⟨card 𝒦 + 1, by omega, of_affine h ne hj⟩
  | add _ _ ih ih' =>
    obtain ⟨len, short, adds⟩ := ih ne hi hj (by omega)
    obtain ⟨len', short', adds'⟩ := ih' ne hi hj (by omega)
    exact ⟨len + len', by rw [mul_add]; omega, (adds.add adds').congr le_rfl fun _ => add_smul ..⟩
  | mul h h' ih ih' =>
    have := formula_pos h
    have := formula_pos h'
    obtain ⟨s, rfl⟩ : ∃ s : Fin n, s.1 = free := ⟨⟨free, by omega⟩, rfl⟩
    obtain ⟨len, short, adds⟩ := ih (i := i) (j := s) (free := s + 1) (by omega) (by omega) (by omega) (by omega)
    obtain ⟨len', short', adds'⟩ := ih' (i := s) (j := j) (free := s + 1) (by omega) (by omega) (by omega) (by omega)
    exact ⟨len + len' + 1, by rw [mul_add]; omega, adds.mul adds' ne hj⟩
  | mono _ le ih => exact (ih ne hi hj (by omega)).imp fun _ h => ⟨h.1.trans_le (Nat.mul_le_mul_left _ le), h.2⟩

end Adds

/-- The outputs of small formulas are the first entries of the first row of a short product. -/
theorem exists_product [Module F2 W] [Fintype 𝒦] [Nonempty 𝒦] [NeZero n] {f : W × (𝒦 → F2) → Fin r → F2}
    (h : ∀ o, Formula (fun p => f p o) m) (room : r + 1 + m ≤ n) :
    ∃ steps : List (Step 𝒦 W n), 1 ≤ steps.length ∧ steps.length ≤ r * ((card 𝒦 + 2) * m) + 2 ∧
      (∀ s ∈ steps, Affine s.2) ∧ ∀ p o, product steps p 0 (Fin.castLE (by omega) o) = f p o := by
  -- The first step moves the one from register 0 to the register `top`, just above the outputs.
  obtain ⟨top, htop⟩ : ∃ s : Fin n, s.1 = r := ⟨⟨r, by omega⟩, rfl⟩
  have fits : r ≤ n := by omega
  have ne (o : Fin r) : top ≠ o.castLE fits := fun e => by have := congrArg Fin.val e; simp at this; omega
  have output (o : Fin r) : Adds (r + 1) top (fun p => f p o • Pi.single (o.castLE fits) 1) ((card 𝒦 + 2) * m) := by
    obtain ⟨_, short, adds⟩ := Adds.of_formula (free := r + 1) (h o) (ne o) (by omega) (Nat.lt_succ_of_lt o.2) room
    exact adds.congr short.le fun _ => rfl
  obtain ⟨-, F, steps, eq⟩ := Adds.sum Finset.univ output
  obtain ⟨steps, short, linear, value⟩ :=
    (Steps.one (Classical.arbitrary 𝒦) 0 (fun _ _ => Pi.single 0 1 + Pi.single top 1) (.const _)).andThen steps
  refine ⟨(Classical.arbitrary 𝒦, fun _ _ => 1) :: steps, by simp, by simp at short ⊢; omega,
    List.forall_mem_cons.2 ⟨.const _, linear⟩, fun p o => ?_⟩
  have := congrFun (value p (Pi.single 0 1)) (o.castLE fits)
  simp only [Pi.single_eq_same, one_smul, add_add_cancel_left] at this
  rw [eq p (Pi.single top 1) fun s hs => by simp [Pi.single_apply, show s ≠ top by omega]] at this
  simpa [product, vecMul, dotProduct, Finset.sum_apply, Pi.single_apply, (ne o).symm, (Fin.castLE_injective fits).eq_iff] using this

end OneHardCode.Hinting
