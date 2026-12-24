import LossyFunctions.Hybrids.Blind
import LossyFunctions.Sorting.Numbering

/-!
# From swaps of neighbors to any swap

The first half of Lemma 7.2. A swap of two distant outputs is a product of exponentially many swaps of neighbors, and
every partial product has a small circuit, since it only shifts an interval. A small involution is a product of distant
swaps in the same way.
-/

noncomputable section
namespace LossyFunctions
open Complexity Cryptography Filter Function Regime

/-! ## Products of swaps -/

section
variable {α : Type} [DecidableEq α] {m : ℕ}

/-- The product of the first `j` swaps of a sequence. -/
def swaps (a b : ℕ → α) : ℕ → Equiv.Perm α
  | 0 => 1
  | j + 1 => swaps a b j * Equiv.swap (a j) (b j)

/-- The cyclic shift of the interval from `a` to `a + j`. -/
def rotation (m a : ℕ) : ℕ → Equiv.Perm (Str m) :=
  swaps (fun j => ofNumber m (a + j)) fun j => ofNumber m (a + j + 1)

theorem number_swap (y y' x : Str m) : number (Equiv.swap y y' x) =
    if number x = number y then number y' else if number x = number y' then number y else number x := by
  simp only [Equiv.swap_apply_def, apply_ite number, number_injective.eq_iff]

theorem number_rotation {a j : ℕ} (h : a + j < 2 ^ m) (x : Str m) : number (rotation m a j x) =
    if a ≤ number x ∧ number x < a + j then number x + 1 else if number x = a + j then a else number x := by
  induction j generalizing x with
  | zero => change number x = _; split_ifs <;> omega
  | succ j ih =>
    change number (rotation m a j (Equiv.swap (ofNumber m (a + j)) (ofNumber m (a + j + 1)) x)) = _
    rw [ih (by omega), number_swap, number_ofNumber (by omega), number_ofNumber (by omega)]
    split_ifs <;> omega

theorem number_rotation_symm {a j : ℕ} (h : a + j < 2 ^ m) (x : Str m) : number ((rotation m a j).symm x) =
    if a < number x ∧ number x ≤ a + j then number x - 1 else if number x = a then a + j else number x := by
  have := number_rotation h ((rotation m a j).symm x)
  rw [Equiv.apply_symm_apply] at this
  split_ifs at this ⊢ <;> omega

theorem swap_mul_rotation {y y' : Str m} {j : ℕ} (h : number y' = number y + j + 1) :
    Equiv.swap y y' * rotation m (number y) j = rotation m (number y) (j + 1) := by
  have := number_lt y'
  refine Equiv.ext fun x => number_injective ?_
  change number (Equiv.swap y y' (rotation m (number y) j x)) = _
  rw [number_swap, number_rotation (by omega), number_rotation (by omega)]
  split_ifs <;> omega

/-- The swaps of an involution, in the order of their smaller points. -/
def firstSwaps (τ : Str m → Str m) : ℕ → Equiv.Perm (Str m) :=
  swaps (bin m) fun j => if j ≤ num (τ (bin m j)) then τ (bin m j) else bin m j

theorem firstSwaps_apply {τ : Str m → Str m} (inv : Involutive τ) {j : ℕ} (h : j ≤ 2 ^ m) (x : Str m) :
    firstSwaps τ j x = if num x < j ∨ num (τ x) < j then τ x else x := by
  induction j generalizing x with
  | zero => simp [firstSwaps, swaps]
  | succ j ih =>
    obtain ⟨c, rfl⟩ : ∃ c : Str m, num c = j := ⟨_, num_bin h⟩
    change firstSwaps τ (num c) (Equiv.swap (bin m (num c))
      (if num c ≤ num (τ (bin m (num c))) then τ (bin m (num c)) else bin m (num c)) x) = _
    have e₁ : num x = num c ↔ x = c := num_injective.eq_iff
    have e₂ : num (τ x) = num c ↔ τ x = c := num_injective.eq_iff
    have := inv x
    have := inv c
    rw [ih (by omega), bin_num, Equiv.swap_apply_def]
    clear ih inv
    grind

theorem firstSwaps_symm {τ : Str m → Str m} (inv : Involutive τ) {j : ℕ} (h : j ≤ 2 ^ m) (x : Str m) :
    (firstSwaps τ j).symm x = firstSwaps τ j x := by
  rw [Equiv.symm_apply_eq, firstSwaps_apply inv h x]
  split_ifs with moved
  · rw [firstSwaps_apply inv h, inv, ite_eq_left moved.symm]
  · rw [firstSwaps_apply inv h, ite_eq_right moved]

end

/-! ## The hybrids -/

variable [Regime] {s t : Scale} {m M : Index → ℕ} {G : ∀ i, Equiv.Perm (Str (m i)) → ℝ}

/-- The permutation and its inverse have small circuits. -/
def SmallBothWays (t : Scale) (ρ : ∀ i, Equiv.Perm (Str (m i))) : Prop :=
  (Small t fun i x => ρ i x) ∧ Small t fun i x => (ρ i).symm x

theorem SmallBothWays.mul {ρ τ : ∀ i, Equiv.Perm (Str (m i))} (hρ : SmallBothWays t ρ) (hτ : SmallBothWays t τ) :
    SmallBothWays t fun i => ρ i * τ i := ⟨hρ.1.comp hτ.1, hτ.2.comp hρ.2⟩

/-- `G` does not notice if `τ` is applied before a small permutation. -/
def Absorbs (s t : Scale) (G : ∀ i, Equiv.Perm (Str (m i)) → ℝ) (τ : ∀ i, Equiv.Perm (Str (m i))) : Prop :=
  ∀ ρ, SmallBothWays t ρ → (fun i => G i (ρ i)) ~[s] fun i => G i (ρ i * τ i)

/-- `G` absorbs every swap of two neighbors. -/
def AbsorbsNeighbors (s t : Scale) (G : ∀ i, Equiv.Perm (Str (m i)) → ℝ) : Prop :=
  ∀ y y' : ∀ i, Str (m i), (∀* i, number (y' i) = number (y i) + 1) → Absorbs s t G fun i => Equiv.swap (y i) (y' i)

theorem Absorbs.congr {τ τ' : ∀ i, Equiv.Perm (Str (m i))} (h : Absorbs s t G τ) (e : ∀* i, τ i = τ' i) :
    Absorbs s t G τ' := fun ρ hρ => (h ρ hρ).trans (.of_eventuallyEq (e.mono fun i e => by rw [e]))

/-- Exponentially many swaps are absorbed if the partial products stay small. -/
theorem absorbs_swaps (a b : ∀ i, ℕ → Str (m i)) (hM : Exp s M)
    (h : ∀ j : Index → ℕ, (∀* i, j i < M i) → (SmallBothWays t fun i => swaps (a i) (b i) (j i)) ∧
      Absorbs s t G fun i => Equiv.swap (a i (j i)) (b i (j i))) : Absorbs s t G fun i => swaps (a i) (b i) (M i) :=
  fun ρ hρ => Near.chain (fun i j => G i (ρ i * swaps (a i) (b i) j)) hM fun j hj => (h j hj).2 _ (hρ.mul (h j hj).1)

theorem smallBothWays_rotation (hm : Poly t m) {a j : Index → ℕ} (inside : ∀* i, a i + j i < 2 ^ m i) :
    SmallBothWays t fun i => rotation (m i) (a i) (j i) := by
  have ha : Exp t a := ⟨m, hm, inside.mono fun i h => by omega⟩
  have hj : Exp t j := ⟨m, hm, inside.mono fun i h => by omega⟩
  refine ⟨.of_number hm (.congr' ?_ (inside.mono fun _ h => number_rotation h)),
    .of_number hm (.congr' ?_ (inside.mono fun _ h => number_rotation_symm h))⟩ <;> small

/-- A rotation is a product of swaps of neighbors, and the partial products are shorter rotations. -/
theorem AbsorbsNeighbors.absorbs_rotation (h : AbsorbsNeighbors s t G) (hs : Poly s m) (ht : Poly t m) (a J : Index → ℕ)
    (inside : ∀* i, a i + J i < 2 ^ m i) : Absorbs s t G fun i => rotation (m i) (a i) (J i) := by
  refine absorbs_swaps _ _ ⟨m, hs, inside.mono fun i h => by omega⟩ fun j hj => ?_
  have next : ∀* i, a i + j i + 1 < 2 ^ m i := (inside.and hj).mono fun i h => by omega
  exact ⟨smallBothWays_rotation ht (next.mono fun _ => Nat.lt_of_succ_lt),
    h _ _ (next.mono fun i h => by rw [number_ofNumber h, number_ofNumber (by omega)])⟩

/-- A swap is the quotient of two rotations. -/
theorem AbsorbsNeighbors.absorbs_swap (h : AbsorbsNeighbors s t G) (hs : Poly s m) (ht : Poly t m)
    (y y' : ∀ i, Str (m i)) : Absorbs s t G fun i => Equiv.swap (y i) (y' i) := by
  wlog le : ∀* i, number (y i) ≤ number (y' i) generalizing y y'
  · exact (this y' y (((large.em _).resolve_left le).mono fun i h => by omega)).congr
      (.of_forall fun _ => Equiv.swap_comm _ _)
  intro ρ hρ
  rcases large.em fun i => number (y i) = number (y' i) with same | apart
  · exact .of_eventuallyEq (same.mono fun i e => by simp only [number_injective e, Equiv.swap_self]; rfl)
  obtain ⟨j, gap⟩ : ∃ j : Index → ℕ, ∀* i, number (y' i) = number (y i) + j i + 1 :=
    ⟨fun i => number (y' i) - number (y i) - 1, (le.and apart).mono fun i h => by dsimp only; omega⟩
  have inside : ∀* i, number (y i) + j i + 1 < 2 ^ m i := gap.mono fun i e => e ▸ number_lt (y' i)
  have hswap : Small t fun i x => Equiv.swap (y i) (y' i) x := by small
  calc (fun i => G i (ρ i))
    _ ~[s] fun i => G i (ρ i * rotation (m i) (number (y i)) (j i + 1)) :=
      h.absorbs_rotation hs ht _ (fun i => j i + 1) inside ρ hρ
    _ ~[s] fun i => G i (ρ i * Equiv.swap (y i) (y' i) * rotation (m i) (number (y i)) (j i)) :=
      .of_eventuallyEq (gap.mono fun i gap => by rw [mul_assoc, swap_mul_rotation gap])
    _ ~[s] fun i => G i (ρ i * Equiv.swap (y i) (y' i)) :=
      (h.absorbs_rotation hs ht _ j (inside.mono fun _ => Nat.lt_of_succ_lt) _
        (hρ.mul (τ := fun i => Equiv.swap (y i) (y' i)) ⟨hswap, hswap⟩)).symm

/-- An involution is a product of swaps, and those that lie below a threshold form a small involution too. -/
theorem AbsorbsNeighbors.absorbs_involution (h : AbsorbsNeighbors s t G) (hs : Poly s m)
    (τ : ∀ i, Equiv.Perm (Str (m i))) (hτ : Small t fun i x => τ i x) (inv : ∀* i, ∀ x, τ i (τ i x) = x) :
    Absorbs s t G τ := by
  have all : Absorbs s t G fun i => firstSwaps (τ i) (2 ^ m i) := by
    refine absorbs_swaps _ _ (by small) fun j hj => ⟨?_, h.absorbs_swap hs hτ.dom.length _ _⟩
    have : Small t fun i x => firstSwaps (τ i) (j i) x := by
      refine .congr' ?_ ((inv.and hj).mono fun i h => firstSwaps_apply h.1 h.2.le)
      small
    exact ⟨this, this.congr' ((inv.and hj).mono fun i h => firstSwaps_symm h.1 h.2.le)⟩
  refine all.congr (inv.mono fun i inv => Equiv.ext fun x => ?_)
  rw [firstSwaps_apply inv le_rfl, ite_eq_left (.inl (num_lt x))]

/-- An observer of a permutable permutation and its inverse does not notice if a small involution is applied to the
output. -/
theorem IsPermutable.involution [Attackers] {K : Index → Type} [∀ i, Bits (K i)] [∀ i, Data (K i)]
    {π : ∀ i, K i → Equiv.Perm (Str (m i))} (hπ : IsPermutable s t π) (hm : Poly s m)
    {F : ∀ i, (Str (m i) → Str (m i) × Str (m i)) → ℝ} (hF : Observer t F) (τ : ∀ i, Equiv.Perm (Str (m i)))
    (hτ : Small t fun i x => τ i x) (inv : ∀* i, ∀ x, τ i (τ i x) = x) :
    (fun i => (unif (K i)).ex fun k => F i (withInverse (π i k))) ~[s]
      fun i => (unif (K i)).ex fun k => F i (withInverse ((π i k).trans (τ i))) := by
  -- The observer itself applies `ρ`, the product of the swaps made so far.
  have neighbors : AbsorbsNeighbors s t fun i ρ => (unif (K i)).ex fun k => F i (withInverse ((π i k).trans ρ)) := by
    rintro y y' next ρ ⟨forward, backward⟩
    exact hπ.neighbors (fun i h => F i fun x => (ρ i (h x).1, (h ((ρ i).symm x)).2))
      (fun g hg => hF _ (by small)) y y' next
  exact neighbors.absorbs_involution hm τ hτ inv (fun _ => 1) ⟨.id hτ.dom, .id hτ.dom⟩

end LossyFunctions
