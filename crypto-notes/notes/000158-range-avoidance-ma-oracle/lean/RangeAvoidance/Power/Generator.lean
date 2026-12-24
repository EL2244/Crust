import RangeAvoidance.Power.Biased
import RangeAvoidance.Power.Predictor

/-!
# Pseudorandom strings from range avoidance

The paper gets a hard truth table from range avoidance and applies the theorem of Impagliazzo and Wigderson (Fact 11.2).
We take Korten's direct route, which needs no such theorem. If a list of strings does not fool Arthur, then one column
of the list can be guessed from the columns before it, and the mistakes of the guess form a biased string. So the list
has a description that is shorter than itself, and a list outside the range of the decoder fools him.
-/

noncomputable section

namespace RangeAvoidance

open Complexity

/-- A map in polynomial time that has more outputs than inputs can be put as an instance of range avoidance. -/
theorem exists_instance {α : Type} {e : α → Tree} {ι κ : α → Type} [∀ a, Coded (ι a)] [∀ a, Coded (κ a)] [∀ a, Finite (ι a)]
    [∀ a, Finite (κ a)] {F : ∀ a, (ι a → F2) → κ a → F2} (hι : Listed e ι) (hκ : Listed e κ)
    (hF : PTime (ext e fun a => ι a → F2) fun p => F p.1 p.2) (stretches : ∀ a, Nat.card (ι a) < Nat.card (κ a)) :
    ∃ (G : α → Instance) (read : ∀ a, List F2 → κ a → F2), PTime e G ∧ PTime (ext e fun _ => List F2) (fun p => read p.1 p.2) ∧
      ∀ a y, Misses (G a).2.run y → ∀ d, F a d ≠ read a y := by
  classical
  obtain ⟨C, hC, run⟩ := PTime.exists_netlist (e := e) (ι := fun a => Fin ((allOf (κ a)).length - 1))
    (κ := fun a => Fin ((allOf (κ a)).length - 1 + 1))
    (f := fun a x j => ((allOf (κ a)).map fun k => F a (fun i => orZero x ((allOf (ι a)).idxOf i)) k).getD j.val 0) (by ptime)
  refine ⟨fun a => ⟨_, C a⟩, fun a y k => y.getD ((allOf (κ a)).idxOf k) 0, by ptime, by ptime,
    fun a y ⟨length, misses⟩ d eq => misses (fun j => ((allOf (ι a)).map d).getD j.val 0) ?_⟩
  have fewer : (allOf (ι a)).length < (allOf (κ a)).length := by simpa only [length_allOf] using stretches a
  have length : y.length = (allOf (κ a)).length - 1 + 1 := length
  have input (i : ι a) :
      orZero (fun j : Fin ((allOf (κ a)).length - 1) => ((allOf (ι a)).map d).getD j.val 0) ((allOf (ι a)).idxOf i) = d i := by
    have lt := List.idxOf_lt_length_of_mem (mem_allOf i)
    rw [orZero, dite_eq_left (by omega)]
    simp [List.getElem?_eq_getElem lt]
  refine List.ext_getElem (by rw [List.length_ofFn, length]) fun j _ hj => ?_
  have lt : j < (allOf (κ a)).length := by omega
  simp only [List.getElem_ofFn, run, input, eq]
  simp [List.getElem?_eq_getElem lt, nodup_allOf.idxOf_getElem, hj]

section
variable {n m : ℕ}

/-- The number of bits that have to be saved on one column. -/
def saved (n m : ℕ) : ℕ := n + 2 * m + 4

/-- The length of a compressed column. -/
def compressed (n m : ℕ) : ℕ := 2 * (4 * (m + 1)) ^ 2 * saved n m

/-- The number of strings in the list. -/
abbrev rows (n m : ℕ) : ℕ := compressed n m + saved n m

/-- The bits that describe a list: the witness, the coins of the guess, the number of the column, whether the guess is to
be negated, its compressed mistakes, and the other columns. -/
abbrev ListDescription (n m : ℕ) : Type :=
  (Fin n ⊕ Fin (m + 1)) ⊕ (Fin (m + 1) ⊕ Unit) ⊕ Fin (compressed n m) ⊕ Fin (rows n m) × Fin m

/-- The list with a given description. -/
def rebuild (D : Str n → Str (m + 1) → F2) (d : ListDescription n m → F2) (p : Fin (rows n m) × Fin (m + 1)) : F2 :=
  let i := (unpad fun j => d (.inr (.inl (.inl j)))).length
  let others := orZero fun j => d (.inr (.inr (.inr (p.1, j))))
  if p.2.val = i then
    decompress (rows n m) (4 * (m + 1)) (fun j => d (.inr (.inr (.inl j)))) p.1 + d (.inr (.inl (.inr ()))) +
      D (fun j => d (.inl (.inl j))) (splice i (fun j => others j.val) fun j => d (.inl (.inr j)))
  else others (if p.2.val < i then p.2.val else p.2.val - 1)

/-- A list with no description fools Arthur, whatever the witness. -/
theorem fools_of_no_description {D : Str n → Str (m + 1) → F2} {X : Fin (rows n m) → Str (m + 1)}
    (h : ∀ d, rebuild D d ≠ fun p => X p.1 p.2) (τ : Str n) :
    |(hammingNorm fun k => D τ (X k) : ℝ) - rows n m * (unif (Str (m + 1))).pr (D τ · = 1)| ≤ rows n m / 8 := by
  have many (i z) (c : F2) : (rows n m : ℝ) * (1 / 2 - 1 / (2 * (4 * (m + 1) : ℕ))) <
      hammingNorm fun k => X k i + guess (D τ) i z (X k) + c := not_le.1 fun biased => by
    obtain ⟨mistakes, eq⟩ : ∃ d : Str (compressed n m),
        decompress (rows n m) (4 * (m + 1)) d = fun k => X k i + guess (D τ) i z (X k) + c :=
      exists_decompress (L := compressed n m) (by omega) (Nat.le_add_right _ _) _ biased
    let others (k) (j : Fin m) := orZero (X k) (if j.val < i.val then j.val else j.val + 1)
    refine h (Sum.elim (Sum.elim τ z) (Sum.elim (Sum.elim (pad _ (List.replicate i.val false)) fun _ => c + z i)
      (Sum.elim mistakes fun p => others p.1 p.2))) (funext fun (k, j) => ?_)
    have column : (unpad (pad (m + 1) (List.replicate i.val false))).length = i.val := by
      rw [unpad_pad (by simpa using i.2), List.length_replicate]
    have before : splice i.val (fun j => orZero (others k) j.val) z = splice i.val (X k) z := funext fun j => by
      by_cases lt : j.val < i.val
      · simp [splice, others, orZero, lt, show j.val < m by omega, j.is_le]
      · simp [splice, lt]
    simp only [rebuild, Sum.elim_inl, Sum.elim_inr, column, eq, before]
    rcases lt_trichotomy j.val i.val with lt | same | lt
    · simp [others, orZero, lt, lt.ne, show j.val < m by omega, j.is_le]
    · rw [ite_eq_left same, Fin.ext same]
      exact (by decide : ∀ x z b c : F2, x + (z + b) + c + (c + z) + b = x) _ _ _ _
    · have : j.val - 1 + 1 = j.val := by omega
      simp [others, orZero, lt.not_gt, lt.ne', show j.val - 1 < m by omega, show ¬j.val - 1 < i.val by omega, this, j.is_le]
  refine (fools_of_unpredictable (D τ) X (δ := rows n m * (1 / (2 * (4 * (m + 1) : ℕ)))) fun i z => ?_).trans_eq ?_
  · have total : ((hammingNorm fun k => X k i + guess (D τ) i z (X k)) : ℝ) +
        (hammingNorm fun k => X k i + guess (D τ) i z (X k) + 1) = rows n m := by
      simp only [cast_hammingNorm, ← Finset.sum_add_distrib, ← Nat.cast_add, (by decide : ∀ b : F2, b.val + (b + 1).val = 1)]
      simp
    have zero := many i z 0
    simp only [add_zero] at zero
    exact abs_le.2 ⟨by linarith, by linarith [many i z 1]⟩
  · push_cast
    field_simp
    ring

end

/-- From a verifier one can compute an instance of range avoidance, and from any solution of it a list of coins on which
Arthur accepts each witness as often as on random coins, to within `1 / 8`. -/
theorem exists_generator {α : Type} {e : α → Tree} {n m : α → ℕ} {D : ∀ a, Str (n a) → Str (m a + 1) → F2} (hn : PTime e n)
    (hm : PTime e m) (hD : PTime (ext e fun a => Str (n a) × Str (m a + 1)) fun p => D p.1 p.2.1 p.2.2) :
    ∃ (G : α → Instance) (M : α → ℕ) (coins : ∀ a, List F2 → Fin (M a) → Str (m a + 1)), PTime e G ∧ PTime e M ∧
      PTime (ext e fun _ => List F2) (fun p => coins p.1 p.2) ∧ ∀ a, 0 < M a ∧ ∀ y, Misses (G a).2.run y → ∀ τ,
        |(hammingNorm fun k => D a τ (coins a y k) : ℝ) - M a * (unif (Str (m a + 1))).pr (D a τ · = 1)| ≤ M a / 8 := by
  have hsaved : PTime e fun a => saved (n a) (m a) := by unfold saved; ptime
  have hcompressed : PTime e fun a => compressed (n a) (m a) := by unfold compressed; ptime
  have hrows : PTime e fun a => rows (n a) (m a) := hcompressed.addNat hsaved
  obtain ⟨G, read, hG, hread, outside⟩ := exists_instance (e := e) (F := fun a => rebuild (D a)) (by ptime) (by ptime)
    (by unfold rebuild splice; dsimp only; ptime) fun a => by
      have : saved (n a) (m a) = n a + 2 * m a + 4 := rfl
      simp only [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit,
        Nat.mul_succ, rows]
      omega
  exact ⟨G, _, fun a y k j => read a y (k, j), hG, hrows, by ptime, fun a =>
    ⟨by unfold rows saved; omega, fun y misses => fools_of_no_description (outside a y misses)⟩⟩

end RangeAvoidance
