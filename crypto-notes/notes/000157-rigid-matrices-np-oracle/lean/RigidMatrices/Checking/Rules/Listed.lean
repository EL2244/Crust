import RigidMatrices.Checking.Rules.Matrices
import RigidMatrices.Checking.SparseMatrix

/-!
# Computing with sparse matrices

A row is handled as a list of terms, each a column and a value, and terms in the same column add up. Sums concatenate
lists and products multiply their lengths. A statement about the nonzero entries is checked only at the listed
positions. The entries are vectors of polylogarithmic length over a fixed finite ring.
-/

noncomputable section

namespace RigidMatrices

open Finset Matrix

variable {Γ Δ : Type} [Context Γ] [Context Δ] {K : Type} [CommRing K] [Data K] {N n a b e τ : Γ → ℕ}

/-- The verifier knows `G` as about `2 ^ a` terms for each row. -/
structure Listed (a : Γ → ℕ) (G : ∀ γ, Square (N γ) (Fin (n γ) → K)) : Prop where
  order : Accessible N
  points : Accessible n
  few : Polylog n
  terms : ∃ (τ : Γ → ℕ) (column : ∀ γ, Fin (N γ) → Fin (τ γ) → Fin (N γ))
    (value : ∀ γ, Fin (N γ) → Fin (τ γ) → Fin (n γ) → K),
    Accessible τ ∧ HasExponent a τ ∧ Accessible column ∧ Accessible value ∧
      ∀ γ u v, G γ u v = ∑ i, if column γ u i = v then value γ u i else 0

namespace Listed

variable {G H : ∀ γ, Square (N γ) (Fin (n γ) → K)}

theorem congr (h : Listed a G) (same : ∀ γ, H γ = G γ) : Listed a H := (funext same : H = G) ▸ h

theorem mono (h : Listed a G) (le : ∀ γ, a γ ≤ b γ) : Listed b G :=
  have ⟨τ, column, value, hτ, size, rest⟩ := h.terms
  ⟨h.order, h.points, h.few, τ, column, value, hτ, size.mono le, rest⟩

theorem comp (h : Listed a G) (g : Δ → Γ) (hg : Accessible g)
    (order : ∀ x, logOrder (g x) = logOrder x := by exact fun _ => rfl) : Listed (fun x => a (g x)) fun x => G (g x) :=
  have ⟨_, _, _, hτ, size, hcolumn, hvalue, same⟩ := h.terms
  ⟨h.order.comp g hg order, h.points.comp g hg order, h.few.comp g order, _, _, _, hτ.comp g hg order,
    size.comp g order, hcolumn.comp g hg order, hvalue.comp g hg order, fun x => same (g x)⟩

/-- The terms may be indexed by anything that a loop can run through. -/
theorem of_terms {ι : Γ → Type} [∀ γ, Data (ι γ)] [∀ γ, Word (ι γ)] [∀ γ, Fintype (ι γ)]
    (column : ∀ γ, Fin (N γ) → ι γ → Fin (N γ)) (value : ∀ γ, Fin (N γ) → ι γ → Fin (n γ) → K)
    (hι : Enumerated .polylog τ ι) (size : HasExponent a τ)
    (same : ∀ γ u v, G γ u v = ∑ i, if column γ u i = v then value γ u i else 0) (hN : Accessible N := by checkable)
    (hn : Accessible n := by checkable) (few : Polylog n := by checkable) (hcolumn : Accessible column := by checkable)
    (hvalue : Accessible value := by checkable) : Listed a G := by
  obtain ⟨hτ, nth, onto, hnth⟩ := hι
  exact ⟨hN, hn, few, τ, fun γ u i => column γ u (nth γ i), fun γ u i => value γ u (nth γ i), hτ, size, by checkable,
    by checkable, fun γ u v => (same γ u v).trans ((onto γ).sum_comp _).symm⟩

variable [Word K] [Finite K]

/-- A matrix whose entries can be looked up, and whose nonzero entries have known places in lists. -/
theorem of_places {column : ∀ γ, Fin (N γ) → Fin (τ γ) → Fin (N γ)} {place : ∀ γ, Fin (N γ) → Fin (N γ) → Fin (τ γ)}
    (listed : ∀ γ u v, G γ u v ≠ 0 → column γ u (place γ u v) = v) (size : HasExponent a τ) (hτ : Accessible τ)
    (hcolumn : Accessible column) (hplace : Accessible place) (hG : Accessible G) (hN : Accessible N)
    (hn : Accessible n) (few : Polylog n) : Listed a G := by
  refine of_terms column (fun γ u i => if place γ u (column γ u i) = i then G γ u (column γ u i) else 0) (.fin hτ) size
    fun γ u v => ?_
  rw [sum_eq_single (place γ u v) (fun i _ ne => by grind) (by simp)]
  have := listed γ u v
  grind

/-- A matrix that vanishes outside the listed positions of `S`. -/
theorem of_support {R : Γ → Type} [∀ γ, Data (R γ)] [∀ γ, Zero (R γ)] {S : ∀ γ, SparseMatrix (τ γ) (N γ) (N γ) (R γ)}
    (zeros : ∀ γ u v, (S γ).toMatrix u v = 0 → G γ u v = 0) (size : HasExponent a τ) (hτ : Accessible τ)
    (hS : Accessible S) (hG : Accessible G) (hN : Accessible N) (hn : Accessible n) (few : Polylog n) : Listed a G :=
  of_places (column := fun γ => (S γ).column) (place := fun γ => (S γ).place)
    (fun γ u v ne => (S γ).column_place (mt (zeros γ u v) ne)) size hτ (by checkable) (by checkable) hG hN hn few

@[checkable] theorem toMatrix {S : ∀ γ, SparseMatrix (τ γ) (N γ) (N γ) (Fin (n γ) → K)} (size : HasExponent a τ)
    (hτ : Accessible τ) (hS : Accessible S) (hN : Accessible N) (hn : Accessible n) (few : Polylog n) :
    Listed a fun γ => (S γ).toMatrix := of_support (fun _ _ _ h => h) size hτ hS (by checkable) hN hn few

/-- One entry in each row. -/
@[checkable] theorem single {π : ∀ γ, Fin (N γ) → Fin (N γ)} {d : ∀ γ, Fin (N γ) → Fin (n γ) → K}
    (hπ : Accessible fun γ u => π γ u) (hd : Accessible fun γ u => d γ u) (hN : Accessible N) (hn : Accessible n)
    (few : Polylog n) : Listed (fun _ => 0) fun γ => Matrix.of fun u v => if v = π γ u then d γ u else 0 :=
  of_terms (ι := fun _ => Fin 1) (fun γ u _ => π γ u) (fun γ u _ => d γ u) (.fin .const) (.zero .const) fun _ _ _ => by
    simp [eq_comm]

@[checkable] theorem diagonal {d : ∀ γ, Fin (N γ) → Fin (n γ) → K} (hd : Accessible d) (hN : Accessible N)
    (hn : Accessible n) (few : Polylog n) : Listed (fun _ => 0) fun γ => Matrix.diagonal (d γ) :=
  (single (π := fun _ u => u) (by checkable) hd hN hn few).congr fun _ => Matrix.ext fun _ _ => by
    simp [diagonal_apply, eq_comm]

@[checkable] theorem one (hN : Accessible N) (hn : Accessible n) (few : Polylog n) :
    Listed (fun _ => 0) fun γ => (1 : Square (N γ) (Fin (n γ) → K)) :=
  diagonal (d := fun _ _ => 1) (by checkable) hN hn few

@[checkable] theorem zero (hN : Accessible N) (hn : Accessible n) (few : Polylog n) :
    Listed (fun _ => 0) fun γ => (0 : Square (N γ) (Fin (n γ) → K)) :=
  (diagonal (d := fun _ _ => 0) (by checkable) hN hn few).congr fun _ => diagonal_zero.symm

@[checkable] theorem add (hG : Listed a G) (hH : Listed b H) :
    Listed (fun γ => max (a γ) (b γ)) fun γ => G γ + H γ := by
  obtain ⟨hN, hn, few, τ, column, value, hτ, size, hcolumn, hvalue, same⟩ := hG
  obtain ⟨τ', column', value', hτ', size', hcolumn', hvalue', same'⟩ := hH.terms
  exact of_terms (fun γ u i => Sum.elim (column γ u) (column' γ u) i) (fun γ u i => Sum.elim (value γ u) (value' γ u) i)
    (.sum (.fin hτ) (.fin hτ')) (size.add size') fun γ u v => by
      rw [Matrix.add_apply, same, same', Fintype.sum_sum_type]
      rfl

@[checkable] theorem mul (hG : Listed a G) (hH : Listed b H) : Listed (fun γ => a γ + b γ) fun γ => G γ * H γ := by
  obtain ⟨hN, hn, few, τ, column, value, hτ, size, hcolumn, hvalue, same⟩ := hG
  obtain ⟨τ', column', value', hτ', size', hcolumn', hvalue', same'⟩ := hH.terms
  refine of_terms (ι := fun γ => Fin (τ γ) × Fin (τ' γ)) (fun γ u i => column' γ (column γ u i.1) i.2)
    (fun γ u i => value γ u i.1 * value' γ (column γ u i.1) i.2) (.prod (.fin hτ) (.fin hτ'))
    (size.mul size') fun γ u v => ?_
  simp only [Matrix.mul_apply, same, Finset.sum_mul, Fintype.sum_prod_type]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  simp only [ite_mul, zero_mul, sum_ite_eq, mem_univ, ite_true]
  simp only [same', Finset.mul_sum, mul_ite, mul_zero]

@[checkable] theorem smul {c : ∀ γ, Fin (n γ) → K} (hG : Listed a G) (hc : Accessible c) :
    Listed a fun γ => c γ • G γ := by
  obtain ⟨hN, hn, few, τ, column, value, hτ, size, hcolumn, hvalue, same⟩ := hG
  exact of_terms column (fun γ u i => c γ * value γ u i) (.fin hτ) size fun γ u v => by
    simp only [Matrix.smul_apply, smul_eq_mul, same, Finset.mul_sum, mul_ite, mul_zero]

@[checkable] theorem const_smul {c : Γ → K} (hG : Listed a G) (hc : Accessible c) : Listed a fun γ => c γ • G γ :=
  hG.smul (c := fun γ _ => c γ) (by checkable [hG.points])

@[checkable] theorem neg (hG : Listed a G) : Listed a fun γ => -G γ :=
  (hG.const_smul (c := fun _ => -1) .const).congr fun _ => by simp

@[checkable] theorem sub (hG : Listed a G) (hH : Listed b H) : Listed (fun γ => max (a γ) (b γ)) fun γ => G γ - H γ :=
  (hG.add hH.neg).congr fun _ => sub_eq_add_neg _ _

/-- A sum of polylogarithmically many matrices. Each list is padded to the total length of all of them. -/
@[checkable] theorem sum {ι : Γ → Type} [∀ γ, Data (ι γ)] [∀ γ, Word (ι γ)] [∀ γ, Fintype (ι γ)] {k : Γ → ℕ}
    {a' : (Σ γ, ι γ) → ℕ} {G : ∀ γ, ι γ → Square (N γ) (Fin (n γ) → K)} (hι : Enumerated .polylog k ι)
    (short : Polylog k) (index : Guessable .polylog ι) (hG : Listed a' fun x => G x.1 x.2) (le : ∀ x, a' x ≤ a x.1)
    (hN : Accessible N) (hn : Accessible n) (few : Polylog n) : Listed a fun γ => ∑ i, G γ i := by
  obtain ⟨τ, column, value, hτ, ⟨c, size⟩, hcolumn, hvalue, same⟩ := (hG.mono le).terms
  have total : HasExponent a fun γ => ∑ i, τ ⟨γ, i⟩ := (short.mul_left (AtMost.refl.absorb c)).of_le _ fun γ => by
    obtain ⟨nth, onto, -⟩ := hι.list
    rw [← (onto γ).sum_comp]
    exact (sum_le_sum fun i _ => size ⟨γ, nth γ i⟩).trans (by simp)
  refine of_terms (ι := fun γ => ι γ × Fin (∑ i, τ ⟨γ, i⟩))
    (fun γ u i => if h : i.2.1 < τ ⟨γ, i.1⟩ then column ⟨γ, i.1⟩ u ⟨i.2, h⟩ else u)
    (fun γ u i => if h : i.2.1 < τ ⟨γ, i.1⟩ then value ⟨γ, i.1⟩ u ⟨i.2, h⟩ else 0) (hι.prod (.fin (by checkable)))
    (short.mul_left total) fun γ u v => ?_
  rw [Matrix.sum_apply, Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => (same ⟨γ, i⟩ u v).trans ?_
  have le : τ ⟨γ, i⟩ ≤ ∑ i, τ ⟨γ, i⟩ := single_le_sum (f := fun i => τ ⟨γ, i⟩) (fun _ _ => Nat.zero_le _) (mem_univ i)
  refine Fintype.sum_of_injective (Fin.castLE le) (Fin.castLE_injective le) _ _ (fun j out => ?_) fun j => by simp
  have : ¬ j.1 < τ ⟨γ, i⟩ := fun lt => out ⟨⟨j, lt⟩, rfl⟩
  simp [this]

end Listed

end RigidMatrices
