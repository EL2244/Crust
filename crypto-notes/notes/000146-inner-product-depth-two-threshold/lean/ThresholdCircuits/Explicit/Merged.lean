import ThresholdCircuits.Explicit.Defs
import ThresholdCircuits.Explicit.IntegerRank
import ThresholdCircuits.Explicit.Power

/-!
# Drawing two bundles merged

A tensor on the four ends of a crossing that has low rank across `ab | cd` can be drawn with the two bundles merged in
the middle. The same is true of the parts of a power of a sum of such tensors.
-/

noncomputable section

namespace ThresholdCircuits

open Finset Shared

variable {V : Type} {m₁ m₂ : ℕ}

theorem merged_mono {n₁ n₂ r r' : ℕ} (h₁ : m₁ ≤ n₁) (h₂ : m₂ ≤ n₂) (h : r ≤ r') (a b c d o o' : V) :
    merged m₁ m₂ r a b c d o o' ≤ merged n₁ n₂ r' a b c d o o' := by
  refine add_le_add (add_le_add ?_ ?_) ?_ <;> exact nsmul_le_nsmul_left (Multiset.zero_le _) ‹_›

/-- `m₁` wires from `a` to `c`, and `m₂` wires from `b` to `d`. -/
def twoBundles (m₁ m₂ : ℕ) (a b c d : V) : Fin m₁ ⊕ Fin m₂ → V × V := Sum.elim (fun _ => (a, c)) fun _ => (b, d)

/-- The statistics of a summand of the crossing identity: the constant 1, and its ranks in the two directions. -/
def rankStat {O : Type} (rank : O → Bool → ℕ) (j : O) (k : Option Bool) : ℕ := k.elim 1 (rank j)

theorem rankStat_lt {O : Type} {rank : O → Bool → ℕ} {ρ : ℕ} (hρ : 1 ≤ ρ) (h : ∀ j s, rank j s < 2 ^ ρ) (j : O) :
    ∀ k, rankStat rank j k < 2 ^ ρ :=
  Option.rec (Nat.one_lt_two_pow (by omega)) (h j)

variable [DecidableEq V]

theorem within_merged (m₁ m₂ r : ℕ) (a b c d o o' : V) : Within (merged m₁ m₂ r a b c d o o') {a, b, c, d, o, o'} := by
  refine .add (.add (.nsmul ?_ _) (.nsmul ?_ _)) (.nsmul ?_ _) <;> simp [Within, -Prod.forall]

theorem connects_merged (a b c d o o' : V) : Connects (merged 1 1 1 a b c d o o') {a, b, c, d, o, o'} := by
  intro f h
  have middle : f o' = f o := (h (o, o') (by simp [merged])).symm
  have all : ∀ u ∈ ({a, b, c, d, o, o'} : Finset V), f u = f o := by
    simp only [mem_insert, mem_singleton, forall_eq_or_imp, forall_eq, true_and]
    exact ⟨h (a, o) (by simp [merged]), h (b, o) (by simp [merged]), (h (c, o') (by simp [merged])).trans middle,
      (h (d, o') (by simp [merged])).trans middle, middle⟩
  exact fun u hu v hv => (all u hu).trans (all v hv).symm

/-- A tensor of low rank across `ab | cd` can be drawn with the two bundles merged. -/
theorem Net.merged {F : Bits m₁ × Bits m₂ → Bits m₁ × Bits m₂ → ℤ} {r : ℕ} (h : (Matrix.of F).rank ≤ 2 ^ r)
    (a b c d o o' : V) :
    ∃ cost, Net {a, b, c, d, o, o'} (endLoc (twoBundles m₁ m₂ a b c d)) (merged m₁ m₂ r a b c d o o') cost fun x =>
      F (fun i => x (.inl (.inl i)), fun i => x (.inl (.inr i)))
        (fun i => x (.inr (.inl i)), fun i => x (.inr (.inr i))) := by
  obtain ⟨f, g, e⟩ := exists_sum_mul_of_rank_le h
  obtain ⟨_, middle⟩ := Net.of_rank (loc := endLoc fun _ : Fin m₁ ⊕ Fin m₂ => (o, o')) (p := o) (q := o')
    (fun k x => f (fun i => x (.inl (.inl i)), fun i => x (.inl (.inr i))) k)
    (fun k x => g k (fun i => x (.inr (.inl i)), fun i => x (.inr (.inr i))))
    (fun k x x' h => by simp only [fun w => h (.inl w) rfl]) fun k x x' h => by simp only [fun w => h (.inr w) rfl]
  replace middle := middle.mono (S' := {a, b, c, d, o, o'}) (by simp [insert_subset_iff]) le_rfl le_rfl
  refine ⟨_, ((middle.move_legs ?_ ?_).mono subset_rfl (le_of_eq ?_) le_rfl).congr fun x => e _ _⟩
  · rintro ((_ | _) | (_ | _)) <;> simp [endLoc, twoBundles]
  · rintro (_ | _) <;> simp [endLoc]
  · simp only [loadOf, Fintype.sum_sum_type, endLoc, twoBundles, Sum.elim_inl, Sum.elim_inr, sum_const, card_univ,
      Fintype.card_fin, ThresholdCircuits.merged, Multiset.insert_eq_cons, ← Multiset.singleton_add, nsmul_add]
    abel

/-- A gadget whose terms are drawn with merged bundles has powers that are drawn in the same way. Each of the five
bundles needs `16 ρ` more bits for each copy. -/
theorem power_merged {ι O : Type} [Fintype O] {loc : ι → V} {T : O → (ι → Bool) → ℤ} {ρ : ℕ} {rank : O → Bool → ℕ}
    (side : Bool) {a b c d o o' : V} (hρ : 1 ≤ ρ) (hO : Fintype.card O ≤ 2 ^ ρ) (hr : ∀ j s, rank j s < 2 ^ ρ)
    (net : ∀ j, ∃ cost, Net {a, b, c, d, o, o'} loc (merged m₁ m₂ (rank j side) a b c d o o') cost (T j)) :
    ∃ budget : Budget, ∀ N n, n ≤ N → ∀ j : Fin n → O,
      Net {a, b, c, d, o, o'} (fun p => loc p.2)
        (merged (n * m₁ + 16 * ρ * n) (n * m₂ + 16 * ρ * n) (∑ i, rank (j i) side + 16 * ρ * n) a b c d o o')
        (budget.cost 1 N) (powerPart (rankStat rank) T (Fin n) (∑ i, rankStat rank (j i))) := by
  let wires (k : Option Bool) : Load V :=
    k.elim (merged m₁ m₂ 0 a b c d o o') fun s => (if s = side then 1 else 0) • {(o, o')}
  have load (x : Option Bool → ℕ) :
      ∑ k, x k • wires k = merged (x none * m₁) (x none * m₂) (x (some side)) a b c d o o' := by
    rw [Fintype.sum_option, Fintype.sum_eq_single side fun s hs => by simp [wires, hs]]
    simp only [wires, merged, Option.elim, ite_true, one_nsmul, zero_nsmul, add_zero, nsmul_add, smul_smul]
  have gadget : IsGadget (rankStat rank) T {a, b, c, d, o, o'} loc wires (merged 1 1 1 a b c d o o') ρ :=
    { card_le := hO
      stat_lt := rankStat_lt hρ hr
      net := fun j => by simpa only [load, rankStat, Option.elim, one_mul] using net j
      wires_within := Option.rec (within_merged m₁ m₂ 0 a b c d o o') fun _ =>
        .nsmul (by simp [Within, -Prod.forall]) _
      tree_within := within_merged 1 1 1 a b c d o o'
      connects := connects_merged a b c d o o'
      nonempty := by simp }
  obtain ⟨H, s, m, hs, hm, power⟩ := gadget.power
  refine ⟨⟨H, s, m, hs, hm⟩, fun N n hn j => ?_⟩
  have index : 2 * Fintype.card (Fin n) * (ρ + Fintype.card (Option Bool) * (ρ + 1)) ≤ 16 * ρ * n := by
    simp only [Fintype.card_fin, Fintype.card_option, Fintype.card_bool]
    linarith [Nat.mul_le_mul_right n hρ, Nat.zero_le n]
  refine (power N (Fin n) (by simpa [sq] using hn.trans (Nat.le_mul_self N)) _).mono subset_rfl ?_
    ⟨by simpa using Nat.mul_le_mul_left H hn, le_rfl, le_rfl⟩
  refine (add_le_add (load _).le (nsmul_le_nsmul_left (Multiset.zero_le _) index)).trans_eq ?_
  simp only [merged, Finset.sum_apply, rankStat, Option.elim, sum_const, card_univ, Fintype.card_fin, smul_eq_mul,
    mul_one, one_nsmul, nsmul_add, add_nsmul]
  abel

end ThresholdCircuits
