import MerklePuzzles.Cost.Computes

/-! # Calling a subroutine on an argument that is given by a formula -/

noncomputable section
namespace MerklePuzzles

variable [Scale] [Model] {J X Y Z : ℕ → Type} [∀ N, Stored (X N)] [∀ N, Stored (Y N)] [∀ N, Stored (Z N)] {a b s : ℝ}

-- A bound on a maximum of many exponents is proved for each of them in turn.
macro_rules | `(tactic| exponents) => `(tactic|
  (simp only [zero_add, add_zero, max_self, max_le_iff, le_refl, and_true, true_and, and_self] <;> and_intros <;>
    first | assumption | linarith))

theorem Fast.call {f : ∀ N, X N → Y N} (h : Fast a f) (u : ∀ N, Z N → X N) [hZ : Sized Z s]
    (hu : Local u := by locality) (le : s ≤ a := by exponents) : Fast a fun N z => f N (u N z) :=
  h.comp (hu.fast (hZ.mono le) h.input)

theorem Samples.call {f : ∀ N, X N → Law (Y N)} (h : Samples a f) (u : ∀ N, Z N → X N) [hZ : Sized Z s]
    (hu : Local u := by locality) (le : s ≤ a := by exponents) : Samples a fun N z => f N (u N z) :=
  h.comp (hu.fast (hZ.mono le) h.input)

/-- Making `n ^ o(1)` calls does not change the exponent. -/
theorem Fast.times {f : ∀ N, X N → Y N} (h : Fast a f) (m : ℕ → ℕ) [Param m] [Small m] :
    Fast a fun N (x : Fin (m N) → X N) t => f N (x t) :=
  (h.batch (J := fun N => Fin (m N)) (c := 0)).mono (zero_add a).le

/-- The first entry of an array of truth values that is true. -/
theorem Fast.firstTrue (m : ℕ → ℕ) [Param m] [grows : Grows m b] : Fast b fun N (p : Fin (m N) → Prop) => first p := by
  classical
  have := grows.nonneg
  have found := Fast.first (a := b) (key := fun N (p : Fin (m N) → Prop) i => decide (p i))
    (query := fun N _ (_ : Unit) => true) (Fast.of_local) (Fast.of_local)
  exact (found.step fun N _ found => found ()).of_eq fun N p => by simp

/-- The number of entries of an array of truth values that are true. -/
theorem Fast.countTrue (J : ℕ → Type) [∀ N, Stored (J N)] [∀ N, Numbered (J N)] [Index J] [∀ N, Fintype (J N)]
    [Count J b]
    (p : ∀ N, X N → J N → Prop) [∀ N x j, Decidable (p N x j)] [hX : Sized X s] (hp : Local p := by locality)
    (le : max s b ≤ a := by exponents) : Fast a fun N x => (Finset.univ.filter (p N x)).card :=
  (((Fast.total (I := J)).mono ((le_max_right ..).trans le)).call (fun N x j => if p N x j then 1 else 0)
    (.table (.ite ((hp.comp Local.id.fst).app Local.id.snd) (.param fun _ => 1) (.param fun _ => 0)))
    ((le_max_left ..).trans le)).of_eq fun _ _ => (Finset.card_filter ..).symm

end MerklePuzzles
