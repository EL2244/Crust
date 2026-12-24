import LpnToLwe.Circuits.Reader

/-!
# Gates that identify a value by many tests

The determinant reader and the matching reader use the same gate. An unknown `G(y)` lies in a finite group, and its
images under many homomorphisms, the *tests*, are known. Each candidate `c` gets the gate `[G(y) = c]`, with one check
for each test. The check fails if `c` is wrong and yet passes the test, and that can happen for only a few tests.
-/

noncomputable section
namespace LpnToLwe
open Finset

variable {R Y K K' : Type} [CommRing R] {V : Submodule R (Y → R)} {h j n : ℕ}

/-- Whatever is determined by a known function is known. -/
theorem Known.of_determined [Finite Y] {f : Y → K} {g : Y → K'} (known : Known V f)
    (determines : g.FactorsThrough f) : Known V g := fun k => by
  simpa only [determines.extend_apply] using known.comp (f.extend g fun _ => k) k

/-- A chain of `n` circuits, each of which leads from one goal to the goal before it in the list. -/
theorem Pricing.Builds.descend {P : Pricing Y} {m : ℕ} (A : ℕ → Submodule R (Y → R) → Prop)
    (start : ∀ V' ≥ V, A n V') (step : ∀ k < n, ∀ V, A (k + 1) V → P.Builds V m (A k)) : P.Builds V (n * m) (A 0) := by
  induction n generalizing A with
  | zero => exact .done start
  | succ n ih =>
    rw [Nat.succ_mul]
    exact (ih (fun k => A (k + 1)) start fun k hk => step (k + 1) (by omega)).andThen fun V _ => step 0 (by omega) V

/-- Balanced sets of gates with `h` checks and order `j`, at the price of 1 for each gate. -/
abbrev balancedGates (h j : ℕ) : Pricing Y := (Pricing.fitting h j).balanced

/-- If each non-zero element vanishes under at most `j` of the tests, then one gate of order `j` for each candidate
makes `G` known. The failing checks of the candidate `c` depend only on `G(y) - c`, so these gates are balanced. -/
theorem known_of_tests {C A : Type} [AddCommGroup C] [Fintype C] [AddCommGroup A] [DecidableEq A]
    (test : Fin h → C →+ A) (few : ∀ c ≠ 0, #{i | test i c = 0} ≤ j) (G : Y → C)
    (known : ∀ i, Known V fun y => test i (G y)) : (balancedGates h j).Builds V (Fintype.card C) (Known · G) := by
  classical
  let failing (δ : C) : Finset ℕ := if δ = 0 then ∅ else image Fin.val {i | test i δ = 0}
  let gate (c : C) : Gate Y := ⟨fun y => G y = c, h, fun y => failing (G y - c)⟩
  have checked (c : C) : (gate c).IsChecked V := fun i hi => by
    convert known ⟨i, hi⟩ (test ⟨i, hi⟩ c) using 2 with y
    by_cases right : G y = c
    · simp [gate, failing, right]
    · have : i ∈ failing (G y - c) ↔ test ⟨i, hi⟩ (G y) = test ⟨i, hi⟩ c := by
        simp only [failing, ite_eq_right (sub_ne_zero.2 right)]
        exact (Fin.val_injective.mem_finset_image (a := (⟨i, hi⟩ : Fin h))).trans (by simp [sub_eq_zero])
      simp [gate, right, this]
  have order (δ : C) : #(failing δ) ≤ j := by
    simp only [failing]
    split_ifs with zero
    exacts [j.zero_le, card_image_le.trans (few δ zero)]
  have balanced (y : Y) : failures (univ.toList.map gate) y = (univ.val.map failing).filter Finset.Nonempty := by
    rw [← Multiset.map_univ_val_equiv (.subLeft (G y)), Multiset.map_map, ← coe_toList, failures, List.map_map]
    rfl
  exact ⟨univ.toList.map gate, _, le_rfl,
    isCircuit_of_isChecked (List.forall_mem_map.2 fun c _ => by simpa using checked c),
    ⟨⟨by simp, List.forall_mem_map.2 fun c _ => ⟨le_rfl, fun y => order _⟩⟩,
      fun y y' => (balanced y).trans (balanced y').symm⟩,
    fun V' le c => le (wire_mem_extend (g := gate c) (List.mem_map_of_mem (by simp)))⟩

/-- Gates that make each bit known together with each of the maps are a reader. -/
theorem exists_linearReader {F B A : Type} [Fintype F] [Nonempty F] [Fintype B] [DecidableEq B] [AddCommGroup A]
    [Fintype A] (f : F → B → A) (reads : (balancedGates h j).Builds (linearForms R f) n
      fun V => ∀ r i, Known V fun y => (linearMap (f i) y, y r)) :
    ∃ ρ : LinearReader R B A,
      ρ.toReader.size ≤ Fintype.card F * Fintype.card A + n ∧ ρ.toReader.Fits h j ∧ Balanced ρ.gates := by
  obtain ⟨gs, m, le, circuit, ⟨⟨rfl, fits⟩, balanced⟩, goal⟩ := reads
  refine ⟨{ Map := F, map := f, gates := gs, isCircuit := circuit, reads := fun i r => goal _ le_rfl r i },
    ?_, fits, balanced⟩
  exact Nat.add_le_add (Fintype.card_prod F A).le le

end LpnToLwe
