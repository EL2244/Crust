import Shared.Complexity.DataMovement.Median
import Shared.Complexity.DataMovement.Superconcentrator
import Shared.Complexity.DataMovement.Search

/-!
# Sorting with `O(log n)` gates for each bit

The sorting network of Ajtai, Komlós and Szemerédi gives this bound. For a circuit, which may look at the digits of the keys,
there is a much simpler way, as Asharov, Lin and Shi observed: find the median, move the smaller and the larger half apart
with a superconcentrator, and sort both halves. Each level has linear size.
-/

noncomputable section
namespace Complexity
open Finset
set_option synthInstance.maxSize 1024

section
variable {n k : ℕ} {X Y : Type}

/-- If exactly half of a list of distinct items is marked, then `gather` lists the marked items, each once. -/
def GathersHalf (gather : (Fin (n + n) → Bool) × (Fin (n + n) → X) → Fin n → X) : Prop :=
  ∀ m x, marks m = n → Function.Injective x → ∃ φ : Fin n ↪ Fin (n + n), (∀ j, m (φ j)) ∧ gather (m, x) = fun j => x (φ j)

/-- Let the first half of the places be the receivers. -/
theorem Delivers.exists_gathersHalf [Bits X] {size : ℕ} (h : Delivers X (∅ : Finset (Fin (n + n) × Fin (n + n))) size) :
    ∃ gather, GathersHalf (n := n) (X := X) gather ∧ HasCirc gather size := by
  obtain ⟨f, circuit, delivers⟩ := h
  let firstHalf (j : Fin (n + n)) : Bool := j < n
  refine ⟨_, fun m x half distinct => ?_,
    IsProj.comp_circ (g := fun (y : Fin (n + n) → X) j => y (Fin.castAdd n j)) (by fun_prop)
      (circuit.comp_proj (f := fun z : _ × _ => (z.1, firstHalf, z.2)) (by fun_prop))⟩
  have arrives (i : {i // m i}) : ∃ j : Fin n, f (m, firstHalf, x) (Fin.castAdd n j) = x i := by
    obtain ⟨j, first, eq⟩ :=
      delivers m firstHalf (by rw [half, marks_fin_add]; simp [firstHalf, marks]) (by simp [Apart]) x i i.2
    exact ⟨⟨j, of_decide_eq_true first⟩, eq⟩
  choose place eq using arrives
  have bijective : Function.Bijective place := (Fintype.bijective_iff_injective_and_card _).2
    ⟨fun i j same => Subtype.ext (distinct (by rw [← eq, ← eq, same])),
      by rw [Fintype.card_subtype, Fintype.card_fin]; exact half⟩
  let σ := Equiv.ofBijective place bijective
  refine ⟨⟨fun j => σ.symm j, Subtype.val_injective.comp σ.symm.injective⟩, fun j => (σ.symm j).2, funext fun j => ?_⟩
  exact (congrArg (fun j => f (m, firstHalf, x) (Fin.castAdd n j)) (σ.apply_symm_apply j).symm).trans (eq _)

/-- Sort the smaller half and the larger half, and put them one after the other. -/
theorem IsSorter.double {sort : (Fin n → (Fin k → F2) × Y) → Fin n → (Fin k → F2) × Y} (sorter : IsSorter sort) {gather}
    (gathers : GathersHalf (n := n) gather) {small : (Fin (n + n) → Fin k → F2) → Fin (n + n) → Bool}
    (median : ∀ x, Function.Injective x → marks (small x) = n ∧ ∀ i j, small x i → small x j = false → num (x i) < num (x j)) :
    IsSorter fun x => Fin.append (sort (gather (small fun i => (x i).1, x)))
      (sort (gather (fun j => !small (fun i => (x i).1) j, x))) := by
  intro x distinct
  obtain ⟨half, separated⟩ := median _ distinct
  dsimp only
  generalize small (fun i => (x i).1) = m at half separated
  have otherHalf : (marks fun j => !m j) = n := by
    have := card_filter_add_card_filter_not (s := univ) fun i => m i = true
    simp only [marks, Bool.not_eq_true', Bool.not_eq_true, card_univ, Fintype.card_fin] at this half ⊢
    omega
  have sortedHalf {m : Fin (n + n) → Bool} (half : marks m = n) : ∃ φ : Fin n → Fin (n + n),
      (∀ j, m (φ j)) ∧ (∀ j, sort (gather (m, x)) j = x (φ j)) ∧ StrictMono fun j => num (x (φ j)).1 := by
    obtain ⟨φ, marked, gathered⟩ := gathers m x half (Function.Injective.of_comp (f := Prod.fst) distinct)
    obtain ⟨π, permuted, sorted⟩ := sorter (fun j => x (φ j)) (distinct.comp φ.injective)
    exact ⟨fun j => φ (π j), fun j => marked _, gathered ▸ permuted,
      sorted.strictMono_of_injective (num_injective.comp (distinct.comp (φ.injective.comp π.injective)))⟩
  obtain ⟨φ, small, low, lowSorted⟩ := sortedHalf half
  obtain ⟨ψ, large, high, highSorted⟩ := sortedHalf otherHalf
  have sorted : StrictMono fun i => num (x (Fin.append φ ψ i)).1 := fun i j (lt : i.val < j.val) => by
    induction i using Fin.addCases <;> induction j using Fin.addCases <;>
      simp only [Fin.append_left, Fin.append_right, Fin.val_castAdd, Fin.val_natAdd] at lt ⊢
    · exact lowSorted lt
    · exact separated _ _ (small _) (by simpa using large _)
    · omega
    · exact highSorted (Nat.lt_of_add_lt_add_left lt)
  have injective : Function.Injective (Fin.append φ ψ) := .of_comp (f := fun i => num (x i).1) sorted.injective
  refine ⟨.ofBijective _ (Finite.injective_iff_bijective.1 injective), fun i => ?_, sorted.monotone⟩
  change _ = x (Fin.append φ ψ i)
  induction i using Fin.addCases <;> simp only [Fin.append_left, Fin.append_right, low, high]

end

/-- **Sorting** `2 ^ r` items by distinct keys takes `O(r)` gates for each bit. -/
theorem exists_hasCirc_sorter : ∃ K, ∀ (r k : ℕ) (Y : Type) [Bits Y],
    ∃ sort, IsSorter (n := 2 ^ r) (k := k) (Y := Y) sort ∧ HasCirc sort (K * (r * 2 ^ r * (r + k + len Y))) := by
  obtain ⟨K, delivers⟩ := exists_delivers
  refine ⟨2 * K + 448, fun r k Y _ => ?_⟩
  induction r with
  | zero =>
    exact ⟨fun x => x, fun x _ => ⟨1, fun _ => rfl, fun i j _ => by rw [show i = j from Fin.ext (by omega)]⟩, IsProj.id.hasCirc⟩
  | succ r ih =>
    have gathering := delivers (r + 1) ((Fin k → F2) × Y)
    have selecting := exists_hasCirc_smallest k (Nat.pow_lt_pow_succ (n := r) one_lt_two)
    rw [Nat.two_pow_succ] at gathering selecting ⊢
    generalize 2 ^ r = n at ih gathering selecting
    obtain ⟨sort, sorter, sorting⟩ := ih
    obtain ⟨gather, gathers, gathering⟩ := gathering.exists_gathersHalf
    obtain ⟨small, selecting, median⟩ := selecting
    have smaller := selecting.comp_proj (f := fun (x : Fin (n + n) → (Fin k → F2) × Y) i => (x i).1) (by fun_prop)
    have negation : HasCirc (fun (m : Fin (n + n) → Bool) j => !m j) _ :=
      .pi_const fun j => (HasCirc.table not).comp_proj (by fun_prop)
    have low := sorting.comp (gathering.comp (smaller.prodMk (IsProj.id.hasCirc (s := 0))))
    have high := sorting.comp (gathering.comp ((negation.comp smaller).prodMk (IsProj.id.hasCirc (s := 0))))
    refine ⟨_, sorter.double gathers median, ((IsProj.id.fst.append IsProj.id.snd).comp_circ (low.prodMk high)).mono ?_⟩
    clear * -
    simp only [len_prod, len_fun, len_F2, len_bool, Fintype.card_fin, Fintype.card_bool]
    grind

/-- **As many look-ups as a database has words** take `O(v)` gates for each bit, where `v` is the length of an address. -/
theorem exists_hasCirc_lookups : ∃ C, ∀ v w : ℕ,
    HasCirc (fun (x : ((Fin v → F2) → Fin w → F2) × (Fin (2 ^ v) → Fin v → F2)) i => x.1 (x.2 i))
      (C * ((v + 1) * 2 ^ v * (v + w + 1))) := by
  obtain ⟨K, sorters⟩ := exists_hasCirc_sorter
  choose sort sorter sorting using fun a : ℕ × ℕ =>
    sorters (a.1 + 1) (a.1 + 1 + a.1) ((Fin (a.1 + 1) → F2) × Record a.1 (Fin a.2))
  -- Searching was reduced to sorting for circuits that a machine writes, so we hand the machine the sorting circuits.
  have parameters {e : ℕ × ℕ → Tree} (code : PTree e (budgetOn enc Prod.fst)) :
      (PTime e fun a => a) ∧ (PTime e fun a => 2 ^ a.1) ∧ PTime e fun a => 2 ^ (a.1 + 1) :=
    have power : PTime e fun a => 2 ^ a.1 := code.snd
    ⟨code.fst, power, power.mulNat (.const 2)⟩
  obtain ⟨_, _, _⟩ := parameters .self
  obtain ⟨advice, code, written⟩ :=
    exists_uCirc_of_hasCirc (e := budgetOn enc Prod.fst) (by ptime) (by ptime) (PTime.pbound (by ptime)) sorting
  obtain ⟨both, power, double⟩ := parameters code
  obtain ⟨C, searching⟩ := (written.bigO.search (B := fun a => Fin a.2) sorter double power power both.fst.succ both.fst
    (by ptime) (fun a => (Nat.two_pow_succ _).ge) fun _ => le_rfl).hasCirc
  refine ⟨C * (10 * K + 3), fun v w => (((searching (v, w)).comp_proj
    (f := fun x : ((Fin v → F2) → Fin w → F2) × (Fin (2 ^ v) → Fin v → F2) =>
      (fun j : Fin (2 ^ v) => (bin v j, x.1 (bin v j)), x.2)) (by fun_prop)).congr fun x => funext fun i => ?_).mono ?_⟩
  · exact (Record.search_eq (value := x.1) (fun _ => rfl) ⟨⟨num (x.2 i), num_lt _⟩, bin_num _⟩).symm
  · rw [mul_assoc C]
    refine Nat.mul_le_mul_left C ?_
    have pos := Nat.two_pow_pos v
    clear * - pos
    simp only [len_prod, len_fun, len_F2, Fintype.card_fin, pow_succ]
    generalize 2 ^ v = n at pos
    grind

end Complexity
