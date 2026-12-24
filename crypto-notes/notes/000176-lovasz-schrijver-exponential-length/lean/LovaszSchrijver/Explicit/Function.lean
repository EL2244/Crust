import LovaszSchrijver.Circuits.LowerBound
import LovaszSchrijver.Explicit.Expander
import Shared.Complexity.PolyTime.Search.Elimination
import Shared.Complexity.PolyTime.Search.Numbering

/-!
# The explicit function of Theorem 1.2

For `m` input bits, take the largest Margulis graph that has at most `m` vertex equations, and let the bits run through its
equations, starting again at the end. The function says that the chosen equations have no common solution. Gaussian
elimination decides this in polynomial time. An equation reads one entry at each of the eight ports of its vertex, so it
reads the table of a loop twice.
-/

noncomputable section

namespace LSLowerBound
open Complexity Finset Matrix
variable {m n t : ℕ}

/-- A vertex of the Margulis graph, an address for each of its ports, and a value for the sum of these entries. -/
abbrev PortEquation (n t : ℕ) := (ZMod n × ZMod n) × (Port → Address t) × ZMod 2

def PortEquation.Holds (q : PortEquation n t) (y : Fin 4 × ZMod n × ZMod n → Address t → ZMod 2) : Prop :=
  ∑ j, y (edgeAt q.1 j) (q.2.1 j) = q.2.2

theorem VertexEquation.exists_portEquation [NeZero n] (q : VertexEquation (Margulis.graph n) t) :
    ∃ q' : PortEquation n t, q'.1 = q.vertex ∧ q'.Holds = q.Holds := by
  obtain ⟨address, extends_address⟩ : ∃ address : _ → Address t, ∀ e, address e.1 = q.address e :=
    ⟨_, Subtype.val_injective.extend_apply q.address default⟩
  refine ⟨(q.vertex, fun j => address (edgeAt q.vertex j), q.value), rfl, funext fun y => congrArg (· = q.value) ?_⟩
  simp only [← extends_address]
  exact ((sum_coe_sort _ fun e => y e (address e)).trans (sum_cut_margulis _ q.vertex)).symm

open Classical in
/-- The equations whose bits are 1 have no common solution. -/
def margulisFunction (equation : Fin m → PortEquation n t) (x : Fin m → Bool) : Bool :=
  ¬∃ y, ∀ i, x i = true → (equation i).Holds y

theorem margulisFunction_eq_true {equation : Fin m → PortEquation n t} (x : Fin m → Bool) :
    margulisFunction equation x = true ↔ ¬∃ y, ∀ i, x i = true → (equation i).Holds y := by
  simp only [margulisFunction, decide_eq_true_eq]

theorem monotone_margulisFunction (equation : Fin m → PortEquation n t) : Monotone (margulisFunction equation) :=
  fun x x' le accepted => (margulisFunction_eq_true x').2 fun ⟨y, solves⟩ =>
    (margulisFunction_eq_true x).1 accepted ⟨y, fun i hi => solves i (le i hi)⟩

/-! ## Polynomial time -/

/-- The chosen equations form a linear system, in which the others are replaced by `0 = 0`. -/
theorem exists_mulVec_iff_solvable {ι U : Type} [Fintype U] [DecidableEq U] (chosen : ι → Bool) (unknown : ι → Port → U)
    (value : ι → ZMod 2) :
    (∃ y : U → ZMod 2, (Matrix.of fun i v => ∑ j, if chosen i = true ∧ v = unknown i j then 1 else 0) *ᵥ y =
        fun i => if chosen i = true then value i else 0) ↔
      ∃ y : U → ZMod 2, ∀ i, chosen i = true → ∑ j, y (unknown i j) = value i := by
  refine exists_congr fun y => funext_iff.trans (forall_congr' fun i => ?_)
  simp only [mulVec, dotProduct, of_apply, sum_mul]
  rw [sum_comm]
  cases chosen i <;> simp

variable {α : Type} {e : α → Complexity.Tree} {size side : α → ℕ} {chosen : ∀ a, Fin (size a) → Bool}

/-- Gaussian elimination decides whether the chosen equations have a solution. -/
theorem pdec_solvable {U : α → Type} [∀ a, Coded (U a)] [∀ a, Fintype (U a)] [∀ a, DecidableEq (U a)]
    {unknown : ∀ a, Fin (size a) → Port → U a} {value : ∀ a, Fin (size a) → ZMod 2} (hs : PTime e size) (hU : Listed e U)
    (hc : PTime e chosen) (hu : PTime e unknown) (hv : PTime e value) :
    PDec e fun a => ∃ y : U a → ZMod 2, ∀ i, chosen a i = true → ∑ j, y (unknown a i j) = value a i := by
  refine PDec.congr (.solvable (.const _) hU ?_ ?_) fun a =>
    (exists_mulVec_iff_solvable (chosen a) (unknown a) (value a)).symm
  all_goals polytime

theorem ptime_edgeAt [∀ a, NeZero (side a)] {u : ∀ a, ZMod (side a) × ZMod (side a)} {j : α → Port} (hn : PTime e side)
    (hu : PTime e u) (hj : PTime e j) : PTime e fun a => edgeAt (u a) (j a) := by
  simp only [edgeAt_eq]
  polytime

theorem ptime_margulisFunction [∀ a, NeZero (side a)] {equation : ∀ a, Fin (size a) → PortEquation (side a) t}
    (hs : PTime e size) (hn : PTime e side) (he : PTime e equation) (hc : PTime e chosen) :
    PTime e fun a => margulisFunction (equation a) (chosen a) := by
  have unknown : PTime e fun a i j => (edgeAt (equation a i).1 j, (equation a i).2.1 j) := by ptime [ptime_edgeAt]
  have value : PTime e fun a i => (equation a i).2.2 := by ptime
  have solvable : PDec e fun a => ∃ y, ∀ i, chosen a i = true → (equation a i).Holds y :=
    (pdec_solvable hs (by ptime) hc unknown value).congr fun a =>
      ⟨fun ⟨y, h⟩ => ⟨Function.uncurry y, h⟩, fun ⟨y, h⟩ => ⟨Function.curry y, h⟩⟩
  unfold margulisFunction
  ptime

/-- One can run through a finite type in polynomial time, starting again at the end. -/
theorem exists_ptime_surjective {ι : ℕ → Type} [∀ m, Coded (ι m)] [∀ m, Fintype (ι m)] [∀ m, Nonempty (ι m)]
    (listed : Listed enc ι) :
    ∃ item : ∀ m, Fin m → ι m, PTime enc item ∧ ∀ m, Fintype.card (ι m) ≤ m → Function.Surjective (item m) := by
  obtain ⟨number, -, numbered⟩ := listed.exists_equivFin
  refine ⟨fun m i => (number m).symm ⟨i % Fintype.card (ι m), Nat.mod_lt _ Fintype.card_pos⟩,
    by polytime, fun m le q => ⟨(number m q).castLE le, ?_⟩⟩
  exact (number m).symm_apply_eq.2 (Fin.ext (Nat.mod_eq_of_lt (number m q).2))

/-- The equations can be numbered so that the function takes polynomial time. -/
theorem polyTime_margulisFunction {side : ℕ → ℕ} [∀ m, NeZero (side m)] (computed : PolyTime side) (t : ℕ) :
    ∃ equation : ∀ m, Fin m → PortEquation (side m) t,
      (PolyTime fun x : Σ m, Fin m → Bool => margulisFunction (equation x.1) x.2) ∧
      ∀ m, Fintype.card (PortEquation (side m) t) ≤ m → Function.Surjective (equation m) := by
  obtain ⟨equation, listed, onto⟩ := exists_ptime_surjective (ι := fun m => PortEquation (side m) t) (by polytime)
  have length : PTime enc fun x : Σ m, Fin m → Bool => x.1 := by polytime
  exact ⟨equation,
    (ptime_margulisFunction length (computed.call length) (listed.polyTime.call length) (by polytime)).polyTime, onto⟩

/-! ## The family -/

/-- **Theorem 1.2.** -/
theorem exponential_circuit_size : ExponentialCircuitSize := by
  obtain ⟨t, n₀, setting⟩ := exists_setting_margulis
  -- Each vertex has `c` equations, so there is room for about `m / c` vertices.
  obtain ⟨c, positive, count⟩ : ∃ c, 0 < c ∧ ∀ (n) [NeZero n], Fintype.card (PortEquation n t) = n * n * c :=
    ⟨Fintype.card ((Port → Address t) × ZMod 2), Fintype.card_pos, fun n _ => by
      rw [Fintype.card_prod, Fintype.card_prod, ZMod.card]⟩
  obtain ⟨side, computed, side_eq⟩ : ∃ side : ℕ → ℕ, PolyTime side ∧ ∀ m, side m = max 1 (m / c).sqrt :=
    ⟨fun m => max 1 (m / c).sqrt, by polytime, fun _ => rfl⟩
  have (m : ℕ) : NeZero (side m) := ⟨by rw [side_eq]; omega⟩
  obtain ⟨equation, explicit, onto⟩ := polyTime_margulisFunction computed t
  refine ⟨fun m => margulisFunction (equation m), 1 / c, by positivity, explicit, fun m => monotone_margulisFunction _, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop ((n₀ + 1) * (n₀ + 1) * c)] with m hm s C separates
  have large : n₀ + 1 ≤ (m / c).sqrt := Nat.le_sqrt.2 ((Nat.le_div_iff_mul_le positive).2 hm)
  have root : side m = (m / c).sqrt := by rw [side_eq]; omega
  have fits : Fintype.card (PortEquation (side m) t) ≤ m := by
    rw [count, root]
    exact (Nat.le_div_iff_mul_le positive).1 (Nat.sqrt_le _)
  have edges : m ≤ 4 * (side m * side m) * c := by
    rw [root]
    exact ((Nat.div_lt_iff_lt_mul positive).1 ((Nat.lt_succ_sqrt _).trans_le (by rw [Nat.succ_eq_add_one]; nlinarith))).le
  have hard := lt_size_of_separates (setting (side m) (by omega)) (fun i => (equation m i).1)
    (fun i => (equation m i).Holds) (fun q => (onto m fits).exists.1 q.exists_portEquation) margulisFunction_eq_true separates
  simp only [Fintype.card_prod, Fintype.card_fin, ZMod.card] at hard
  calc (2 : ℝ) ^ (1 / c * m : ℝ) ≤ 2 ^ ((4 * (side m * side m) : ℕ) : ℝ) := by
        refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
        rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
        exact_mod_cast edges
    _ < C.size := by rw [Real.rpow_natCast]; exact_mod_cast hard

end LSLowerBound
