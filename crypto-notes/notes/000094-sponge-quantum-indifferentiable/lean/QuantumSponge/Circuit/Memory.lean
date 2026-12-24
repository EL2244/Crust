import QuantumSponge.Circuit.Encoding
import QuantumSponge.Circuit.Oracle

/-! # From the bits of the memory to its lists, and back -/

noncomputable section
namespace QuantumSponge.Circuit
open Complexity Finset
variable [Family] {X α : Parameters → Type} [∀ p, Bits (α p)]

/-- The three lists of the memory `μ x` are cheap. -/
structure Knows (e : ∀ p, X p → α p) (μ : ∀ p : Parameters, X p → p.Records) : Prop where
  cells : KnowsCells e fun p x => (μ p x).1
  entries : KnowsEntries e fun p x => (μ p x).2

/-- The number of calls so far: `t` before the answer, and `t + 1` after it. -/
class Stage (n : Parameters → ℕ) : Prop where
  le : ∀ p, n p ≤ p.t + 1

instance : Stage fun p => p.t := ⟨fun _ => Nat.le_succ _⟩

instance : Stage fun p => p.t + 1 := ⟨fun _ => le_rfl⟩

variable {n : Parameters → ℕ} [stage : Stage n] {e : ∀ p, X p → α p} {μ : ∀ p : Parameters, X p → p.Records}

theorem narrow_field : Narrow fun p : Parameters => p.r + p.c + Nat.log 2 (n p) + 1 :=
  (narrow_state.add narrow_log).mono fun p => by
    have : Nat.log 2 (n p) ≤ Nat.log 2 (rows p * width p) :=
      Nat.log_mono_right (le_trans (b := p.t + 3) (by have := stage.le p; omega) (Nat.le_mul_of_pos_right _ (width_pos p)))
    unfold logFactor
    omega

instance : Short fun p : Parameters => p.Qubits (n p) → Bool :=
  ⟨((narrow_field (n := n)).perRow.const_mul (Fintype.card Field)).mono fun p => by
    simp only [len_fun, len_bool, Fintype.card_prod, Fintype.card_fin, Nat.mul_one]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by have := stage.le p; show _ ≤ p.t + 3 + 1; omega))⟩

theorem Knows.code (K : Knows e μ) : Cheap e fun p x => memoryCode (n p) (μ p x) := by
  have shape := K.cells.shape
  have fields : ∀ f, Held e byIndex fun p x => field (μ p x) f
    | .vertex => shape.listed.column (shape.is shape.locatesRoot).not.held
    | .parent => shape.listed.column shape.parent
    | .block => shape.listed.column shape.digit
    | .hidden => shape.listed.column K.cells.hidden
    | .label => shape.listed.column K.cells.label
    | .entry d => (K.entries.listed d).column (.numeral 1)
    | .value d d' => (K.entries.listed d).column (K.entries.sides d d')
  refine ((Cheap.pi fun f => (fields f).arr.words fun p => p.r + p.c + Nat.log 2 (n p) + 1).wire
    (fun p y (i : p.Qubits (n p)) => F2.toBool (y i.1 ⟨i.2.1, by have := stage.le p; show _ < p.t + 3 + 1; omega⟩ i.2.2))
    fun p => .pi fun i => IsProj.toBool ((IsProj.apply i.2.2).comp ((IsProj.apply _).comp (.apply i.1)))).congr
    fun p x => funext fun i => F2.toBool_ofBool _

theorem Knows.ofCode (fits : ∀ (p : Parameters) x, p.scheme.Fits (n p) (μ p x)) (h : Cheap e fun p x => memoryCode (n p) (μ p x)) :
    Knows e μ := by
  have fields (f) : Held e byIndex fun p x => field (μ p x) f := by
    refine (Arr.intro narrow_field (fun p x i _ => (field_fits (fits p x) f i).1)
      ((h.wire (fun p y (i : Fin (rows p + 1)) (j : Fin (p.r + p.c + Nat.log 2 (n p) + 1)) => F2.ofBool
        (if h : i.val < min (2 * n p) (n p + 1) ∧ j.val < p.r + p.c + Nat.log 2 (n p) + 1 then y (f, ⟨i, h.1⟩, ⟨j, h.2⟩) else false))
        fun p => .pi fun i => .pi fun j => IsProj.ofBool ?_).congr
        fun p x => funext fun i => funext fun j => congrArg F2.ofBool (testBit_field (fits p x) f i j).symm)).held
    split_ifs
    exacts [.apply _, .const _]
  have mem (p x) {k} : k ∈ tree (μ p x).1 ↔ Live (μ p x).1 k := (tree_of_fits (fits p x)).1
  have few (p x) : #(tree (μ p x).1) ≤ p.t + 3 ∧ #(μ p x).2 ≤ p.t + 3 := by
    obtain ⟨-, _, _, -⟩ := tree_of_fits (fits p x)
    have := stage.le p
    omega
  have total {κ : Type} {key : κ → ℕ} {T : Finset κ} {m : ℕ} (le : #T ≤ m) (g : κ → ℕ) :
      ∑ i ∈ range (m + 1), column key T g i = ∑ k ∈ T, g k :=
    sum_comm.trans (sum_congr rfl fun _ _ => (sum_ite_eq _ _ _).trans (ite_eq_left (mem_range.2 (Nat.lt_succ_of_le (rank_le_card.trans le)))))
  have inj (p x) : Set.InjOn pathKey (tree (μ p x).1 : Set (Path p.r)) := pathKey_injective.injOn
  have inj' (d p x) := side_injOn (fits p x).1 d
  refine ⟨⟨mem, ⟨fun p x => (mem p x).2 (.inl rfl), fun p x _ _ hk pre => (mem p x).2 (((mem p x).1 hk).prefix pre),
      ⟨inj, fun p x => (few p x).1, ((fields .vertex).total.add (.numeral 1)).congr fun p x _ => ?_⟩,
      .ofColumn inj (fields .parent), .ofColumn inj (fields .block)⟩, .ofColumn inj (fields .hidden), .ofColumn inj (fields .label)⟩,
    ⟨fun p x => (fits p x).1, fun d => ⟨inj' d, fun p x => (few p x).2,
      (fields (.entry d)).total.congr fun p x _ => (total (few p x).2 _).trans (card_eq_sum_ones _).symm⟩,
      fun d d' => .ofColumn (inj' d) (fields (.value d d'))⟩⟩
  refine (congrArg (· + 1) (total (few p x).1 _)).trans ?_
  rw [sum_flag, filter_ne']
  exact card_erase_add_one ((mem p x).2 (.inl rfl))

/-! ## The registers during a call -/

abbrev Parameters.State (p : Parameters) : Type := Word (p.r + p.c)

abbrev Parameters.Point (p : Parameters) : Type := Bool × p.State

instance : Short fun p : Parameters => Word (p.r + p.c) := .word narrow_state.affordable

/-- The query point, the response, the work register and the memory. -/
abbrev Registers (n : Parameters → ℕ) (p : Parameters) : Type := ((p.Point × p.State) × p.State) × p.scheme.Memory (n p)

namespace Registers
variable {p : Parameters} (x : Registers n p)

abbrev point : p.Point := x.1.1.1

abbrev response : p.State := x.1.1.2

abbrev work : p.State := x.1.2

abbrev memory : p.Records := x.2.val

omit stage in
theorem fits : p.scheme.Fits (n p) x.memory := x.2.2

end Registers

abbrev registerCode (n : Parameters → ℕ) (p : Parameters) (x : Registers n p) :
    ((p.Point × p.State) × p.State) × (p.Qubits (n p) → Bool) := (x.1, memoryCode (n p) x.2.val)

/-- The contents of all four registers are cheap. -/
structure Sees (e : ∀ p, X p → α p) (f : ∀ p, X p → Registers n p) : Prop where
  point : Cheap e fun p x => (f p x).point
  response : Cheap e fun p x => (f p x).response
  work : Cheap e fun p x => (f p x).work
  memory : Knows e fun p x => (f p x).memory

theorem Cheap.sees (f : ∀ p, X p → Registers n p) (h : Cheap e fun p x => registerCode n p (f p x)) : Sees e f :=
  ⟨h.fst.fst.fst, h.fst.fst.snd, h.fst.snd, .ofCode (fun p x => (f p x).fits) h.snd⟩

theorem Sees.code {f : ∀ p, X p → Registers n p} (h : Sees e f) : Cheap e fun p x => registerCode n p (f p x) :=
  ((h.point.pair h.response).pair h.work).pair h.memory.code

theorem sees_all (n : Parameters → ℕ) [Stage n] : Sees (registerCode n) fun _ x => x := Cheap.sees _ .refl

theorem Knows.spell (K : Knows e μ) (fits : ∀ (p : Parameters) x, p.scheme.Fits (n p) (μ p x)) {q : ∀ p : Parameters, X p → Path p.r}
    (h : Locates e (fun p x => tree (μ p x).1) q) : Spelled e q :=
  let ⟨blocks, length, short⟩ := K.cells.shape.spell h fun p x => by
    have := (tree_of_fits (fits p x)).2.1
    have := stage.le p
    show _ < p.t + 3
    omega
  ⟨blocks, length, short⟩

/-- Erasing takes no room. -/
theorem fits_of_erased {p : Parameters} {t t' : ℕ} {μ ν : p.Records} (h : p.scheme.Fits t μ) (le : t ≤ t')
    (cells : ∀ k, μ.1 k = (0, none) → ν.1 k = (0, none)) (entries : ν.2 ⊆ μ.2) : p.scheme.Fits t' ν :=
  ⟨h.1.mono entries, h.2.imp fun _ h => ⟨h.1, fun k out => cells k (h.2.1 k out),
    ((Nat.add_le_add_left (card_le_card entries) _).trans h.2.2).trans le⟩⟩

end QuantumSponge.Circuit
