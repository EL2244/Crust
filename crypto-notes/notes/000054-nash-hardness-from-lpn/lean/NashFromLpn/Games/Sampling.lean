import NashFromLpn.Games.FixedPoints
import Shared.Complexity.Circuit.Gates

/-!
# From a rule on a grid to a network

The network has a node for each coordinate. Sensors turn the values of these nodes into bits, a circuit for the rule reads the
bits, and its outputs push the coordinates.

A sensor that is too close to its threshold may show anything, and then the circuit may output anything. The remedy is that of
Daskalakis, Goldberg and Papadimitriou, in the form that Chen, Deng and Teng gave it for high dimensions. We take `K` samples,
each with its own circuit and with slightly shifted thresholds, and let the coordinates follow the majority. One coordinate can
blur only one sample, so most samples are sharp. The samples of a stable state are then a stable cluster.
-/

noncomputable section
namespace NashFromLpn.Sampling
open Complexity

/-! ## Boolean gates -/

/-- A bit as a number. -/
def value (b : F2) : ℤ := b.val

@[simp] theorem value_zero : value 0 = 0 := rfl

@[simp] theorem value_one : value 1 = 1 := rfl

section
variable {V : Type} {net : Network V} {x : V → ℚ}

theorem eq_of_eval_eq (stable : net.IsStable x) {v : V} {b : F2} (h : (net v).eval x = value b) : x v = value b := by
  obtain rfl | rfl := F2.eq_zero_or_one b
  · simpa using stable.off v (by simp [h])
  · simpa using stable.on v (by simp [h])

/-- The form of a node that holds the product of the bits `u` and `v`. -/
def productForm (u v : V) : Form V := ([(1, u), (1, v)], -1)

/-- Every function of two bits is affine in the bits and their product. -/
def gateForm (op : F2 → F2 → F2) (u v uv : V) : Form V :=
  ([(value (op 1 0) - value (op 0 0), u), (value (op 0 1) - value (op 0 0), v),
    (value (op 1 1) - value (op 1 0) - value (op 0 1) + value (op 0 0), uv)], value (op 0 0))

theorem gate_computes (stable : net.IsStable x) {op : F2 → F2 → F2} {u v uv out : V} (gate : net out = gateForm op u v uv)
    (product : net uv = productForm u v) {a b : F2} (hu : x u = value a) (hv : x v = value b) : x out = value (op a b) := by
  have sum : (net uv).eval x = value a + (value b + -1) := by simp [product, productForm, hu, hv]
  have on := stable.on uv
  have off := stable.off uv
  refine eq_of_eval_eq stable ?_
  simp only [gate, gateForm, Form.eval_cons, Form.eval_nil, hu, hv]
  obtain rfl | rfl := F2.eq_zero_or_one a <;> obtain rfl | rfl := F2.eq_zero_or_one b
  iterate 3 simp [off (by simp [sum])]
  simp [on (by simp [sum])]
  ring

end

/-! ## The network -/

variable {ι : Type} {K s : ℕ}

/-- In one sample, each coordinate has eight sensors. -/
abbrev Sensor (ι : Type) : Type := ι × Fin 8

/-- The circuit reads a coordinate as the number of its sensors that are on. -/
def point (bits : Sensor ι → F2) : ι → ℕ := fun i => ∑ j, (bits (i, j)).val

/-- A wire of the circuit is a sensor, a constant or a gate. -/
abbrev Wire (ι : Type) (s : ℕ) : Type := Sensor ι ⊕ F2 ⊕ Fin s

/-- Besides the coordinates, each sample has a node for each wire, and a second node for each gate. -/
abbrev Node (ι : Type) (K s : ℕ) : Type := ι ⊕ Fin K × (Wire ι s ⊕ Fin s)

@[match_pattern] abbrev coordinate (i : ι) : Node ι K s := .inl i
@[match_pattern] abbrev wire (k : Fin K) (w : Wire ι s) : Node ι K s := .inr (k, .inl w)
@[match_pattern] abbrev product (k : Fin K) (g : Fin s) : Node ι K s := .inr (k, .inr g)

/-- The `8 K` sensors of one coordinate are evenly spaced. This is the place of sensor `j` of sample `k` among them. -/
def threshold (k : Fin K) (j : Fin 8) : ℕ := j * K + k

/-- The gate `g` reads a gate that does not precede it as the constant 0. -/
def source (g : Fin s) : Wire ι s → Wire ι s
  | .inr (.inr g') => if g' < g then .inr (.inr g') else .inr (.inl 0)
  | w => w

def network (C : Gates (Sensor ι) ι s) (K : ℕ) : Network (Node ι K s)
  | coordinate i => (List.ofFn fun k => (2, wire k (C.out i)), -K)
  | wire k (.inl (i, j)) => ([(8 * K, coordinate i)], -threshold k j)
  | wire _ (.inr (.inl b)) => ([], value b)
  | wire k (.inr (.inr g)) => gateForm (C.op g) (wire k (source g (C.left g))) (wire k (source g (C.right g))) (product k g)
  | product k g => productForm (wire k (source g (C.left g))) (wire k (source g (C.right g)))

/-- The bits that the sensors of sample `k` show, where anything but 0 counts as 1. -/
def reading (x : Node ι K s → ℚ) (k : Fin K) : Sensor ι → F2 := fun w => if x (wire k (.inl w)) = 0 then 0 else 1

/-- The point of the grid that sample `k` sees. -/
def sample (x : Node ι K s → ℚ) (k : Fin K) : ι → ℕ := point (reading x k)

/-- In sample `k`, some sensor of the coordinate `i` is neither on nor off. -/
def Blurs (x : Node ι K s → ℚ) (i : ι) (k : Fin K) : Prop := ∃ j, x (wire k (.inl (i, j))) ≠ 0 ∧ x (wire k (.inl (i, j))) ≠ 1

variable {C : Gates (Sensor ι) ι s} {x : Node ι K s → ℚ} (stable : (network C K).IsStable x) {i : ι} {k k' : Fin K} {j j' : Fin 8}
include stable

/-! ## The sensors -/

theorem sensor_off (low : 8 * K * x (coordinate i) ≤ threshold k j) : x (wire k (.inl (i, j))) = 0 :=
  stable.off _ (by simpa [network] using low)

theorem sensor_on (high : threshold k j + 1 ≤ 8 * K * x (coordinate i)) : x (wire k (.inl (i, j))) = 1 :=
  stable.on _ (by simp only [network, Form.eval_cons, Form.eval_nil]; push_cast; linarith)

/-- A sensor that is not off lies below every sensor that is not on. -/
theorem threshold_le (notOff : x (wire k (.inl (i, j))) ≠ 0) (notOn : x (wire k' (.inl (i, j'))) ≠ 1) :
    threshold k j ≤ threshold k' j' := by
  have := (not_le.1 (mt (sensor_off stable) notOff)).trans (not_le.1 (mt (sensor_on stable) notOn))
  exact Nat.le_of_lt_succ (by exact_mod_cast this)

/-- A coordinate blurs at most one sample. -/
theorem eq_of_blurs : Blurs x i k → Blurs x i k' → k = k' := fun ⟨_, h⟩ ⟨_, h'⟩ => by
  have := congrArg (· % K) ((threshold_le stable h.1 h'.2).antisymm (threshold_le stable h'.1 h.2))
  simpa [threshold, Nat.mod_eq_of_lt, Fin.ext_iff] using this

/-- Any two samples see neighboring points. -/
theorem samples_adjacent : sample x k i ≤ sample x k' i + 1 := by
  have below (j : Fin 7) : (reading x k (i, j.succ)).val ≤ (reading x k' (i, j.castSucc)).val := by
    by_cases off : x (wire k (.inl (i, j.succ))) = 0
    · simp [reading, off]
    have on : x (wire k' (.inl (i, j.castSucc))) = 1 := by_contra fun notOn => by
      have := threshold_le stable off notOn
      simp only [threshold, Fin.val_succ, Fin.val_castSucc, add_mul] at this
      omega
    simp [reading, off, on]
  have := Finset.sum_le_sum (s := .univ) fun j _ => below j
  have := (reading x k (i, 0)).val_lt
  rw [sample, point, Fin.sum_univ_succ, sample, point, Fin.sum_univ_castSucc (n := 7)]
  omega

/-- A coordinate that is fully on or off is seen at the wall. -/
theorem sample_at_wall {b : F2} (extreme : x (coordinate i) = value b) : sample x k i = Grid.wall b := by
  have all (j : Fin 8) : reading x k (i, j) = b := by
    obtain rfl | rfl := F2.eq_zero_or_one b
    · exact ite_eq_left (sensor_off stable (by simp [extreme]))
    have room : threshold k j + 1 ≤ 8 * K := by
      have := Nat.mul_le_mul_right K (Nat.le_of_lt_succ j.2)
      unfold threshold
      omega
    refine ite_eq_right (ne_of_eq_of_ne (sensor_on stable ?_) one_ne_zero)
    rw [extreme, value_one, Int.cast_one, mul_one]
    exact_mod_cast room
  simp [sample, point, all, Grid.wall]

/-! ## The circuits and the majority -/

/-- In a sharp sample the circuit works. -/
theorem sharp_computes (sharp : ∀ i, ¬Blurs x i k) : x (wire k (C.out i)) = value (C.run (reading x k) i) := by
  have sensor (w : Sensor ι) : x (wire k (.inl w)) = value (reading x k w) := by
    by_cases off : x (wire k (.inl w)) = 0
    · simp [reading, off]
    · simpa [reading, off] using not_exists.1 (sharp w.1) w.2
  have constant (b : F2) : x (wire k (.inr (.inl b))) = value b := eq_of_eval_eq stable (Form.eval_nil ..)
  have gate (g : Fin s) : x (wire k (.inr (.inr g))) = value (C.value (reading x k) g) := by
    induction g using WellFoundedLT.induction with | _ g ih
    have argument : ∀ w, x (wire k (source g w)) = value (Gates.read (reading x k) (C.value (reading x k)) g w)
      | .inl w => sensor w
      | .inr (.inl b) => constant b
      | .inr (.inr g') => by by_cases earlier : g' < g <;> simp [source, Gates.read, earlier, ih, constant]
    rw [C.value_eq]
    exact gate_computes stable (uv := product k g) rfl rfl (argument _) (argument _)
  rw [Gates.run]
  obtain w | b | g := C.out i
  exacts [sensor w, constant b, gate g]

variable [Fintype ι] (many : 2 * Fintype.card ι < K)
include many

/-- If the rule pushes a coordinate the same way in all samples, then the sharp samples outvote the blurred ones. -/
theorem majority_wins {b : F2} (agree : ∀ k, C.run (reading x k) i = b) : x (coordinate i) = value b := by
  classical
  have one (k : Fin K) : |x (wire k (C.out i)) - value b| ≤ if ∃ i, Blurs x i k then 1 else 0 := by
    split_ifs with blurred
    · have := stable.between (wire k (C.out i))
      obtain rfl | rfl := F2.eq_zero_or_one b <;> exact abs_le.2 ⟨by simp; linarith, by simp; linarith⟩
    · simp [sharp_computes stable (not_exists.1 blurred), agree]
  have few : Fintype.card {k // ∃ i, Blurs x i k} ≤ Fintype.card ι :=
    Fintype.card_le_of_injective (·.2.choose) fun k k' same =>
      Subtype.ext (eq_of_blurs stable k.2.choose_spec (by simpa only [same] using k'.2.choose_spec))
  have votes : |∑ k, x (wire k (C.out i)) - K * value b| ≤ Fintype.card ι := by
    have := (Finset.abs_sum_le_sum_abs _ .univ).trans (Finset.sum_le_sum fun k _ => one k)
    rw [Finset.sum_boole, ← Fintype.card_subtype] at this
    simpa using this.trans (Nat.cast_le.2 few)
  have form : (network C K (coordinate i)).eval x = 2 * ∑ k, x (wire k (C.out i)) - K := by
    simp [network, Form.eval, List.sum_ofFn, Finset.mul_sum, sub_eq_add_neg]
  replace many : 2 * (Fintype.card ι : ℚ) + 1 ≤ K := by exact_mod_cast many
  obtain rfl | rfl := F2.eq_zero_or_one b <;> simp only [value_zero, value_one, Int.cast_zero, Int.cast_one, abs_le] at votes ⊢
  exacts [stable.off _ (by linarith), stable.on _ (by linarith)]

/-- **The samples of a stable state are a stable cluster.** -/
theorem samples_stable {rule : Grid.Rule ι} (computes : ∀ bits, C.run bits = rule (point bits)) :
    Grid.IsStable rule (Set.range (sample x)) where
  nonempty := ⟨_, ⟨0, by omega⟩, rfl⟩
  adjacent := by
    rintro _ ⟨k, rfl⟩ _ ⟨k', rfl⟩ i
    exact samples_adjacent stable
  pinned := by
    rintro i b agree _ ⟨k, rfl⟩
    exact sample_at_wall stable (majority_wins stable many fun k => (congrFun (computes _) i).trans (agree _ ⟨k, rfl⟩))

end NashFromLpn.Sampling
