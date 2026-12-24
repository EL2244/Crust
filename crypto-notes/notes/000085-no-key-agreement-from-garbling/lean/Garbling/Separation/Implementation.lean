import Garbling.Separation.Algorithms
import Garbling.Separation.Strings

/-!
# The implementation `P_H` (Section 7.2)

The function is the hash, labels are derived from the seed by hashing, and garbling and evaluation are left to the
oracle. The simulator garbles a constant function. Labels have `κ + 1` bits, and the two labels of an input differ in
their first bit.
-/

noncomputable section
namespace Garbling.Separation
open Cryptography Classical

/-- The shape in which the oracle is given a circuit with side information `ι`. The description is padded, to pay for
the queries of its gates. -/
abbrev wrap (ι : Shape) : Shape where
  κ := ι.κ + 1
  size := 8 * (ι.size * ι.size)
  inputs := ι.inputs
  outputs := ι.outputs
  proper := by have := ι.proper; have := Nat.le_mul_self ι.size; omega

theorem wrap_injective : Function.Injective wrap := by
  rintro ⟨κ, s, m, m', _⟩ ⟨κ', s', _, _, _⟩ h
  simp only [wrap, Shape.mk.injEq] at h ⊢
  exact ⟨by omega, Nat.mul_self_inj.1 (by omega), h.2.2⟩

theorem size_le_wrap (ι : Shape) : 8 * ι.size ≤ (wrap ι).size := Nat.mul_le_mul_left _ (Nat.le_mul_self _)

theorem u_wrap_le (ι : Shape) : (wrap ι).u ≤ 10 * (ι.unary * ι.unary) := by
  have := ι.proper
  have : ι.size * ι.size ≤ ι.unary * ι.unary := by apply Nat.mul_le_mul <;> unfold Shape.unary <;> omega
  have : ι.inputs * (ι.κ + 1) ≤ ι.unary * ι.unary := by apply Nat.mul_le_mul <;> unfold Shape.unary <;> omega
  show 8 * (ι.size * ι.size) + 2 * (ι.inputs * (ι.κ + 1)) ≤ _
  omega

/-- The output lengths of the implementation. -/
def lengths : Lengths where
  label κ := κ + 1
  garbled ι := 4 * (wrap ι).u
  coins ι := ι.κ
  polynomial := by
    refine ⟨5, fun κ => (Nat.le_succ _).trans (Nat.le_self_pow (by omega) _), fun ι => ?_⟩
    have four : 4 ≤ ι.unary := by have := ι.proper; unfold Shape.unary; omega
    have : ι.κ ≤ ι.unary := by unfold Shape.unary; omega
    have := Nat.le_mul_self ι.unary
    have := u_wrap_le ι
    calc _ ≤ 4 ^ 3 * (ι.unary * ι.unary) := by omega
      _ ≤ ι.unary ^ 3 * (ι.unary * ι.unary) := by gcongr
      _ = _ := by ring

/-- The randomness in the two labels of an input: one label, and the other without its first bit. -/
abbrev Labels (κ : ℕ) : Type := Word (κ + 1) × Word κ

/-- The label of `b`, if the label that is given in full is that of `c`. -/
def label {κ : ℕ} (p : Labels κ) (c b : Bool) : Word (κ + 1) := if b = c then p.1 else Fin.cons (!p.1 0) p.2

/-- A description for the oracle. It is `0` followed by a circuit, or `1` followed by the value of a constant
function. -/
abbrev Code (ι : Shape) : Type := Word (wrap ι).size

/-- The circuit `C` with labels, of which those of the input `x` are given in full. -/
abbrev labeled (ι : Shape) (C : Code ι) (x : Word ι.inputs) (p : Fin ι.inputs → Labels ι.κ) : LabeledCircuit where
  shape := wrap ι
  code := C
  label i := label (p i) (x i)
  distinct i h := by have := congrFun h 0; revert this; cases x i <;> simp [label]

/-- A garbled circuit and a garbled input, for side information `ι`. -/
abbrev Challenge (ι : Shape) : Type := Word (4 * (wrap ι).u) × (Fin ι.inputs → Word (ι.κ + 1))

def toPair {ι : Shape} (c : Challenge ι) : GarbledPair := ⟨wrap ι, c.1, c.2⟩

/-- The labels of input `i` for the seed `r`. -/
def derive (κ : ℕ) (r : List Bool) (i : ℕ) : QueryAlg Query Answer (Labels κ) :=
  .ask (.hash (point r i false)) fun a => .ask (.hash (point r i true)) fun b => .ret (toWord _ a, toWord _ b)

/-- The labels of all the inputs. -/
def seedLabels (O : Table) (ι : Shape) (r : Word ι.κ) : Fin ι.inputs → Labels ι.κ :=
  fun i => (derive ι.κ (List.ofFn r) i).run O

/-- Garble `C` with the labels `p`, and attach the labels of `x`. -/
def challenge (O : Table) (ι : Shape) (C : Code ι) (x : Word ι.inputs) (p : Fin ι.inputs → Labels ι.κ) : Challenge ι :=
  (toWord _ (O (.garble (labeled ι C (fun _ => false) p))), fun i => label (p i) false (x i))

/-- Garble `C` from the seed `r`, and attach the labels of `x`. -/
def encode (ι : Shape) (r : Word ι.κ) (C : Code ι) (x : Word ι.inputs) : QueryAlg Query Answer (Challenge ι) :=
  (tuple fun i : Fin ι.inputs => derive ι.κ (List.ofFn r) i).bind fun p =>
    .ask (.garble (labeled ι C (fun _ => false) p)) fun G => .ret (toWord _ G, fun i => label (p i) false (x i))

@[simp] theorem run_encode (O : Table) (ι : Shape) (r C x) :
    (encode ι r C x).run O = challenge O ι C x (seedLabels O ι r) := by
  rw [encode, QueryAlg.run_bind, run_tuple]; rfl

/-- The five algorithms, with the garbling oracle. -/
def algorithm : Call → QueryAlg Query Answer (List Bool)
  | .f v => if v = [] then .ret [] else .ask (.hash v) fun a => .ret (List.ofFn (toWord v.length a))
  | .lab r i b => (derive r.length r i).map fun p => List.ofFn (label p false b)
  | .gb ι r C => (encode ι r (tagged false C) default).map fun c => List.ofFn c.1
  | .ev ι pair => .ask (.eval (toPair (ι := ι) (parse pair))) fun a => .ret (List.ofFn (toWord ι.outputs a))
  | .sim ι y coins => (encode ι (toWord _ (.bits coins)) (tagged true y) default).map flat

/-- The implementation, when queries are answered by `O`. -/
def implementation (O : Table) (c : Call) : List Bool := (algorithm c).run O

variable {O : Table}

theorem implementation_f (v : List Bool) : implementation O (.f v) = List.ofFn (toWord v.length (O (.hash v))) := by
  by_cases h : v = []
  · subst h; rfl
  · simp [implementation, algorithm, h]

theorem implementation_lab {κ : ℕ} {r : List Bool} (h : r.length = κ) (i : ℕ) (b : Bool) :
    implementation O (.lab r i b) = List.ofFn (label ((derive κ r i).run O) false b) := by
  subst h; exact QueryAlg.run_map _ _

theorem enc_implementation (ι : Shape) (r C x) :
    enc (implementation O) ι r C x = flat (challenge O ι (tagged false C) x (seedLabels O ι r)) := by
  simp only [enc, implementation_lab List.length_ofFn]
  simp only [implementation, algorithm, QueryAlg.run_map, run_encode]
  rfl

theorem implementation_sim (ι : Shape) (y) (r : Word ι.κ) :
    implementation O (.sim ι y (List.ofFn r)) = flat (challenge O ι (tagged true y) default (seedLabels O ι r)) := by
  have : toWord ι.κ (.bits (List.ofFn r)) = r := toWord_word r
  simp only [implementation, algorithm, QueryAlg.run_map, run_encode, this]

/-! ## The queries of a gate are not much longer than its wires -/

theorem derive_cost (κ : ℕ) (r : List Bool) (i : ℕ) :
    (derive κ r i).CostsAtMost Query.length (2 * r.length + 2 * i.log2 + 8) := by
  refine ⟨?_, fun _ => ⟨?_, fun _ => trivial⟩⟩ <;> simp only [Query.length, length_point] <;> omega

theorem encode_cost (ι : Shape) (r C x) : (encode ι r C x).CostsAtMost Query.length (9 * (wrap ι).u) := by
  have each (i : Fin ι.inputs) : (derive ι.κ (List.ofFn r) i).CostsAtMost Query.length (8 * (ι.κ + 1) + 2 * ι.size) :=
    (derive_cost _ _ _).mono (by have := Nat.log2_le_self i; have := ι.proper; rw [List.length_ofFn]; omega)
  refine ((costsAtMost_tuple each).bind (n := 4 * (wrap ι).u) fun p => ?_).mono ?_
  · exact ⟨le_rfl, fun _ => trivial⟩
  · have := Nat.mul_le_mul_right ι.size ι.proper.2.2.2.1.le
    have : ι.inputs * (8 * (ι.κ + 1) + 2 * ι.size) = 8 * (ι.inputs * (ι.κ + 1)) + 2 * (ι.inputs * ι.size) := by ring
    have : (wrap ι).u = 8 * (ι.size * ι.size) + 2 * (ι.inputs * (ι.κ + 1)) := rfl
    omega

theorem algorithm_cost : ∀ c, (algorithm c).CostsAtMost Query.length (8 * c.wires lengths)
  | .f [] => trivial
  | .f (b :: v) => ⟨by simp only [Query.length, Call.wires, List.length_cons]; omega, fun _ => trivial⟩
  | .lab r i b => ((derive_cost _ _ _).map _).mono (by simp only [Call.wires]; omega)
  | .gb ι r C => ((encode_cost _ _ _ _).map _).mono (by simp only [Call.wires, lengths]; omega)
  | .ev ι pair => ⟨by simp only [Query.length, toPair, Call.wires, Lengths.pair, lengths]; omega, fun _ => trivial⟩
  | .sim ι y coins => ((encode_cost _ _ _ _).map _).mono (by simp only [Call.wires, Lengths.pair, lengths]; omega)

/-- Only an evaluation gate asks for an evaluation. -/
theorem eq_ev_of_asked {c : Call} {e : GarbledPair} (h : .eval e ∈ (algorithm c).asked O) :
    ∃ ι pair, c = .ev ι pair := by
  cases c with
  | ev ι pair => exact ⟨_, _, rfl⟩
  | f v => cases v <;> simp [algorithm] at h
  | _ => simp [algorithm, encode, derive] at h

end Garbling.Separation
