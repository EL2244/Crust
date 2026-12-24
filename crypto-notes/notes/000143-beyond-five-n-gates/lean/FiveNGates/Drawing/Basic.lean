import FiveNGates.Background.Indicator

/-!
# The drawing of a circuit

A circuit is drawn with a two-way fork wherever a value is used again, so that every wire has one start and one end.
This is the graph `Ĝ` of Section 6. The output ends in a sink, the *root*, and so does each input that is not read.
-/

noncomputable section

namespace FiveNGates

open Finset Classical

/-- The vertices of a drawing. -/
inductive Vertex (Input Gate Fork Sink : Type)
  | input (x : Input) | gate (g : Gate) | fork (k : Fork) | sink (z : Sink)

/-- A wire is named after the place where it starts. -/
inductive Wire (Input Gate Fork : Type)
  | input (x : Input) | gate (g : Gate) | branch (k : Fork) (side : Bool)

/-- The places where a wire ends. -/
inductive Port (Gate Fork Sink : Type)
  | arg (g : Gate) (side : Bool) | stem (k : Fork) | sink (z : Sink)

section
variable {I G F S : Type}

def Wire.start : Wire I G F → Vertex I G F S
  | .input x => .input x | .gate g => .gate g | .branch k _ => .fork k

def Port.vertex : Port G F S → Vertex I G F S
  | .arg g _ => .gate g | .stem k => .fork k | .sink z => .sink z

def Vertex.ofSum : I ⊕ G ⊕ F ⊕ S ≃ Vertex I G F S where
  toFun := Sum.elim .input (Sum.elim .gate (Sum.elim .fork .sink))
  invFun
    | .input x => .inl x | .gate g => .inr (.inl g) | .fork k => .inr (.inr (.inl k)) | .sink z => .inr (.inr (.inr z))
  left_inv := by rintro (_ | _ | _ | _) <;> rfl
  right_inv := by rintro (_ | _ | _ | _) <;> rfl

def Wire.ofSum : (I ⊕ G) ⊕ F × Bool ≃ Wire I G F where
  toFun := Sum.elim (Sum.elim .input .gate) fun p => .branch p.1 p.2
  invFun
    | .input x => .inl (.inl x) | .gate g => .inl (.inr g) | .branch k b => .inr (k, b)
  left_inv := by rintro ((_ | _) | _) <;> rfl
  right_inv := by rintro (_ | _ | _) <;> rfl

def Port.ofSum : (G × Bool ⊕ S) ⊕ F ≃ Port G F S where
  toFun := Sum.elim (Sum.elim (fun p => .arg p.1 p.2) .sink) .stem
  invFun
    | .arg g i => .inl (.inl (g, i)) | .sink z => .inl (.inr z) | .stem k => .inr k
  left_inv := by rintro ((_ | _) | _) <;> rfl
  right_inv := by rintro (_ | _ | _) <;> rfl

def Vertex.indegree : Vertex I G F S → ℝ
  | .input _ => 0 | .gate _ => 2 | .fork _ => 1 | .sink _ => 1

def Vertex.outdegree : Vertex I G F S → ℝ
  | .input _ => 1 | .gate _ => 1 | .fork _ => 2 | .sink _ => 0

@[simp] def Vertex.IsGate : Vertex I G F S → Prop
  | .gate _ => True | _ => False

@[simp] def Vertex.IsFork : Vertex I G F S → Prop
  | .fork _ => True | _ => False

/-- Inputs and sinks have degree one. -/
@[simp] def Vertex.IsLeaf : Vertex I G F S → Prop
  | .input _ | .sink _ => True | _ => False

theorem Vertex.degree_eq (v : Vertex I G F S) : v.indegree + v.outdegree = 3 - 2 * ind v.IsLeaf := by
  cases v <;> norm_num [indegree, outdegree]

variable [Fintype I] [Fintype G] [Fintype F] [Fintype S]

instance : Fintype (Vertex I G F S) := .ofEquiv _ Vertex.ofSum
instance : Fintype (Wire I G F) := .ofEquiv _ Wire.ofSum
instance : Fintype (Port G F S) := .ofEquiv _ Port.ofSum

end

/-- The wiring of a circuit with `n` inputs. Each port is fed by its own wire, and there are no directed cycles. -/
structure Drawing (n : ℕ) where
  (Gate Fork Sink : Type)
  [gates : Fintype Gate] [forks : Fintype Fork] [sinks : Fintype Sink]
  feed : Port Gate Fork Sink ≃ Wire (Fin n) Gate Fork
  acyclic : ∃ level : Vertex (Fin n) Gate Fork Sink → ℕ, ∀ p, level (feed p).start < level p.vertex
  root : Sink
  unread : ∀ z, z ≠ root → ∃ x, feed (.sink z) = .input x

attribute [instance] Drawing.gates Drawing.forks Drawing.sinks

namespace Drawing

variable {n : ℕ} (D : Drawing n)

protected abbrev Vertex : Type := Vertex (Fin n) D.Gate D.Fork D.Sink
protected abbrev Wire : Type := Wire (Fin n) D.Gate D.Fork

/-- The number of gates. -/
def size : ℕ := Fintype.card D.Gate

/-- The vertex that a wire leaves. -/
def tail (w : D.Wire) : D.Vertex := w.start
/-- The vertex that a wire enters. -/
def head (w : D.Wire) : D.Vertex := (D.feed.symm w).vertex
/-- The two wires into a gate. -/
def arg (g : D.Gate) (i : Bool) : D.Wire := D.feed (.arg g i)
/-- The wire into a fork. -/
def stem (k : D.Fork) : D.Wire := D.feed (.stem k)
/-- The wire into the root. -/
def output : D.Wire := D.feed (.sink D.root)

@[simp] theorem tail_input (x : Fin n) : D.tail (.input x) = .input x := rfl
@[simp] theorem tail_gate (g : D.Gate) : D.tail (.gate g) = .gate g := rfl
@[simp] theorem tail_branch (k : D.Fork) (b : Bool) : D.tail (.branch k b) = .fork k := rfl
@[simp] theorem head_arg (g : D.Gate) (i : Bool) : D.head (D.arg g i) = .gate g := by simp [head, arg, Port.vertex]
@[simp] theorem head_stem (k : D.Fork) : D.head (D.stem k) = .fork k := by simp [head, stem, Port.vertex]

@[simp] theorem arg_inj {g g' : D.Gate} {i i' : Bool} : D.arg g i = D.arg g' i' ↔ g = g' ∧ i = i' := by simp [arg]

variable {D} in
theorem head_eq_gate {w : D.Wire} {g : D.Gate} : D.head w = .gate g ↔ ∃ i, w = D.arg g i := by
  obtain ⟨_ | _ | _, rfl⟩ := D.feed.surjective w <;> simp [head, arg, Port.vertex]

variable {D} in
theorem head_eq_fork {w : D.Wire} {k : D.Fork} : D.head w = .fork k ↔ w = D.stem k := by
  obtain ⟨_ | _ | _, rfl⟩ := D.feed.surjective w <;> simp [head, stem, Port.vertex]

variable {D} in
theorem tail_eq_input {w : D.Wire} {x : Fin n} : D.tail w = .input x ↔ w = .input x := by cases w <;> simp

variable {D} in
theorem tail_eq_gate {w : D.Wire} {g : D.Gate} : D.tail w = .gate g ↔ w = .gate g := by cases w <;> simp

@[simp] theorem tail_ne_sink (w : D.Wire) (z : D.Sink) : D.tail w ≠ .sink z := by cases w <;> simp

@[simp] theorem head_ne_input (w : D.Wire) (x : Fin n) : D.head w ≠ .input x := by
  obtain ⟨_ | _ | _, rfl⟩ := D.feed.surjective w <;> simp [head, Port.vertex]

/-! ## Counting -/

theorem sum_vertex (φ : D.Vertex → ℝ) :
    ∑ v, φ v = ∑ x, φ (.input x) + ∑ g, φ (.gate g) + ∑ k, φ (.fork k) + ∑ z, φ (.sink z) := by
  rw [← Vertex.ofSum.sum_comp]
  simp [Vertex.ofSum, add_assoc]

theorem sum_wire (φ : D.Wire → ℝ) :
    ∑ w, φ w = ∑ x, φ (.input x) + ∑ g, φ (.gate g) + ∑ k, (φ (.branch k true) + φ (.branch k false)) := by
  rw [← Wire.ofSum.sum_comp]
  simp [Wire.ofSum, Fintype.sum_prod_type]

theorem sum_port (φ : D.Wire → ℝ) :
    ∑ w, φ w = ∑ g, (φ (D.arg g true) + φ (D.arg g false)) + ∑ z, φ (D.feed (.sink z)) + ∑ k, φ (D.stem k) := by
  rw [← D.feed.sum_comp, ← Port.ofSum.sum_comp]
  simp [Port.ofSum, Fintype.sum_prod_type, arg, stem]

theorem sum_tail (φ : D.Vertex → ℝ) : ∑ w, φ (D.tail w) = ∑ v : D.Vertex, v.outdegree * φ v := by
  simp [D.sum_wire, D.sum_vertex, Vertex.outdegree, two_mul]

theorem sum_head (φ : D.Vertex → ℝ) : ∑ w, φ (D.head w) = ∑ v : D.Vertex, v.indegree * φ v := by
  rw [D.sum_port, D.sum_vertex, add_right_comm]
  simp only [head_arg, head_stem]
  simp [Vertex.indegree, two_mul, head, Port.vertex]

/-- At most two wires leave each vertex. -/
theorem card_tail_le (v : D.Vertex) : #{w | D.tail w = v} ≤ 2 := by
  have := D.sum_tail fun u => ind (u = v)
  simp only [mul_comm (Vertex.outdegree _), sum_ind_eq_mul, sum_ind] at this
  exact_mod_cast this.trans_le (by cases v <;> norm_num [Vertex.outdegree] : v.outdegree ≤ 2)

theorem sum_input_le {φ : D.Wire → ℝ} (h : ∀ w, 0 ≤ φ w) : ∑ x, φ (.input x) ≤ ∑ w, φ w := by
  rw [D.sum_wire, add_assoc]
  exact le_add_of_nonneg_right (add_nonneg (sum_nonneg fun _ _ => h _) (sum_nonneg fun _ _ => add_nonneg (h _) (h _)))

/-- There are about `S - n` forks, since as many wires start as end. -/
theorem card_fork : (Fintype.card D.Fork : ℝ) = D.size - n + Fintype.card D.Sink := by
  have := (D.sum_wire fun _ => 1).symm.trans (D.sum_port fun _ => 1)
  simp only [sum_const, card_univ, nsmul_eq_mul, Fintype.card_fin] at this
  rw [size]
  linarith

theorem card_wire : (Fintype.card D.Wire : ℝ) = 3 * D.size - n + 2 * Fintype.card D.Sink := by
  have := D.sum_wire fun _ => 1
  simp only [sum_const, card_univ, nsmul_eq_mul, Fintype.card_fin, card_fork] at this
  rw [size] at this ⊢
  linarith

/-- Apart from the root, sinks come from inputs that are not read. -/
theorem card_sink_le {U : Finset (Fin n)} (h : ∀ x z, D.head (.input x) = .sink z → x ∈ U) :
    (Fintype.card D.Sink : ℝ) ≤ #U + 1 := by
  have : (univ.erase D.root).image (fun z => (.sink z : D.Vertex)) ⊆ U.image fun x => D.head (.input x) := by
    intro v hv
    obtain ⟨z, hz, rfl⟩ := mem_image.1 hv
    obtain ⟨x, hx⟩ := D.unread z (ne_of_mem_erase hz)
    have : D.head (.input x) = .sink z := by simp [← hx, head, Port.vertex]
    exact mem_image.2 ⟨x, h x z this, this⟩
  have := (card_le_card this).trans card_image_le
  rw [card_image_of_injective _ fun _ _ => Vertex.sink.inj, card_erase_of_mem (mem_univ _), card_univ] at this
  exact_mod_cast (by omega : Fintype.card D.Sink ≤ #U + 1)

/-! ## The order of evaluation -/

theorem exists_place : ∃ place : D.Vertex → ℕ, place.Injective ∧ ∀ w, place (D.tail w) < place (D.head w) := by
  obtain ⟨level, lt⟩ := D.acyclic
  let e := Fintype.equivFin D.Vertex
  refine ⟨fun v => Fintype.card D.Vertex * level v + e v, fun u v h => e.injective (Fin.ext ?_), fun w => ?_⟩
  · simpa [Nat.mod_eq_of_lt (e _).2] using congrArg (· % Fintype.card D.Vertex) h
  · have : level (D.tail w) < level (D.head w) := by simpa [tail, head] using lt (D.feed.symm w)
    have := Nat.mul_le_mul_left (Fintype.card D.Vertex) this
    have := (e (D.tail w)).2
    grind

/-- The place of a vertex in a topological order. -/
def place : D.Vertex → ℕ := D.exists_place.choose

theorem place_injective : D.place.Injective := D.exists_place.choose_spec.1

theorem place_lt (w : D.Wire) : D.place (D.tail w) < D.place (D.head w) := D.exists_place.choose_spec.2 w

/-- Wires are used in the order of the vertices that they enter, and the first argument of a gate before the second. -/
def time (w : D.Wire) : ℕ := 2 * D.place (D.head w) + if ∃ g, w = D.arg g true then 1 else 0

theorem time_arg (g : D.Gate) (i : Bool) : D.time (D.arg g i) = 2 * D.place (.gate g) + i.toNat := by
  cases i <;> simp [time]

variable {D} in
theorem time_lt_of_place_lt {w w' : D.Wire} (h : D.place (D.head w') < D.place (D.head w)) : D.time w' < D.time w := by
  unfold time
  split_ifs <;> omega

variable {D} in
theorem time_lt {w w' : D.Wire} (h : D.head w' = D.tail w) : D.time w' < D.time w :=
  time_lt_of_place_lt (h ▸ D.place_lt w)

/-- Induction along the wires. -/
theorem induction {P : D.Wire → Prop} (input : ∀ x, P (.input x)) (gate : ∀ g, (∀ i, P (D.arg g i)) → P (.gate g))
    (branch : ∀ k b, P (D.stem k) → P (.branch k b)) (w : D.Wire) : P w := by
  induction h : D.time w using Nat.strong_induction_on generalizing w with | _ m ih => ?_
  subst h
  cases w with
  | input x => exact input x
  | gate g => exact gate g fun i => ih _ (time_lt (by simp)) _ rfl
  | branch k b => exact branch k b (ih _ (time_lt (by simp)) _ rfl)

/-! ## Regions -/

/-- The wire leads from the region `R` to a vertex outside it. -/
def Leaves (R : Set D.Vertex) (w : D.Wire) : Prop := D.tail w ∈ R ∧ D.head w ∉ R

/-- The *hidden bits* of a party with the region `R`: the inputs that it holds, minus the bits that it sends, if it
spends `ℓ w` bits on the wire `w`. -/
def hiddenBits (R : Set D.Vertex) (ℓ : D.Wire → ℝ) : ℝ := ∑ x, ind (.input x ∈ R) - ∑ w, ind (D.Leaves R w) * ℓ w

end Drawing

end FiveNGates
