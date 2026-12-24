import NoAdvice.Tools.Runs
import NoAdvice.Method.Acyclic

/-! # Running one branching program at every point of a table

At every point there is a branching program in the hidden bits. All have the same nodes, so the values of a node at all
points form one table. We take one gate for the table of each node, and one for its product with each hidden bit. Then
the table of a node is a linear combination of earlier gates, whose coefficients are tables too.

For the item i, the edge from u to v carries the affine form with the coefficients `A i u v`. The gate `name (v, t)`
holds the table of v times the hidden bit t, and `role` is the inverse of `name`. -/

noncomputable section
set_option synthInstance.maxSize 2048
namespace NoAdvice
open Pke Pke.Keys Pke.IndependentFactors Pke.IndependentFactors.Time Unif Classical

section
variable {X W Car Jx : Type} [Fintype X] [Fintype W] [Fintype Car] [Fintype Jx] {B : ℕ}
  (name : Fin (B + 1) × Option W → Jx) (role : Jx → Fin (B + 1) × Option W)
  (A : Car → Fin (B + 1) → Fin (B + 1) → Option W → Table X) (c : W → F2)

/-- The table of the node v of the item i. -/
def nodeTable (i : Car) (v : Fin (B + 1)) : Table X := fun x => nodeSum (fun u v => affForm (fun o => A i u v o x) c) v

/-- The same table, as a form in the gates. -/
def nodeForm (i : Car) (v : Fin (B + 1)) : Form X (W × W ⊕ Car × Jx) := fun o =>
  o.elim (if v = 0 then 1 else 0) fun u => ∑ g, if u = .inr (i, name g) ∧ g.1 < v then A i g.1 v g.2 else 0

/-- The run at the hidden bits c. A gate that is not the name of its role repeats the gate that is. -/
def programRun : Run (wiring Car fun j => (role j).1.1) X W :=
  ((fun γ s => if s = 0 then nodeForm name A γ.1 (role γ.2).1 else Form.unit ((role γ.2).2.map fun t => .inl (t, t)),
      fun i => nodeForm name A i (Fin.last B)), c,
    Sum.elim (fun p _ => c p.1 * c p.2) fun γ x => nodeTable A c γ.1 (role γ.2).1 x * (role γ.2).2.elim 1 c,
    fun i => nodeTable A c i (Fin.last B))

variable {name role A}

/-- The form of a node evaluates to its table. -/
theorem eval_nodeForm (inv : ∀ g, role (name g) = g) (i : Car) (v : Fin (B + 1)) :
    Form.eval (programRun name role A c).2.2.1 (nodeForm name A i v) = nodeTable A c i v := by
  have gates : ∑ u, nodeForm name A i v (some u) * (programRun name role A c).2.2.1 u =
      ∑ g : Fin (B + 1) × Option W,
        if g.1 < v then A i g.1 v g.2 * fun x => nodeTable A c i g.1 x * g.2.elim 1 c else 0 := by
    simp only [nodeForm, Option.elim_some, Finset.sum_mul]
    refine Finset.sum_comm.trans (Finset.sum_congr rfl fun g _ => ?_)
    rw [Finset.sum_eq_single (.inr (i, name g)) (fun u _ ne => by simp [ne]) (by simp)]
    simp [programRun, inv]
  rw [Form.eval_apply, gates, Fintype.sum_prod_type]
  funext x
  by_cases zero : v = 0
  · simp [nodeForm, nodeTable, zero]
  rw [nodeTable, nodeSum_of_ne _ zero, show Finset.Iio v = Finset.univ.filter (· < v) by ext; simp, Finset.sum_filter]
  simp only [nodeForm, Option.elim_none, ite_eq_right zero, zero_add, Finset.sum_apply]
  refine Finset.sum_congr rfl fun u _ => ?_
  split_ifs
  · rw [affForm, Finset.mul_sum]
    exact Finset.sum_congr rfl fun o _ => mul_left_comm ..
  · simp

/-- If the coefficients are blind to the windows, then the program is well formed, and these are its values. -/
theorem isRun_programRun (inv : ∀ g, role (name g) = g) {win : Car → Finset X}
    (mem : ∀ i u v o, A i u v o ∈ Bl (win i)) : IsRun win (programRun name role A c) := by
  have node (i) (v : Fin (B + 1)) {r : ℕ∞} (le : (v.1 : ℕ∞) ≤ r) :
      Wiring.Form.On (w := wiring Car fun j => (role j).1.1) win (nodeForm name A i v) (some i) r := by
    refine ⟨fun o => ?_, fun p ne => absurd (by simp [nodeForm]) ne, fun γ ne => ?_⟩
    · cases o
      · dsimp only [nodeForm, Option.elim]
        split_ifs
        exacts [one_mem_Bl, zero_mem _]
      · exact sum_mem fun g _ => by split_ifs; exacts [mem _ _ _ _, zero_mem _]
    · obtain ⟨g, -, ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero ne
      obtain ⟨⟨⟨⟩, lt⟩, -⟩ := ite_ne_right_iff.1 ne
      exact ⟨rfl, lt_of_lt_of_le (ENat.natCast_lt_natCast.2 (by simpa [inv] using lt)) le⟩
  refine ⟨fun γ => node _ _ le_rfl, fun γ => ?_, fun i => node _ _ le_top, fun _ => rfl, fun γ => ?_,
    fun i => (eval_nodeForm c inv ..).symm⟩
  · show Wiring.Form.On win (Form.unit ((role γ.2).2.map fun t => .inl (t, t))) none _
    refine ⟨fun u => ?_, fun _ _ => rfl, fun γ' ne => absurd (by cases (role γ.2).2 <;> simp [Form.unit_apply]) ne⟩
    rw [Form.unit_apply]
    split_ifs
    exacts [one_mem_Bl, zero_mem _]
  · show _ = Form.eval (programRun name role A c).2.2.1 (nodeForm name A γ.1 (role γ.2).1) *
      Form.eval (programRun name role A c).2.2.1 (Form.unit ((role γ.2).2.map fun t => Sum.inl (t, t)))
    rw [eval_nodeForm c inv]
    funext x
    refine congrArg (nodeTable A c γ.1 (role γ.2).1 x * ·) ?_
    obtain _ | t := (role γ.2).2
    · simp
    · rcases F2.eq_zero_or_one (c t) with h | h <;> simp [programRun, h]

end

variable {α : Type} {e : α → Unif.Tree} {X W Car Jx : α → Type} [∀ a, Coded (X a)] [∀ a, Fintype (X a)]
  [∀ a, Coded (W a)] [∀ a, Fintype (W a)] [∀ a, Coded (Car a)] [∀ a, Fintype (Car a)] [∀ a, Coded (Jx a)]
  [∀ a, Fintype (Jx a)] {B : α → ℕ}

theorem ptime_nodeSum {A : ∀ a, Fin (B a + 1) → Fin (B a + 1) → F2} (hA : PTime e A) :
    PTime e fun a => nodeSum (A a) := by
  have nodes := hA.listed
  have := PTime.of_listed_fin nodes
  refine ptime_of_acyclic (F := fun a y v => if v = 0 then 1 else ∑ u ∈ Finset.Iio v, y u * A a u v) nodes (by ptime)
    (.const 0) (by ptime) (fun a v => ?_) fun a => ⟨Fin.val, fun v y y' h => ?_⟩
  · split_ifs with zero
    exacts [zero ▸ nodeSum_zero _, nodeSum_of_ne _ zero]
  · exact congrArg _ (Finset.sum_congr rfl fun u hu => by rw [h u (Fin.lt_def.1 (Finset.mem_Iio.1 hu))])

/-- The program and all its values are computed from the coefficients and the hidden bits (compare Lemma 17.4 of the
paper). -/
theorem ptime_programRun {name : ∀ a, Fin (B a + 1) × Option (W a) → Jx a}
    {role : ∀ a, Jx a → Fin (B a + 1) × Option (W a)}
    {A : ∀ a, Car a → Fin (B a + 1) → Fin (B a + 1) → Option (W a) → Table (X a)} {c : ∀ a, W a → F2}
    (hZ : Unif.Listed e fun a => X a → F2) (hB : PTime e B) (hname : PTime e name) (hrole : PTime e role)
    (hA : PTime e A) (hc : PTime e c) : PTime e fun a => programRun (name a) (role a) (A a) (c a) := by
  have := hA.listed
  have := hc.listed
  have := hrole.listed
  have tables : PTime e fun a => nodeTable (A a) (c a) := by
    unfold nodeTable
    ptime [ptime_nodeSum]
  have forms : PTime e fun a => nodeForm (name a) (A a) := by
    unfold nodeForm
    ptime
  unfold programRun
  dsimp only [wiring]
  ptime

end NoAdvice
