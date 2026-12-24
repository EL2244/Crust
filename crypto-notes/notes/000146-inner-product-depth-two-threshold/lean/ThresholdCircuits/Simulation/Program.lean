import ThresholdCircuits.Simulation.Memory
import ThresholdCircuits.Diagonal.Program
import Shared.Probability.Uniform

/-!
# A program that sums over all ways to lay tiles

There is one call for each region. The regions read the input of the program, except that a word `X` from the memory
takes the place of its common input `X'`. They find their strings in the memory, and they keep running totals of the
statistics of their labels. A term counts if these totals, `X` and `X'` satisfy some linear inequalities. This program
is our form of the paper's machine.
-/

noncomputable section

namespace ThresholdCircuits.Simulation

open Finset
open Nat (ofBits)

/-- What all branches of the program share. The regions are the vertices `V`. Each has the children `Child`, which are
vertices of `Top` with the input bits `Own`, and it knows the bits `Place` about its place. -/
structure Frame where
  (Gen V Top Child Place Own : Type)
  [genFintype : Fintype Gen] [genDecidableEq : DecidableEq Gen]
  [vertexFintype : Fintype V] [vertexDecidableEq : DecidableEq V] [vertexNonempty : Nonempty V]
  [topNonempty : Nonempty Top] [childFintype : Fintype Child] [placeFintype : Fintype Place] [ownFintype : Fintype Own]
  act : Gen → V → V
  /-- The numbers of bits in a token and in a word, and of tokens in a string. -/
  (N w B : ℕ)
  /-- A token can hold the length of a string. -/
  length_lt : B < 2 ^ N

namespace Frame

attribute [instance] genFintype genDecidableEq vertexFintype vertexDecidableEq vertexNonempty topNonempty childFintype
  placeFintype ownFintype

variable (F : Frame) (Test : Type)

/-- What a region sees: for each child its own input and the common word, and the bits about its place. -/
abbrev View : Type := (F.Child → F.Own ⊕ Fin F.w → Bool) × (F.Place → Bool)

/-- A view is stored one bit to a cell. -/
def cells (ω : F.View) : F.Child × (F.Own ⊕ Fin F.w) ⊕ F.Place → ℕ :=
  Sum.elim (fun p => (ω.1 p.1 p.2).toNat) fun p => (ω.2 p).toNat

/-- The positions of all tokens on all edges. -/
abbrev Slot : Type := (F.Gen × F.V) × Fin (F.B + 1)

/-- The memory has a block for each token, one for `X`, and one for each running total. -/
abbrev Block : Type := F.Slot ⊕ Option (Fin (Fintype.card F.V + 1) × Test)

/-- A call has names for its children and its place, for its tokens, for `X`, and for four totals of each test. -/
abbrev Name : Type := (F.Child ⊕ F.Place) ⊕ (F.Gen × Bool) × Fin (F.B + 1) ⊕ Option (Fin 4 × Test)

/-- The call `v` sees the totals at the start, before and after its region, and at the end. -/
def totalsAt (v : F.V) : Fin 4 → Fin (Fintype.card F.V + 1) :=
  ![0, (Fintype.equivFin _ v).castSucc, (Fintype.equivFin _ v).succ, .last _]

variable [Fintype Test]

/-- The number of bits of the memory that `X` and the totals occupy. -/
def reserved : ℕ := F.w + (Fintype.card F.V + 1) * (Fintype.card Test * F.w)

/-- An average over the memory is an average over `X`, the totals and the tokens. -/
theorem average [DecidableEq Test]
    (g : Bits F.w → (Fin (Fintype.card F.V + 1) → Test → Bits F.w) → (F.Slot → Bits F.N) → ℤ) :
    ((unif (F.Block Test × (Fin F.N ⊕ Fin F.w) → Bool)).ex fun z => g (fun j => z (.inr none, .inr j))
      (fun i k j => z (.inr (some (i, k)), .inr j)) fun i j => z (.inl i, .inl j)) =
      (∑ X, ∑ totals, ∑ tokens, g X totals tokens : ℤ) / 2 ^ (F.reserved Test + F.N * Fintype.card F.Slot) := by
  let Used := (Fin F.w ⊕ Fin (Fintype.card F.V + 1) × Test × Fin F.w) ⊕ F.Slot × Fin F.N
  let used : Used → F.Block Test × (Fin F.N ⊕ Fin F.w) := Sum.elim
    (Sum.elim (fun j => (.inr none, .inr j)) fun p => (.inr (some (p.1, p.2.1)), .inr p.2.2))
    fun p => (.inl p.1, .inl p.2)
  let parts : (Used → Bool) ≃ Bits F.w × (Fin (Fintype.card F.V + 1) → Test → Bits F.w) × (F.Slot → Bits F.N) :=
    { toFun x := (fun j => x (.inl (.inl j)), fun i k j => x (.inl (.inr (i, k, j))), fun i j => x (.inr (i, j)))
      invFun p := Sum.elim (Sum.elim p.1 fun i => p.2.1 i.1 i.2.1 i.2.2) fun i => p.2.2 i.1 i.2
      left_inv _ := funext (by rintro ((_ | _) | _) <;> rfl)
      right_inv _ := rfl }
  have inj : used.Injective := by rintro ((_ | _) | _) ((_ | _) | _) <;> simp +contextual [used, Used, Prod.ext_iff]
  have card : Fintype.card Used = F.reserved Test + F.N * Fintype.card F.Slot := by
    simp only [Used, reserved, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]; ring
  -- Bits that nobody reads do not change an average.
  have uniform : law (fun (z : _ → Bool) i => z (used i)) = unif (Used → Bool) := by
    rw [law, unif_pi, unif_pi, Law.pi_map_comp _ inj]
  refine (ex_unif_comp uniform fun x => g (parts x).1 (parts x).2.1 (parts x).2.2).trans ?_
  rw [ex_unif, parts.sum_comp fun p => (g p.1 p.2.1 p.2.2 : ℝ), Fintype.card_fun, Fintype.card_bool, card]
  push_cast [Fintype.sum_prod_type]
  rfl

end Frame

/-- One branch of the program: its regions, and the linear inequalities that it tests. -/
structure Run (F : Frame) (Test : Type) where
  Label : Type
  [labelFintype : Fintype Label]
  child : F.V → F.Child → F.Top
  place : F.V → F.Place → Bool
  entry : Label → F.View → (F.Gen × Bool → List (Bits F.N)) → ℤ
  (length degree : Label → ℕ)
  length_le : ∀ l, length l ≤ F.B
  short : ∀ l ω s, entry l ω s ≠ 0 → ∀ k, (s k).length ≤ length l
  stat : Label → Test → ℤ
  /-- The constant of each inequality, and the coefficients of `X` and `X'`. -/
  (least inner outer : Test → ℤ)

variable {F : Frame} {Branch Test : Type} [Fintype Branch] [Fintype Test]

namespace Run

attribute [instance] labelFintype

variable (r : Run F Test)

/-- The entries of the regions on a given input. -/
def tile (ξ : F.Top → F.Own → Bool) (X : Bits F.w) (v : F.V) (l : r.Label) : (F.Gen × Bool → List (Bits F.N)) → ℤ :=
  r.entry l (fun c => Sum.elim (ξ (r.child v c)) X, r.place v)

/-- The number of bits of the memory that the strings occupy. -/
def written (d : F.V → r.Label) : ℕ := F.N * (Fintype.card F.Gen * ∑ v, (r.length (d v) + 1))

/-- The labels `d` pass the tests. -/
def Passes (X X' : Bits F.w) (d : F.V → r.Label) : Prop :=
  ∀ k, r.least k ≤ r.inner k * ofBits X + r.outer k * ofBits X' + ∑ v, r.stat (d v) k

instance (X X' d) : Decidable (r.Passes X X' d) := inferInstanceAs (Decidable (∀ _, _))

/-- The four inequalities that a call checks for the test `k`, each given by a constant, three coefficients, and three
words among the four totals, `X` and `X'`. They say that the first total is 0, that the region adds its statistic, and
that the last total passes. The statistics are raised by `Z`, so that they are not negative. -/
def inequality (Z : ℕ) (l : r.Label) (k : Test) : Fin 4 → ℤ × (Fin 3 → ℤ) × (Fin 3 → Fin 4 ⊕ Bool) :=
  ![(0, ![-1, 0, 0], fun _ => .inl 0),
    (r.stat l k + Z, ![1, -1, 0], ![.inl 2, .inl 1, .inl 0]),
    (-(r.stat l k + Z), ![-1, 1, 0], ![.inl 2, .inl 1, .inl 0]),
    (r.least k + Fintype.card F.V * Z, ![r.inner k, r.outer k, 1], ![.inr false, .inr true, .inl 3])]

/-- 1 if all the inequalities of a call hold, and 0 otherwise. -/
def checks (Z : ℕ) (l : r.Label) (X X' : Bits F.w) (totals : Fin 4 → Test → Bits F.w) : ℤ :=
  ∏ p : Test × Fin 4, if (r.inequality Z l p.1 p.2).1 ≤ ∑ j, (r.inequality Z l p.1 p.2).2.1 j *
    ofBits (((r.inequality Z l p.1 p.2).2.2 j).elim (totals · p.1) fun b => bif b then X' else X) then 1 else 0

/-- If the labels pass the tests, then exactly one choice of the totals passes all checks, and otherwise none does. -/
theorem sum_checks [DecidableEq Test] {Z : ℕ} (small : ∀ l k, |r.stat l k| ≤ Z)
    (room : Fintype.card F.V * (2 * Z) < 2 ^ F.w) (X X' : Bits F.w) (d : F.V → r.Label) :
    ∑ totals : _ → Test → Bits F.w, ∏ v, r.checks Z (d v) X X' (fun i => totals (F.totalsAt v i)) =
      if r.Passes X X' d then 1 else 0 := by
  let e := Fintype.equivFin F.V
  have raised (l : r.Label) (k : Test) :
      ((r.stat l k + Z).toNat : ℤ) = r.stat l k + Z ∧ (r.stat l k + Z).toNat ≤ 2 * Z := by
    have := abs_le.1 (small l k); omega
  have running := sum_accumulators (fun i k => (r.stat (d (e.symm i)) k + Z).toNat)
    (fun k => ((sum_le_sum fun i _ => (raised _ k).2).trans (by simp)).trans_lt room) fun total =>
      if ∀ k, r.least k + Fintype.card F.V * Z ≤ r.inner k * ofBits X + r.outer k * ofBits X' + total k
      then 1 else 0
  refine .trans (sum_congr rfl fun totals _ => ?_) (running.trans (if_congr (forall_congr' fun k => ?_) rfl rfl))
  · simp only [checks, Fintype.prod_boole, ← ite_and]
    refine if_congr ?_ rfl rfl
    simp only [Prod.forall]
    rw [forall_comm, ← forall_and]
    refine forall_congr' fun k => ?_
    rw [e.surjective.forall, ← forall_const F.V (b := ofBits _ = 0), ← forall_const F.V (b := _ ≤ _), ← forall_and,
      ← forall_and]
    refine forall_congr' fun v => ?_
    have := (raised (d v) k).1
    simp only [e.symm_apply_apply]
    simp [Fin.forall_fin_succ, inequality, Fin.sum_univ_succ, Frame.totalsAt, e]
    omega
  · simp only [Nat.cast_sum, (raised _ _).1, e.symm.sum_comp fun v => r.stat (d v) k + Z]
    rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, ← add_assoc, add_le_add_iff_right]

end Run

/-- The program with the given branches. A call whose region has degree `m` is allowed the degree `time m`. -/
def program (run : Branch → Run F Test) (Z : ℕ) (time : ℕ → ℕ) : Program F.Top F.Own (Fin F.w) where
  Branch := Branch
  Call := F.V
  Routine := Branch
  Name := F.Name Test
  Block := F.Block Test
  Offset := Fin F.N ⊕ Fin F.w
  Variant b := (run b).Label
  routine b _ := b
  vertex b v | .inl (.inl c) => (run b).child v c | _ => Classical.arbitrary _
  constant b v | .inl (.inr p) => (run b).place v p | _ => false
  block _ v
    | .inr (.inl (k, t)) => .inl ((k.1, bif k.2 then v else F.act k.1 v), t)
    | .inr (.inr (some (i, k))) => .inr (some (F.totalsAt v i, k))
    | _ => .inr none
  body b l a :=
    let memory name offset := a (.inr (.inr (.inr (.inr name, offset))))
    let X : Bits F.w := fun j => memory (.inr none) (.inr j)
    let X' : Bits F.w := fun j => a (.inr (.inl j))
    let view : F.View :=
      (fun c => Sum.elim (fun i => a (.inl (.inl (.inl c), i))) X, fun p => a (.inr (.inr (.inl (.inl (.inr p))))))
    (run b).checks Z l X X' (fun i k j => memory (.inr (some (i, k))) (.inr j)) *
      readTile ((run b).length l) ((run b).entry l view) fun k t j => memory (.inl (k, t)) (.inl j)
  degree b l := time ((run b).degree l)

/-- **What the program computes.** Its term for the labels `d` is, up to a power of 2, the sum over the words `X` that
pass the tests and over all matching strings. -/
theorem term_eq (run : Branch → Run F Test) {Z : ℕ} (time : ℕ → ℕ) (small : ∀ b l k, |(run b).stat l k| ≤ Z)
    (room : Fintype.card F.V * (2 * Z) < 2 ^ F.w) (ξ : F.Top → F.Own → Bool) (X' : Bits F.w) (b : Branch)
    (d : F.V → (run b).Label) :
    (program run Z time).term ξ X' b d = (∑ X, if (run b).Passes X X' d then
      ∑ s : F.V → _ → Str _ F.B, tileValue F.act ((run b).tile ξ X) fun v => (d v, s v) else 0 : ℤ) /
        2 ^ (F.reserved Test + (run b).written d) := by
  have := Classical.decEq Test
  have strings (X : Bits F.w) := sum_readTile F.length_lt F.act ((run b).tile ξ X) d (fun v => (run b).length_le (d v))
    fun _ => (run b).short _ _
  simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat, ← pow_mul] at strings
  have average := F.average Test fun X totals tokens =>
    ∏ v, (run b).checks Z (d v) X X' (fun i => totals (F.totalsAt v i)) *
    readTile ((run b).length (d v)) ((run b).tile ξ X v (d v))
      fun k t => tokens ((k.1, bif k.2 then v else F.act k.1 v), t)
  simp only [Int.cast_prod] at average
  refine average.trans ?_
  rw [pow_add, pow_add, mul_comm (2 ^ F.reserved Test : ℝ), mul_comm (2 ^ F.reserved Test : ℝ), ← div_div, ← div_div]
  refine congrArg (· / _) ((div_eq_div_iff (by positivity) (by positivity)).2 ?_)
  rw [mul_comm, mul_comm (Int.cast _), ← Int.cast_ofNat, ← Int.cast_pow, ← Int.cast_pow, ← Int.cast_mul, ← Int.cast_mul,
    Int.cast_inj, mul_sum, mul_sum]
  refine sum_congr rfl fun X _ => ?_
  simp only [prod_mul_distrib, ← sum_mul_sum, (run b).sum_checks (small b) room]
  rw [mul_left_comm, Run.written, strings, mul_left_comm, boole_mul]

end ThresholdCircuits.Simulation
