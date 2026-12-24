import EKEX.Processor.Stages

/-! # An access to the memory or to a bank

If the home of the address is in a bank, a sweep exchanges that cell with the spare cell, the machine works on it there, and a second sweep puts
it back. Then the machine makes its one access to the memory. If that access is not wanted, it is a read into the spare cell. -/

noncomputable section
namespace EKEX.Unrolling
open Complexity Function Matrix Shared.Quantum
variable {G : EKEX.GateSet} {n k a q g w U : ℕ} {addressing : Addressing} {K W Slot : Type} [Bits K] [Fintype W] [DecidableEq W] [Fintype Slot]
  [DecidableEq Slot]

/-- **The sweep.** -/
theorem sweep [Model] {I σ : Type} [Bits σ] {test : Slot → σ → Bool} (cheap : ∀ x, HasCirc (test x) 59) (name : I → σ) (slot : I → Option Slot)
    (names : ∀ p x, test x (name p) ↔ slot p = some x) (spare : I → Cell) (cells : I → Slot → Cell) :
    Rewrites (184 * Fintype.card Slot : ℕ) (fun p => (name p, spare p, cells p))
      fun p => (name p, (slot p).elim (spare p) (cells p), fun x => if slot p = some x then spare p else cells p x) := by
  suffices part : ∀ T : Finset Slot, Rewrites (184 * T.card : ℕ) (fun p => (name p, spare p, cells p)) fun p =>
      (name p, (slot p).elim (spare p) fun x => if x ∈ T then cells p x else spare p,
        fun x => if x ∈ T ∧ slot p = some x then spare p else cells p x) by
    simpa only [Finset.mem_univ, ite_true, true_and, Finset.card_univ] using part .univ
  intro T
  induction T using Finset.induction_on with
  | empty => exact ((Rewrites.shuffle fun _ => rfl).mono (by simp)).congr fun p => by cases slot p <;> simp
  | insert x T new ih =>
    have apart (y : I → Slot → Cell) (weight) : tally y weight = tally (y · x) weight + tally (fun p (x' : {x' // x' ≠ x}) => y p x') weight := by
      rw [tally_array y, tally_array fun p (x' : {x' // x' ≠ x}) => y p x', Fintype.sum_eq_add_sum_subtype_ne _ x]
    have step (v : I → Cell) (y : I → Slot → Cell) : Rewrites _ (fun p => (name p, v p, y p))
        fun p => (name p, if test x (name p) then y p x else v p, update (y p) x (if test x (name p) then v p else y p x)) :=
      (Rewrites.swapIf (cheap x) name v (y · x)).within (fun p (x' : {x' // x' ≠ x}) => y p x') fun _ => by
        simp only [tally_pair, apart, update_self, fun (x' : {x' // x' ≠ x}) (v : Cell) (y : Slot → Cell) => update_of_ne x'.2 v y]; omega
    refine ((ih.trans (step _ _)).mono (by simp [new, len_fun, len_bool]; linarith)).congr fun p => congrArg _ (Prod.ext ?_ (funext fun x' => ?_)) <;>
      simp only [names, update_apply] <;> cases slot p <;> simp only [Option.elim] <;> grind

/-- The banks are on wires, and the rest of the store is the machine's memory. -/
abbrev layout (c : K) (s : Frame k W Slot) : (Small K W × (Slot → Cell)) × Memory k :=
  (((c, s.1.1, s.2.1, s.2.2), fun x => s.1.2 (.inr x)), fun b => s.1.2 (.inl b))

/-- Compares lengths and gate counts, in units of `U`. -/
scoped macro "sizes " h:term : tactic => `(tactic| (obtain ⟨_, _, _, _⟩ := $h; lengths))

variable (port : Port k ↪ W) {σ : Type}

/-- The access to a cell of a bank, which is now the spare cell. The two flags say whether there is an access, and whether it is to the memory. -/
def inBank (y : ((Bool × Bool) × σ) × Small K W) : ((Bool × Bool) × σ) × Small K W :=
  (y.1, y.2.1, if y.1.1.1 && !y.1.1.2 then (work port y.2.2.1 y.2.2.2.2).1 else y.2.2.1, y.2.2.2.1,
    if y.1.1.1 && !y.1.1.2 then (work port y.2.2.1 y.2.2.2.2).2 else y.2.2.2.2)

/-- Prepares the machine's own access. For an access to the memory, the data register and the spare cell change places. -/
def toPort (y : ((Bool × Bool) × σ) × Small K W) : (Port k → Bool) × ((Bool × Bool) × σ) × K × (W → Bool) × (W → Bool) :=
  (portOf (fun i => y.1.1.1 && addressOf port y.2.2.1 i) (y.1.1.2 && exchanges port y.2.2.1) (if y.1.1.2 then dataOf port y.2.2.1 else y.2.2.2.2),
    y.1, y.2.1, if y.1.1.2 then setData port y.2.2.1 y.2.2.2.2 else y.2.2.1, y.2.2.2.1)

def fromPort (y : (Port k → Bool) × ((Bool × Bool) × σ) × K × (W → Bool) × (W → Bool)) : ((Bool × Bool) × σ) × Small K W :=
  (y.2.1, y.2.2.1, if y.2.1.1.2 then setData port y.2.2.2.1 fun i => y.1 (.inr (.inr i)) else y.2.2.2.1, y.2.2.2.2,
    if y.2.1.1.2 then dataOf port y.2.2.2.1 else fun i => y.1 (.inr (.inr i)))

variable {port} [Bits σ] {V : Hash → K → Ket ((W → Bool) × Store k Slot) → ℝ} {flag : K → Bool} {home : K → Address k → Address k ⊕ Slot}

/-- An access to a bank: sweep, work, and sweep again. -/
theorem rewrites_bank [Model] {I : Type} (sized : Sized U W K Slot) (short : len σ ≤ U) {test : Slot → σ → Bool} (cheap : ∀ x, HasCirc (test x) 59)
    (name : I → (Bool × Bool) × σ) (slot : I → Option Slot) (names : ∀ p x, test x (name p).2 ↔ slot p = some x)
    (flags : ∀ p, ((name p).1.1 && !(name p).1.2) = (slot p).isSome) (y : I → Small K W) (cells : I → Slot → Cell) :
    Rewrites (373 * U : ℕ) (fun p => ((name p, y p), cells p)) fun p => (slot p).elim ((name p, y p), cells p) fun x =>
      ((name p, (y p).1, (work port (y p).2.1 (cells p x)).1, (y p).2.2), update (cells p) x (work port (y p).2.1 (cells p x)).2) := by
  have few := sized.wires
  have works := hasCirc_work port few
  have circuit : HasCirc (fun y : ((Bool × Bool) × σ) × Small K W => inBank port y) (2 ^ 46) := by circuit [inBank]
  have sweeps (y : I → Small K W) (cells : I → Slot → Cell) : Rewrites _ (fun p => ((name p, y p), cells p)) fun p =>
      ((name p, (y p).1, (y p).2.1, (y p).2.2.1, (slot p).elim (y p).2.2.2 (cells p)), fun x => if slot p = some x then (y p).2.2.2 else cells p x) :=
    (sweep cheap (fun p => (name p).2) slot names (fun p => (y p).2.2.2) cells).within (fun p => ((name p).1, (y p).1, (y p).2.1, (y p).2.2.1))
      fun _ => by simp only [tally_pair]; omega
  have middle (y : I → Small K W) (cells : I → Slot → Cell) := rewrites_both circuit circuit (x := fun p => (name p, y p))
    (y := fun p => (name p, (inBank port (name p, y p)).2)) cells fun p => ⟨rfl, by
      cases bank : (slot p).isSome <;> cases kind : exchanges port (y p).2.1 <;> simp only [inBank, flags, bank] <;> simp [work, kind]⟩
  refine ((((sweeps y cells).trans (middle _ _)).trans (sweeps _ _)).mono (by simp only [← Nat.cast_add, Nat.cast_le]; sizes sized)).congr fun p => ?_
  simp only [inBank, flags]
  cases slot p <;> simp +contextual [funext_iff (β := fun _ : Slot => Cell), update_apply, eq_comm]

theorem rewrites_toPort [Model] {I : Type} (sized : Sized U W K Slot) (small : len σ ≤ U) (short : k ≤ 260) (y : I → ((Bool × Bool) × σ) × Small K W)
    (cells : I → Slot → Cell) : Rewrites (5 * U : ℕ) (fun p => (y p, cells p)) fun p => ((toPort port (y p)).1, (toPort port (y p)).2, cells p) := by
  have few := sized.wires
  have sets := hasCirc_setData port
  have data (z) : dataOf port z = fun i => z (dataWires port i) := rfl
  have packs : HasCirc (fun y : ((Bool × Bool) × σ) × Small K W => toPort port y) (2 ^ 46) := by circuit [toPort, portOf, addressOf, exchanges, data]
  have unpacks : HasCirc (fun y => fromPort (K := K) (σ := σ) port y) (2 ^ 46) := by circuit [fromPort, data]
  refine ((rewrites_both packs unpacks (x := y) cells fun p => ⟨rfl, ?_⟩).trans (.shuffle fun _ => ?_)).mono
    (by rw [add_zero, Nat.cast_le]; sizes sized)
  · cases memory : (y p).1.1.2 <;> simp [toPort, fromPort, portOf, memory]
  · simp only [tally_pair]; omega

/-! ## The whole access -/
section
variable (port flag home) (select : K × Address k → (Bool × Bool) × σ) (c : K)

def named (s : Frame k W Slot) : ((Bool × Bool) × σ) × Small K W := (select (c, addressOf port s.1.1), c, s.1.1, s.2.1, s.2.2)

def slotOf (z : W → Bool) : Option Slot := if flag c then (home c (addressOf port z)).getRight? else none

/-- The basis state after the sweeps. -/
def swept (s : Frame k W Slot) : Frame k W Slot := (if (slotOf port flag home c s.1.1).isSome then accessVia port (home c) s.1 else s.1, s.2)

/-- What an unwanted access does to the spare cell. -/
def idle (s : (W → Bool) × Store k Slot) (d : (W → Bool) × Cell) : (W → Bool) × Cell :=
  (d.1, if flag c && (home c (addressOf port s.1)).isLeft then d.2 else addCells d.2 (s.2 (.inl fun i => flag c && addressOf port s.1 i)))

/-- The basis state at the end. -/
def accessed (s : Frame k W Slot) : Frame k W Slot := ((if flag c then accessVia port (home c) else id) s.1, idle port flag home c s.1 s.2)

end

/-- After the sweeps, the machine's own access does the rest. -/
theorem access_swept {select : K × Address k → (Bool × Bool) × σ} (own : ∀ c a b, home c a = .inl b → a = b)
    (right : ∀ c a, (select (c, a)).1 = (flag c, flag c && (home c a).isLeft)) (c : K) (s : Frame k W Slot) :
    let before := toPort port (named port select c (swept port flag home c s))
    let after := toPort port (named port select c (accessed port flag home c s))
    let result := accessAt (.refl _) (before.1, fun b => s.1.2 (.inl b))
    ((result.1, before.2, fun x => (swept port flag home c s).1.2 (.inr x)), result.2) =
      ((after.1, after.2, fun x => (accessed port flag home c s).1.2 (.inr x)), fun b => (accessed port flag home c s).1.2 (.inl b)) := by
  obtain ⟨⟨z, store⟩, dummy, spare⟩ := s
  generalize h : swept port flag home c _ = s₁, h' : accessed port flag home c _ = s₂
  simp only [swept, slotOf, accessed, idle] at h h'
  simp only [toPort, accessAt_portOf, named, right]
  cases set : flag c
  · simp [set] at h h'
    subst h h'
    simp
  rcases at' : home c (addressOf port z) with b | x
  · obtain rfl := own _ _ _ at'
    cases kind : exchanges port z <;> simp [set, at', accessVia, work, kind] at h h' <;> subst h h' <;>
      simp [at', kind, update_apply, funext_iff (β := fun _ : Address k => Cell)]
  · simp [set, at', accessVia] at h h'
    subst h h'
    simp [at']

/-- The selector names the home of the address. -/
theorem rewrites_named [Model] (sized : Sized U W K Slot) (small : len σ ≤ U) (port : Port k ↪ W) {select : K × Address k → (Bool × Bool) × σ}
    (selects : HasCirc select (130 * U)) :
    Rewrites (264 * U : ℕ) (fun i : K × Frame k W Slot => ((i.1, i.2.1.1, i.2.2.1, i.2.2.2), fun x => i.2.1.2 (.inr x)))
      fun i => (named port select i.1 i.2, fun x => i.2.1.2 (.inr x)) :=
  have reads := (IsProj.id (α := Small K W)).fst.prodMk (g := fun y => addressOf port y.2.1) (by unfold addressOf; fun_prop)
  (rewrites_both (Circuit.pair (selects.comp_proj reads) Circuit.input) Circuit.snd
    (x := fun i : K × Frame k W Slot => (i.1, i.2.1.1, i.2.2.1, i.2.2.2)) (y := fun i => named port select i.1 i.2)
    (fun i x => i.2.1.2 (.inr x)) fun _ => ⟨rfl, rfl⟩).mono (by rw [Nat.cast_le]; sizes sized)

/-- The sweeps work on the cell that was named. -/
theorem rewrites_swept [Model] (sized : Sized U W K Slot) (small : len σ ≤ U) (port : Port k ↪ W) {select : K × Address k → (Bool × Bool) × σ}
    {test : Slot → σ → Bool} (cheap : ∀ x, HasCirc (test x) 59)
    (right : ∀ c a, (select (c, a)).1 = (flag c, flag c && (home c a).isLeft) ∧ ∀ x, test x (select (c, a)).2 ↔ flag c ∧ home c a = .inr x) :
    Rewrites (373 * U : ℕ) (fun i : K × Frame k W Slot => (named port select i.1 i.2, fun x => i.2.1.2 (.inr x)))
      fun i => (named port select i.1 (swept port flag home i.1 i.2), fun x => (swept port flag home i.1 i.2).1.2 (.inr x)) := by
  refine (rewrites_bank (port := port) sized small cheap (fun i : K × Frame k W Slot => (named port select i.1 i.2).1)
    (fun i => slotOf port flag home i.1 i.2.1.1) (fun ⟨c, s⟩ x => ?_) (fun ⟨c, s⟩ => ?_) (fun i => (named port select i.1 i.2).2)
    fun i x => i.2.1.2 (.inr x)).congr fun ⟨c, s⟩ => ?_
  all_goals cases set : flag c <;> cases at' : home c (addressOf port s.1.1) <;>
    simp [named, slotOf, swept, right, set, at', accessVia, update_apply, funext_iff (β := fun _ : Slot => Cell)]

/-- The operations of an access. -/
theorem Plays.fetch {r : Hash → Keys n → K → Ket (Frame k W Slot) → ℝ} (plays : Plays G addressing a q g w layout r) (sized : Sized U W K Slot)
    (room : 2 ^ 12 * U ≤ w) (short : k ≤ 260) (port : Port k ↪ W) (locates : Locates U flag home) :
    Plays G addressing (a + 1) q (g + 920 * U) w layout fun H keys c ψ =>
      measureThen (fun s => addressing.outcome fun i => flag c && addressOf port s.1.1 i) (accessed port flag home c) ψ fun _ => r H keys c := by
  obtain ⟨own, σ, _, select, test, small, selects, cheap, right⟩ := locates
  letI := shortModel G
  have naming := rewrites_named (Slot := Slot) sized small port selects
  have packing := rewrites_toPort (port := port) sized small short (fun i : K × Frame k W Slot => named port select i.1 i.2) fun i x => i.2.1.2 (.inr x)
  have bank := rewrites_swept sized small port cheap right
  have closed := Plays.rewrite (c := 269 * U) plays (x := fun c s => ((toPort port (named port select c s)).1, (toPort port (named port select c s)).2,
    fun x => s.1.2 (.inr x))) ((naming.trans packing).symm.mono (by push_cast; linarith)) (by sizes sized)
  have opened : Rewrites (642 * U : ℕ) (fun i : K × Frame k W Slot => ((i.1, i.2.1.1, i.2.2.1, i.2.2.2), fun x => i.2.1.2 (.inr x))) fun i =>
      ((toPort port (named port select i.1 (swept port flag home i.1 i.2))).1, (toPort port (named port select i.1 (swept port flag home i.1 i.2))).2,
        fun x => (swept port flag home i.1 i.2).1.2 (.inr x)) :=
    ((naming.trans bank).trans (rewrites_toPort sized small short _ _)).mono (by push_cast; linarith)
  have middle := Plays.access (closed.comap id (accessed port flag home) (access_swept own fun c a => (right c a).1))
  have shown (c) (s : Frame k W Slot) (i) :
      (toPort port (named port select c (swept port flag home c s))).1 (.inl i) = (flag c && addressOf port s.1.1 i) := by
    simp only [toPort, portOf, named, right, swept, Sum.elim_inl]; split_ifs <;> simp [accessVia]
  simp only [shown] at middle
  exact (middle.rewrite (x := fun (c : K) (s : Frame k W Slot) => ((c, s.1.1, s.2.1, s.2.2), fun x => s.1.2 (.inr x))) opened
    (by sizes sized)).mono (by have := sized.large; omega)

end EKEX.Unrolling
