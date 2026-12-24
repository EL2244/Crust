import ThresholdCircuits.Diagonal.Machine

/-!
# A pointer machine in a shared memory

The memory holds the tables of the machine, its input, its work cells, and its node and state at each time. Seven reads
then determine the weight of a step, by a rule that is the same for all machines.

A value in the memory has four fields: a long word, a short word, the content of a cell, and a sign. Long words name
nodes, blocks and offsets. Short words name states and links.
-/

noncomputable section

namespace ThresholdCircuits.Universal

open Finset

variable {w r D : ℕ}

/-- The bits of a value. -/
abbrev ValBit (w r D : ℕ) : Type := Fin w ⊕ Fin r ⊕ Fin D ⊕ Bool
/-- The bits of an address: a tag, two long words, two short words and a content. -/
abbrev AddrBit (w r D : ℕ) : Type := Fin 5 ⊕ Fin w ⊕ Fin w ⊕ Fin r ⊕ Fin r ⊕ Fin D
/-- The values in the memory. -/
abbrev Val (w r D : ℕ) : Type := ValBit w r D → Bool
/-- The addresses of the memory. -/
abbrev Addr (w r D : ℕ) : Type := AddrBit w r D → Bool

instance : Fintype (Addr w r D) := inferInstance

/-- The long word of a value. -/
def long (p : Val w r D) (i : Fin w) : Bool := p (.inl i)
/-- The short word of a value. -/
def short (p : Val w r D) (i : Fin r) : Bool := p (.inr (.inl i))
/-- The content of a cell. -/
def content (p : Val w r D) (i : Fin D) : Bool := p (.inr (.inr (.inl i)))
/-- Two bits encode `0`, `1` or `-1`. -/
def sign (p : Val w r D) : ℤ :=
  if p (.inr (.inr (.inr true))) then 1 else if p (.inr (.inr (.inr false))) then -1 else 0

/-- The value with the given fields. -/
def value (l : Fin w → Bool) (s : Fin r → Bool) (c : Fin D → Bool) (σ : ℤ) : Val w r D :=
  Sum.elim l (Sum.elim s (Sum.elim c fun b => σ = if b then 1 else -1))

/-- The address with the given fields. -/
def address (tag : Fin 5) (a b : Fin w → Bool) (s s' : Fin r → Bool) (c : Fin D → Bool) : Addr w r D :=
  Sum.elim (· = tag) (Sum.elim a (Sum.elim b (Sum.elim s (Sum.elim s' c))))

/-- An unused field. -/
def blank {k : ℕ} : Fin k → Bool := fun _ => false

/-- Where the node and the state at a given time are stored. -/
abbrev stateAt (time : (Fin w → Bool) × (Fin w → Bool)) : Addr w r D := address 0 time.1 time.2 blank blank blank
/-- Where the name of the cell is stored that a change of state reads. -/
abbrev cellAt (s s' : Fin r → Bool) : Addr w r D := address 1 blank blank s s' blank
/-- Where the weight and the move are stored, for a change of state that reads the content `c`. -/
abbrev weightAt (s s' : Fin r → Bool) (c : Fin D → Bool) : Addr w r D := address 2 blank blank s s' c
/-- Where a node keeps the target of a move, or the source or block of a name. -/
abbrev linkAt (node : Fin w → Bool) (link : Fin r → Bool) : Addr w r D := address 3 node blank link blank blank
/-- Where a cell of the input or of the work memory is stored. -/
abbrev dataAt (block offset : Fin w → Bool) : Addr w r D := address 4 block offset blank blank blank

@[simp] theorem long_value (l s c σ) : long (value l s c σ : Val w r D) = l := rfl
@[simp] theorem short_value (l s c σ) : short (value l s c σ : Val w r D) = s := rfl
@[simp] theorem content_value (l s c σ) : content (value l s c σ : Val w r D) = c := rfl

theorem sign_value (l s c) {σ : ℤ} (h : |σ| ≤ 1) : sign (value l s c σ : Val w r D) = σ := by
  have := abs_le.1 h
  obtain rfl | rfl | rfl : σ = -1 ∨ σ = 0 ∨ σ = 1 := by omega
  all_goals rfl

@[simp] theorem address_inj {t t' a a' b b' s₁ s₁' s₂ s₂' c c'} :
    (address t a b s₁ s₂ c : Addr w r D) = address t' a' b' s₁' s₂' c' ↔
      t = t' ∧ a = a' ∧ b = b' ∧ s₁ = s₁' ∧ s₂ = s₂' ∧ c = c' := by
  simp only [address, funext_iff, Sum.forall, Sum.elim_inl, Sum.elim_inr, decide_eq_decide]
  exact and_congr_left' ⟨fun h => (h t).1 rfl, fun h _ => by rw [h]⟩

/-- The seven addresses of a step, in terms of the values `c` that are read: the old and the new state, the name of a
cell, its block, its content, the weight with the move, and the new node. -/
def stepAddr (old new : Addr w r D) (c : Fin 7 → Val w r D) : Fin 7 → Addr w r D :=
  ![old, new, cellAt (short (c 0)) (short (c 1)), linkAt (long (c 0)) (short (c 2)), dataAt (long (c 3)) (long (c 2)),
    weightAt (short (c 0)) (short (c 1)) (content (c 4)), linkAt (long (c 0)) (short (c 5))]

/-- The weight of a step, if the new state is `new`, the new node should be `node`, and the table of weights says
`entry`. -/
def stepWeight (new entry node : Val w r D) : ℤ := if new = value (long node) (short new) blank 0 then sign entry else 0

/-- The entry of the table of weights that the step from `p` to `p'` finds in the memory `z`. -/
def entry (z : Addr w r D → Val w r D) (p p' : Val w r D) : Val w r D :=
  let cell := z (cellAt (short p) (short p'))
  let block := z (linkAt (long p) (short cell))
  z (weightAt (short p) (short p') (content (z (dataAt (long block) (long cell)))))

/-- The weight of the step from `p` to `p'`, according to the memory `z`. -/
def transition (z : Addr w r D → Val w r D) (p p' : Val w r D) : ℤ :=
  stepWeight p' (entry z p p') (z (linkAt (long p) (short (entry z p p'))))

/-- Words for everything that a machine mentions. -/
structure Encoding (w r : ℕ) (Src I Name Block Offset Node State Move : Type) where
  node : Node ↪ (Fin w → Bool)
  state : State ↪ (Fin r → Bool)
  link : Move ⊕ Name ⊕ Name ↪ (Fin r → Bool)
  block : Src ⊕ Block ↪ (Fin w → Bool)
  input : I ↪ (Fin w → Bool)
  offset : Offset ↪ (Fin w → Bool)

/-- The entries of the three tables: links, cells and weights. -/
abbrev Table (r D : ℕ) (Name Node State Move : Type) : Type :=
  Node × (Move ⊕ Name ⊕ Name) ⊕ State × State ⊕ State × (Fin r → Bool) × (Fin D → Bool)

namespace Encoding

variable {Src I Name Block Offset Node State Move : Type} (e : Encoding w r Src I Name Block Offset Node State Move)
  (m : Machine Src I (Fin D → Bool) Name Block Offset Node State Move) (y : Src → I → Fin D → Bool)

/-- A node and a state, as a value. -/
def config (p : Node × State) : Val w r D := value (e.node p.1) (e.state p.2) blank 0

/-- Where the tables and the input are stored. -/
def pinAddr : Table r D Name Node State Move ⊕ Src × I → Addr w r D
  | .inl (.inl (g, l)) => linkAt (e.node g) (e.link l)
  | .inl (.inr (.inl (s, s'))) => cellAt (e.state s) (e.state s')
  | .inl (.inr (.inr (s, s', c))) => weightAt (e.state s) s' c
  | .inr (src, i) => dataAt (e.block (.inl src)) (e.input i)

/-- What is stored there. A word that is not a state has weight 0. -/
def pinVal : Table r D Name Node State Move ⊕ Src × I → Val w r D
  | .inl (.inl (g, .inl move)) => value (e.node (m.next g move)) blank blank 0
  | .inl (.inl (g, .inr (.inl name))) => value (e.block (.inl (m.source g name))) blank blank 0
  | .inl (.inl (g, .inr (.inr name))) => value (e.block (.inr (m.block g name))) blank blank 0
  | .inl (.inr (.inl (s, s'))) => value ((m.cell s s').2.elim e.input e.offset)
      (e.link (.inr ((m.cell s s').2.map (fun _ => (m.cell s s').1) fun _ => (m.cell s s').1))) blank 0
  | .inl (.inr (.inr (s, word, c))) => Function.extend e.state
      (fun s' => value blank (e.link (.inl (m.move s s'))) blank (m.weight s s' c))
      (fun _ => value blank blank blank 0) word
  | .inr (src, i) => value blank blank (y src i) 0

theorem pinAddr_injective : (e.pinAddr (D := D)).Injective := by
  rintro ((⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩) | ⟨_, _⟩) ((⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩) | ⟨_, _⟩) <;> simp [pinAddr]

/-- Where a work cell is stored. -/
abbrev workAddr (p : Block × Offset) : Addr w r D := dataAt (e.block (.inr p.1)) (e.offset p.2)

variable [Fintype State]

/-- In a memory that holds the tables and the input, the seven reads make a step of the machine. -/
theorem sum_transition {z : Addr w r D → Val w r D} (loaded : ∀ i, z (e.pinAddr i) = e.pinVal m y i) (g : Node)
    (s : State) (ψ : Val w r D → ℝ) : ∑ p, transition z (e.config (g, s)) p * ψ p =
      ∑ s', m.weight s s' (resolve y (fun p => content (z (e.workAddr p))) (m.source g) (m.block g) (m.cell s s')) *
        ψ (e.config (m.next g (m.move s s'), s')) := by
  have links (l) : z (linkAt (e.node g) (e.link l)) = _ := loaded (.inl (.inl (g, l)))
  have cells (s') : z (cellAt (e.state s) (e.state s')) = _ := loaded (.inl (.inr (.inl (s, s'))))
  have weights (s' c) : z (weightAt (e.state s) s' c) = _ := loaded (.inl (.inr (.inr (s, s', c))))
  have inputs (src i) : z (dataAt (e.block (.inl src)) (e.input i)) = _ := loaded (.inr (src, i))
  have valid (p : Val w r D) (s') (h : short p = e.state s') : transition z (e.config (g, s)) p =
      if p = e.config (m.next g (m.move s s'), s') then
        m.weight s s' (resolve y (fun p => content (z (e.workAddr p))) (m.source g) (m.block g) (m.cell s s'))
      else 0 := by
    simp only [transition, stepWeight, entry, config, long_value, short_value, h, weights, cells, links, pinVal,
      e.state.injective.extend_apply, sign_value _ _ _ (m.abs_weight _ _ _)]
    rcases m.cell s s' with ⟨name, i | o⟩ <;> simp [resolve, inputs, pinVal] <;> rfl
  refine (Fintype.sum_of_injective (fun s' => e.config (m.next g (m.move s s'), s'))
    (fun _ _ h => e.state.injective (congrArg short h)) _ _ (fun p hp => ?_) fun s' => ?_).symm
  · by_cases h : ∃ s', e.state s' = short p
    · obtain ⟨s', h⟩ := h
      rw [valid p s' h.symm, ite_eq_right fun h => hp ⟨s', h.symm⟩]; simp
    · simp [transition, stepWeight, entry, config, weights, pinVal, Function.extend_apply' _ _ _ h, sign_value]
  · rw [valid _ s' rfl, ite_eq_left rfl]

/-- In such a memory, the mean over the configurations at all times is the total weight of the runs. -/
theorem ex_configs {z : Addr w r D → Val w r D} (loaded : ∀ i, z (e.pinAddr i) = e.pinVal m y i) (M : ℕ) :
    ((unif (Fin (M + 1) → Val w r D)).ex fun p => pin (e.config m.start) (p (.last M)) *
      (∏ t : Fin M, (Fintype.card (Val w r D) : ℝ) * transition z (p t.succ) (p t.castSucc)) *
      pin (e.config m.halt) (p 0)) =
    Fintype.card (Val w r D) * m.run y (fun p => content (z (e.workAddr p))) M m.start.1 m.start.2 := by
  obtain ⟨φ, zero, step⟩ : ∃ φ : ℕ → Val w r D → ℝ, (∀ p, φ 0 p = pin (e.config m.halt) p) ∧
      ∀ t p, φ (t + 1) p = ∑ p', transition z p p' * φ t p' :=
    ⟨Nat.rec (fun p => pin (e.config m.halt) p) fun _ φ p => ∑ p', transition z p p' * φ p',
      fun _ => rfl, fun _ _ => rfl⟩
  have runs (t g s) : φ t (e.config (g, s)) =
      Fintype.card (Val w r D) * m.run y (fun p => content (z (e.workAddr p))) t g s := by
    induction t generalizing g s with
    | zero =>
      have : (e.config (g, s) : Val w r D) = e.config m.halt ↔ (g, s) = m.halt :=
        ⟨fun h => Prod.ext (e.node.injective (congrArg long h)) (e.state.injective (congrArg short h)), congrArg _⟩
      rw [zero, pin, Machine.run]
      by_cases h : (g, s) = m.halt
      · rw [ite_eq_left h, ite_eq_left (this.2 h), Int.cast_natCast, Int.cast_one, mul_one]
      · rw [ite_eq_right h, ite_eq_right (mt this.1 h), Int.cast_zero, mul_zero]
    | succ t ih =>
      simp only [step, e.sum_transition m y loaded, ih, Machine.run, Int.cast_sum, Int.cast_mul, mul_sum, mul_left_comm]
  simp only [← zero]
  rw [ex_path (fun _ p p' => transition z p p') φ fun t _ => step t, ← runs]

/-- **The memory runs the machine.** Pin the tables, the input and the first and last configurations, and multiply the
weights of all steps. -/
theorem ex_transitions [Fintype Src] [Fintype I] [Fintype Name] [Fintype Node] [Fintype Move] [Finite Block]
    [Finite Offset] {M : ℕ} (clock : Fin (M + 1) → (Fin w → Bool) × (Fin w → Bool)) (inj : clock.Injective) :
    ((unif (Addr w r D → Val w r D)).ex fun z => (∏ i, (pin (e.pinVal m y i) (z (e.pinAddr i)) : ℝ)) *
      (pin (e.config m.start) (z (stateAt (clock (.last M)))) *
        (∏ t : Fin M, (Fintype.card (Val w r D) : ℝ) *
          transition z (z (stateAt (clock t.succ))) (z (stateAt (clock t.castSucc)))) *
        pin (e.config m.halt) (z (stateAt (clock 0))))) =
    Fintype.card (Val w r D) * (unif _).ex fun z => m.run y z M m.start.1 m.start.2 := by
  calc _ = (unif (Addr w r D → Val w r D)).ex fun z => (∏ i, (pin (e.pinVal m y i) (z (e.pinAddr i)) : ℝ)) *
        (Fintype.card (Val w r D) * m.run y (fun p => content (z (e.workAddr p))) M m.start.1 m.start.2) := ?_
    _ = _ := ?_
  · -- Average first over the configurations, which share no cell with the tables and the data.
    have states : Function.Injective fun t => (stateAt (clock t) : Addr w r D) := fun _ _ h =>
      inj (by simpa [Prod.ext_iff] using h)
    rw [← ex_unif_comp (law_extend states), ex_unif_pair]
    refine Law.ex_congr _ fun z => ?_
    have other (p : Fin (M + 1) → Val w r D) (tag a b s s' c) (h : 0 ≠ tag) :
        Function.extend (fun t => stateAt (clock t)) p z (address tag a b s s' c) = z (address tag a b s s' c) :=
      Function.extend_apply' _ _ _ (by simp [h])
    have pins (p i) : Function.extend (fun t => stateAt (clock t)) p z (e.pinAddr i) = z (e.pinAddr i) := by
      rcases i with (_ | _ | _) | _ <;> exact other _ _ _ _ _ _ _ (by decide)
    have steps (p) : transition (Function.extend (fun t => stateAt (clock t)) p z) = transition z := by
      funext q q'
      simp only [transition, entry, other p 1 _ _ _ _ _ (by decide), other p 2 _ _ _ _ _ (by decide),
        other p 3 _ _ _ _ _ (by decide), other p 4 _ _ _ _ _ (by decide)]
    have now (p : Fin (M + 1) → Val w r D) (t) :
        Function.extend (fun t => stateAt (clock t)) p z (stateAt (clock t)) = p t := states.extend_apply _ _ t
    simp only [pins, steps, now, Law.ex_const_mul]
    by_cases loaded : ∀ i, z (e.pinAddr i) = e.pinVal m y i
    · rw [e.ex_configs m y loaded]
    · obtain ⟨i, hi⟩ := not_forall.1 loaded
      rw [prod_eq_zero (mem_univ i) (by rw [pin, ite_eq_right hi, Int.cast_zero]), zero_mul, zero_mul]
  · -- Then average over the pinned cells. The work cells are still uniform.
    have work : law (fun (z : Addr w r D → Val w r D) p => content (z (e.workAddr p))) = unif _ :=
      (law_comp (law_restrict (e := e.workAddr) (by rintro ⟨_, _⟩ ⟨_, _⟩; simp)) fun z p => content (z p)).trans
        (law_pi_unif fun _ => law_restrict (e := fun i => (.inr (.inr (.inl i)) : ValBit w r D)) (by intro _ _; simp))
    rw [← ex_unif_comp (law_extend e.pinAddr_injective), ex_unif_pair, ← ex_unif_comp work, ← Law.ex_const_mul]
    refine Law.ex_congr _ fun z => ?_
    have apart (c p) : Function.extend e.pinAddr c z (e.workAddr p) = z (e.workAddr p) :=
      Function.extend_apply' _ _ _ (by simp [pinAddr])
    simp only [e.pinAddr_injective.extend_apply, apart]
    exact ex_pin _ fun _ => _

end Encoding

end ThresholdCircuits.Universal
