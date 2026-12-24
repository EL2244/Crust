import OneHardCode.Garbling.Degree
import OneHardCode.Garbling.Sharings
import OneHardCode.Garbling.Sealed
import OneHardCode.Ring.Graphs

/-!
# Gates lower the degree of a program

Let the `t + 1` variables of a monomial select one share of a sharing. The value of that share is the monomial times the sum of
all shares, plus a function of degree `t`. Now give each node of a program one such *gate* for each monomial, and call the sum of
the parts of degree `t` the mask of the node. An edge multiplies the next mask by one bit, which gives degree `t + 1`. Each
coefficient of that product is published on a *wire*, hidden by the sum of the shares of its gate.

The masks cancel along the program, so a short sum of shares and wires equals the output plus the first mask. That sum uses one
share of each gate, so it does not spoil the look of the list.

This takes the place of Lemmas 15.8 and 15.9. The paper builds its list from the inputs forwards, by adding shares along affine
forms in the wires. Going from the outputs backwards gives a closed formula for each entry.
-/

noncomputable section
namespace OneHardCode.Planting
open Complexity Cryptography Fintype

variable {P K V N Q ι α : Type} [AddCommGroup P] [Fintype K] [AddCommGroup V] {noise : Set V} {uniform : Prop}
  {t a c u : ℕ} {ε : ℝ}

/-! ## Gates -/

/-- A *gate* is one sample of a sharing: a list, and one share for each value of `t` bits. -/
abbrev Gate (ι V : Type) (t : ℕ) : Type := (ι → V) × (Str t → (ι → V) → V)

/-- The sum of all shares of a gate. -/
def Gate.total (g : Gate ι V t) : V := ∑ β, g.2 β g.1

/-- One long list, which holds the list and the wire of each gate. -/
def layOut (x : Q → (ι → V) × V) (i : Q × (ι ⊕ Unit)) : V := Sum.elim (x i.1).1 (fun _ => (x i.1).2) i.2

theorem layOut_affine : Affine (layOut : (Q → (ι → V) × V) → _) := by unfold layOut; affine

theorem law_layOut [Finite Q] [Finite ι] [Finite V] : law (layOut : (Q → (ι → V) × V) → _) = unif _ :=
  law_onto (fun Λ => ⟨fun q => (fun i => Λ (q, .inl i), Λ (q, .inr ())), by funext ⟨q, i⟩; cases i <;> rfl⟩) layOut_affine

variable [Module F2 V]

/-- The mask of a node: for each of its gates, the selected share without its part of top degree. -/
def gateMask (gates : Monomial K (t + 1) → Gate ι V (t + 1)) (y : K → F2) : V :=
  ∑ B, ((gates B).2 (factors B y) (gates B).1 + monomials y B • (gates B).total)

theorem degree_gateMask (gates : Monomial K (t + 1) → Gate ι V (t + 1)) : Degree t (gateMask gates) :=
  .sum _ fun B _ => by
    simpa only [prod_factors, Gate.total] using Degree.top_coefficient (fun β => (gates B).2 β (gates B).1) (factors_affine B)

/-- A label times a mask has degree `t + 1`, with coefficients that are affine in the public data. -/
theorem Literal.exists_coefficients {label : P × (K → F2) → F2} (h : Literal label) {mask : (K → F2) → V}
    (degree : Degree t mask) :
    ∃ C : P → Monomial K (t + 1) → V, Affine C ∧ ∀ p y, codeword (C p) (monomials y) = label (p, y) • mask y := by
  cases h with
  | @data b h =>
    obtain ⟨C, hC⟩ := (degree.mono t.le_succ).exists_coefficients
    exact ⟨fun p B => b p • C B, by affine, fun p y => by simp only [← hC, codeword_def, Finset.smul_sum, smul_comm (b p)]⟩
  | key i =>
    obtain ⟨C, hC⟩ := (degree.smul (b := fun y => y i) (by affine)).exists_coefficients
    exact ⟨fun _ => C, .const _, fun _ => hC⟩

section
variable {label : P × (K → F2) → F2} (h : Literal label) (gates : Monomial K (t + 1) → Gate ι V (t + 1))

/-- The coefficients of the label of an edge times the mask of the node that it leads to. -/
def Literal.timesMask : P → Monomial K (t + 1) → V := (h.exists_coefficients (degree_gateMask gates)).choose

theorem Literal.timesMask_affine : Affine (h.timesMask gates) := (h.exists_coefficients (degree_gateMask gates)).choose_spec.1

theorem Literal.codeword_timesMask (p : P) (y : K → F2) :
    codeword (h.timesMask gates p) (monomials y) = label (p, y) • gateMask gates y :=
  (h.exists_coefficients (degree_gateMask gates)).choose_spec.2 p y

end

/-- What a trace adds up at the node `n`: one share of each gate, and the wires whose monomials are one. -/
def visit (y : K → F2) (shares : N × Monomial K t → (ι → V) → V) (n : N) (Λ : (N × Monomial K t) × (ι ⊕ Unit) → V) : V :=
  ∑ B, (shares (n, B) (fun i => Λ ((n, B), .inl i)) + monomials y B • Λ ((n, B), .inr ()))

theorem short_visit (y : K → F2) {shares : N × Monomial K t → (ι → V) → V} (short : ∀ q, Short noise u (shares q)) (n : N) :
    Short noise (card (Monomial K t) * (u + 1)) (visit y shares n) :=
  (SumOf.sum_univ fun B : Monomial K t => ((short (n, B)).within fun i => ((n, B), (.inl i : ι ⊕ Unit))).add
    (SumOf.smul (short_entry ((n, B), (.inr () : ι ⊕ Unit))) (monomials y B))).congr (funext fun _ => Finset.sum_apply _ _ _)

/-! ## The list and the trace of a program -/

namespace Graph
variable [Fintype α] {F : P × (K → F2) → α → F2} {size cost : ℕ} (G : Graph F size cost)

/-- There is one gate for each node or output, and each monomial. -/
abbrev GateIndex (t : ℕ) : Type := (G.Node ⊕ α) × Monomial K (t + 1)

variable (values : P → α → V) (gates : G.GateIndex t → Gate ι V (t + 1)) (p : P) (y : K → F2)

/-- The wires of a node carry the coefficients of what its edges lead to, and those of an output carry its value. -/
def carried : G.Node ⊕ α → Monomial K (t + 1) → V :=
  Sum.elim (fun n => ∑ e, (G.literal n e).timesMask (fun B => gates (G.next n e, B)) p) fun o => constant (values p o)

/-- **The garbled list.** Each gate contributes its own list and one wire, on which the sum of its shares hides a coefficient.
The input `y` is not needed to write it down. -/
def garbledList : G.GateIndex t × (ι ⊕ Unit) → V :=
  layOut fun q => ((gates q).1, (gates q).total) + (0, G.carried values gates p q.1 q.2)

/-- The sum of the visits to some nodes and outputs. -/
def visits (shares : G.GateIndex t → (ι → V) → V) (live : (G.Node → F2) × (α → F2)) : (G.GateIndex t × (ι ⊕ Unit) → V) → V :=
  codeword (fun n => visit y shares (.inl n)) live.1 + codeword (fun o => visit y shares (.inr o)) live.2

/-- **The trace** visits the active nodes and outputs, and takes the shares that `y` selects. -/
def garbledTrace : (G.GateIndex t × (ι ⊕ Unit) → V) → V :=
  G.visits y (fun q => (gates q).2 (factors q.2 y)) (G.active (p, y), F (p, y))

/-- A visit gives the mask of the node plus the masks that its open edges lead to, so the trace telescopes. -/
theorem garbledTrace_garbledList : G.garbledTrace gates p y (G.garbledList values gates p) =
    gateMask (fun B => gates (.inl G.start, B)) y + codeword (values p) (F (p, y)) := by
  have value (n) : visit y (fun q => (gates q).2 (factors q.2 y)) n (G.garbledList values gates p) =
      gateMask (fun B => gates (n, B)) y + codeword (G.carried values gates p n) (monomials y) := by
    simp only [visit, garbledList, layOut, gateMask, codeword_def, Sum.elim_inl, Sum.elim_inr, Prod.mk_add_mk, add_zero, smul_add,
      Finset.sum_add_distrib, add_assoc]
  have telescopes := G.telescopes (p, y) V fun n => gateMask (fun B => gates (n, B)) y
  simp only [sum_bool] at telescopes
  simp only [garbledTrace, visits, Pi.add_apply, codeword_at, value, carried, Sum.elim_inl, Sum.elim_inr, sum_bool,
    codeword_add_left, Literal.codeword_timesMask, codeword_constant, telescopes]
  rw [codeword_plus, add_assoc, add_add_cancel_left]

theorem short_garbledTrace (short : ∀ q β, Short noise u ((gates q).2 β)) :
    Short noise (3 * cost * (card (Monomial K (t + 1)) * (u + 1))) (G.garbledTrace gates p y) :=
  have each := short_visit y fun q : G.GateIndex t => short q (factors q.2 y)
  (((G.sparse (p, y)).combination fun n => each (.inl n)).add
    ((G.sparse_output (p, y)).combination fun o => each (.inr o))).mono (by ring_nf; rfl)

theorem garbledList_affine (linear : Affine values) : Affine (G.garbledList values gates) := by
  have edges (n e) := (G.literal n e).timesMask_affine fun B => gates (G.next n e, B)
  have constants := constant_affine (K := K) (V := V) (t := t + 1)
  have wires (n) : Affine fun p => G.carried values gates p n := by
    cases n <;> simp only [carried, Sum.elim_inl, Sum.elim_inr] <;> affine
  have entries : Affine fun p (q : G.GateIndex t) => ((gates q).1, (gates q).total) + (0, G.carried values gates p q.1 q.2) := by
    affine
  exact (entries.map layOut_affine :)

theorem ands_garbledTrace : Ands (fun p => G.garbledTrace gates p y) (2 * size) :=
  ((G.efficient.pre fun p : P => ((p, y), 1)).post (G.visits y fun q => (gates q).2 (factors q.2 y))
    (by unfold visits; affine)).congr fun p => by simp only [garbledTrace, one_smul]

/-- **The list looks fresh, given the trace** (Lemma 15.8). What a wire carries depends only on the gates of later nodes. So the
gates can be replaced from the first to the last, each being seen only through its list, its total and one share. -/
theorem looksLike_garbledList [Finite V] (S : Sharing noise uniform (t + 1) a c ε) :
    LooksLike (card (G.GateIndex t) * ε)
      ((S.sample.iid (G.GateIndex t)).map fun gates => (G.garbledTrace gates p y, G.garbledList values gates p))
      (((S.ideal.prod (unif V)).iid (G.GateIndex t)).map layOut) := by
  have invariant (z : V) : (S.ideal.prod (unif V)).map (· + (0, z)) = S.ideal.prod (unif V) := by
    nest
    simp only [Prod.mk_add_mk, add_zero]
    exact S.ideal.bind_congr fun Λ => law_shift z fun v => (Λ, v)
  let rank : G.Node ⊕ α → ℕ := Sum.elim G.rank fun _ => Finset.univ.sup G.rank + 1
  have increases (n e) : rank (.inl n) < rank (G.next n e) := by
    rcases next : G.next n e with b | o
    exacts [G.acyclic _ _ _ next, Nat.lt_succ_of_le (Finset.le_sup (f := G.rank) (Finset.mem_univ n))]
  have hybrid := LooksLike.triangular (fun q : G.GateIndex t => S.secure (factors q.2 y)) (fun q => rank q.1)
    (fun gates q => (0, G.carried values gates p q.1 q.2)) (fun _ _ => invariant _) <| by
      rintro ⟨n | o, B⟩ gates gates' same
      · have agree (e B) : gates (G.next n e, B) = gates' (G.next n e, B) := same _ (increases n e)
        simp only [carried, Sum.elim_inl, agree]
      · rfl
  exact hybrid.map (fun shares => G.visits y shares (G.active (p, y), F (p, y))) layOut (by unfold visits visit; affine)
    layOut_affine

end Graph

/-! ## Garbled programs -/

variable [Finite V]

/-- **A garbled program.** On each input, a short *trace* through the list gives `f` plus a function of degree `t`. The list looks
like a fresh sample even to someone who knows the trace. -/
structure Garbled (noise : Set V) (uniform : Prop) (f : P → (K → F2) → V) (t a c : ℕ) (ε : ℝ) extends ListLaw V uniform a where
  Coins : Type
  coins : Law Coins
  list : Coins → P → Entry → V
  mask : Coins → (K → F2) → V
  trace : Coins → P → (K → F2) → (Entry → V) → V
  correct : ∀ ω p y, trace ω p y (list ω p) = mask ω y + f p y
  degree : ∀ ω, Degree t (mask ω)
  short : ∀ ω ∈ coins.support, ∀ p y, Short noise (2 ^ c) (trace ω p y)
  secure : ∀ p y, LooksLike ε (coins.map fun ω => (trace ω p y, list ω p)) ideal
  /-- A reduction can compute the list from the public data, -/
  list_affine : ∀ ω, Affine (list ω)
  /-- and the trace too, if it knows the input. -/
  efficient : ∀ ω y, Ands (fun p => trace ω p y) (2 ^ a)

/-- A sharing with `2 ^ (t + 1)` shares garbles any program, up to degree `t`. -/
theorem Sharing.garble {f : P → (K → F2) → V} (S : Sharing noise uniform (t + 1) a c ε) (h : Computes f a c)
    (few : card (Monomial K (t + 1)) ≤ 2 ^ c) (large : 100 ≤ c) (le : c ≤ a) :
    Nonempty (Garbled noise uniform f t (5 * a) (7 * c) (2 ^ (4 * a) * ε)) := by
  obtain ⟨α, _, values, F, outputs, linear, program, eq⟩ := h
  obtain ⟨G⟩ := program.graph
  have nodes := G.card_le
  have entries := S.card_le
  have nonneg := S.nonneg
  have gates : card (G.GateIndex t) ≤ 2 ^ (3 * a + 1) := by simp only [card_prod, card_sum]; count_bits
  exact ⟨{
    Entry := G.GateIndex t × (S.Entry ⊕ Unit)
    card_le := by rw [card_prod, card_sum, card_unit]; count_bits
    ideal := ((S.ideal.prod (unif V)).iid (G.GateIndex t)).map layOut
    ideal_eq := fun h => by rw [S.ideal_eq h, unif_prod_unif, ← unif_fun]; exact law_layOut
    Coins := G.GateIndex t → Gate S.Entry V (t + 1)
    coins := S.sample.iid _
    list := G.garbledList values
    mask := fun gates => gateMask fun B => gates (.inl G.start, B)
    trace := G.garbledTrace
    correct := fun gates p y => by rw [G.garbledTrace_garbledList, eq]
    degree := fun _ => degree_gateMask _
    short := fun gates drawn p y =>
      (G.short_garbledTrace gates p y fun q => S.short _ (Law.mem_support_pi.1 drawn q)).mono (by count_bits)
    secure := fun p y => (G.looksLike_garbledList values p y S).mono (by count_bits)
    list_affine := fun gates => G.garbledList_affine values gates linear
    efficient := fun gates y => (G.ands_garbledTrace gates y).mono (by count_bits) }⟩

end OneHardCode.Planting
