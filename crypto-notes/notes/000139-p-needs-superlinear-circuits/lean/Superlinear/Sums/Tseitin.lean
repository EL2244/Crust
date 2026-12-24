import Superlinear.Sums.ArraySums
import Superlinear.Gates.Reads

/-! # A circuit is a sum (Step 1 of Proposition 8.4)

This is Tseitin's transformation. Guess a value for every gate. A gate contributes a factor 1 if its wires are
consistent, and 0 if they are not, so everything vanishes except the true guess. Done at every site, this turns an array
count into a sum of products of factors that each read three variables. -/

noncomputable section
namespace Superlinear
open Complexity Finset Translations

/-! ## One circuit -/

section
variable {α : Type} [Bits α] {n s : ℕ} {S : Set (α → F2)}

/-- The wires `S` of a circuit, which are functions of its input, are pinned down by `n` checks on `n` new variables. -/
structure PinsDown (S : Set (α → F2)) (values : α → Word n) (check : Fin n → α × Word n → Prop) : Prop where
  /-- Each check reads three bits of the input and the variables. -/
  reads : ∀ i, Reads 3 (check i)
  /-- Only one setting of the variables passes all checks. -/
  unique : ∀ x y, (∀ i, check i (x, y)) ↔ y = values x
  /-- In this setting, every wire can be read off one bit. -/
  wires : ∀ w ∈ S, ∃ w' : α × Word n → F2, Reads 1 w' ∧ ∀ x, w' (x, values x) = w x

theorem Reads.of_wire {w : α → F2} (h : HasCirc w 0) : Reads 1 w := ((Reads.all fun b : F2 => b).comp h).mono (by simp)

/-- Without gates there is nothing to guess. We still take one variable, which is always 0, so that a factor with fewer
than three arguments has something to ignore. -/
theorem pinsDown_inputs : PinsDown (inputs α) (fun _ => (0 : Word 1)) fun _ p => p.2 = 0 where
  reads _ := ((Reads.all fun y : Word 1 => y = 0).comp (Circ.snd Circ.id)).mono (by simp)
  unique x y := by simp
  wires w hw :=
    ⟨fun p => w p.1, .of_wire (IsProj.comp_circ (g := w) (fun _ => hw) (Circ.fst Circ.id)), fun _ => rfl⟩

/-- One more gate takes one more variable and one more check. -/
theorem PinsDown.gate {values : α → Word n} {check : Fin n → α × Word n → Prop} (h : PinsDown S values check)
    (op : F2 → F2 → F2) {a b : α → F2} (ha : a ∈ S) (hb : b ∈ S) :
    ∃ (values' : α → Word (n + 1)) (check' : _), PinsDown (insert (fun x => op (a x) (b x)) S) values' check' := by
  obtain ⟨a', readsA, valueA⟩ := h.wires a ha
  obtain ⟨b', readsB, valueB⟩ := h.wires b hb
  -- The new variable comes first.
  let old (p : α × Word (n + 1)) : α × Word n := (p.1, fun i => p.2 i.succ)
  have wiring : HasCirc old 0 := by unfold old; gates
  have new : Reads 1 fun p : α × Word (n + 1) => p.2 0 := .of_wire (by gates)
  have newCheck : Reads 3 fun p : α × Word (n + 1) => p.2 0 = op (a' (old p)) (b' (old p)) :=
    (new.pair ((readsA.pair readsB).comp wiring)).map fun x => x.1 = op x.2.1 x.2.2
  refine ⟨fun x => Fin.cons (op (a x) (b x)) (values x),
    Fin.cons (fun p => p.2 0 = op (a' (old p)) (b' (old p))) fun i p => check i (old p),
    Fin.cases newCheck fun i => (h.reads i).comp wiring, fun x y => ?_, ?_⟩
  · rw [Fin.forall_fin_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, old, h.unique]
    constructor
    · rintro ⟨head, tail⟩
      rw [tail, valueA, valueB] at head
      exact funext (Fin.cases head (congrFun tail))
    · rintro rfl
      simp [valueA, valueB]
  · rintro w (rfl | hw)
    · exact ⟨_, new, fun _ => rfl⟩
    · obtain ⟨w', reads, value⟩ := h.wires w hw
      exact ⟨_, reads.comp wiring, value⟩

/-- **Tseitin's transformation.** -/
theorem tseitin (circuit : AddGates (inputs α) n S) :
    ∃ (values : α → Word (n + 1)) (check : _), PinsDown S values check := by
  induction circuit with
  | start => exact ⟨_, _, pinsDown_inputs⟩
  | gate op _ ha hb ih =>
    obtain ⟨values, check, pinned⟩ := ih
    exact pinned.gate op ha hb

/-- A factor with the values 0, 1 and -1 that reads at most three bits. -/
structure IsLocalFactor (f : α → ℝ) : Prop where
  reads : Reads 3 f
  values : ∀ x, HasHeight 0 (f x)

/-- A list of local factors can be filled up with factors 1. -/
theorem pad_local_factors {ι : Type} [Fintype ι] {factor : ι → α → ℝ} (h : ∀ i, IsLocalFactor (factor i)) (Q : Type)
    [Fintype Q] (enough : Fintype.card ι ≤ Fintype.card Q) :
    ∃ padded : Q → α → ℝ, (∀ q, IsLocalFactor (padded q)) ∧ ∀ x, ∏ q, padded q x = ∏ i, factor i x := by
  obtain ⟨name⟩ := Function.Embedding.nonempty_of_card_le enough
  refine ⟨Function.extend name factor fun _ _ => 1, fun q => ?_, fun x => ?_⟩
  · by_cases used : ∃ i, name i = q
    · obtain ⟨i, rfl⟩ := used
      rw [name.injective.extend_apply]
      exact h i
    · rw [Function.extend_apply' _ _ q used]
      exact ⟨.const _, fun _ => .one⟩
  · symm
    exact Fintype.prod_of_injective name name.injective _ _
      (fun q other => congrFun (Function.extend_apply' _ _ q other) x)
      fun i => (congrFun (name.injective.extend_apply _ _ i) x).symm

/-- A signed circuit of `s` gates is a sum of products of `s + 2` local factors: the checks, and one for the output. -/
theorem signedCircuit_local_factors {σ : α → F2 × F2} (h : HasCirc σ s) (Q : Type) [Fintype Q]
    (enough : s + 2 ≤ Fintype.card Q) :
    ∃ n ≤ s, ∃ factor : Q → α × Word (n + 1) → ℝ, (∀ q, IsLocalFactor (factor q)) ∧
      ∀ x, signedValue (σ x) = ∑ y, ∏ q, factor q (x, y) := by
  obtain ⟨n, few, S, circuit, outputs⟩ := h
  obtain ⟨values, check, pinned⟩ := tseitin circuit
  obtain ⟨first, readsFirst, valueFirst⟩ := pinned.wires (fun x => (σ x).1) (outputs (.inl ()))
  obtain ⟨second, readsSecond, valueSecond⟩ := pinned.wires (fun x => (σ x).2) (outputs (.inr ()))
  let factor : Fin (n + 1 + 1) → α × Word (n + 1) → ℝ :=
    Fin.cons (fun p => signedValue (first p, second p)) fun i p => 𝟙[check i p]
  have isLocal : ∀ i, IsLocalFactor (factor i) := Fin.cases
    ⟨((readsFirst.pair readsSecond).map signedValue).mono (by omega), fun _ => hasHeight_signedValue _⟩
    fun i => ⟨(pinned.reads i).map ind, fun _ => .ind _⟩
  obtain ⟨padded, isLocal, same⟩ := pad_local_factors isLocal Q (by rw [Fintype.card_fin]; omega)
  refine ⟨n, few, padded, isLocal, fun x => ?_⟩
  simp only [same, Fin.prod_univ_succ (n := n + 1), factor, Fin.cons_zero, Fin.cons_succ]
  simp only [prod_ind, pinned.unique, mul_comm _ (ind _), sum_ind_eq, valueFirst, valueSecond]

end

/-! ## The circuits of all sites -/

variable {G J W : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] [Fintype J] [DecidableEq J] [Fintype W]

/-- A local factor of an array is a table of three variables. Its argument `i` is the variable `(arg i).2` at the offset
`(arg i).1`. -/
theorem IsLocalFactor.exists_table [Nonempty W] {f : (G → W → F2) → ℝ} (h : IsLocalFactor f) :
    ∃ (arg : Fin 3 → G × W) (table : Word 3 → F2 × F2),
      ∀ Y, f Y = signedValue (table fun i => Y (arg i).1 (arg i).2) := by
  obtain ⟨S, few, depends⟩ := h.reads
  choose code isCode using fun Y => (h.values Y).exists_signedValue
  obtain ⟨number⟩ := Function.Embedding.nonempty_of_card_le (α := S) (β := Fin 3) (by simpa using few)
  let arg : Fin 3 → G × W := Function.extend number (fun j => (j.1.1, j.1.2.1)) fun _ => Classical.arbitrary _
  let view (Y : G → W → F2) : Word 3 := fun i => Y (arg i).1 (arg i).2
  -- The table evaluates `f` on some array that has the three given bits.
  refine ⟨arg, fun y => code (Function.invFun view y), fun Y => ?_⟩
  refine (depends _ _ fun j hj => ?_).trans (isCode _)
  have seen (Y : G → W → F2) : bit j Y = view Y (number ⟨j, hj⟩) := by
    simp only [view, arg, number.injective.extend_apply]; rfl
  rw [seen, seen]
  exact congrFun (Function.invFun_eq (f := view) ⟨Y, rfl⟩).symm _

/-- Let `Φ` be a count of an array `D` with the bits `J` at each site. Give every site further bits `W`, for the
variables and the gates of its circuit. Then `Φ` is the sum over these of a product of local factors, one for each site
and each `q`. We say this by summing `Φ` against an arbitrary function `f` of `D`. -/
theorem IsArrayCount.local_factors {Φ : (G → J → F2) → ℝ} {s : ℕ} (h : IsArrayCount (arrays _ _) Φ s) (Q : Type)
    [Fintype Q] (enough : s + 2 ≤ Fintype.card Q) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (_ : Nonempty W) (factor : Q → (G → J ⊕ W → F2) → ℝ),
      Fintype.card W ≤ 2 * s + 1 ∧ (∀ q, IsLocalFactor (factor q)) ∧
      ∀ f : (G → J → F2) → ℝ, ∑ D, Φ D * f D =
        ∑ Y : G → J ⊕ W → F2, (∏ a, ∏ q, factor q fun b => Y (b + a)) * f fun a j => Y a (.inl j) := by
  obtain ⟨γ, _, _, σ, short, circuit, value⟩ := h
  obtain ⟨n, few, factor, isLocal, guessed⟩ := signedCircuit_local_factors circuit Q enough
  have : DecidableEq (Idx γ) := Classical.decEq _
  -- One array of bits holds `D`, the old variables and the values of the gates.
  let parts : (G → J ⊕ Idx γ ⊕ Fin (n + 1) → F2) ≃ (G → J → F2) × (G → γ) × (G → Word (n + 1)) :=
    { toFun Y :=
        (fun a j => Y a (.inl j), fun a => ofBits γ fun i => Y a (.inr (.inl i)), fun a i => Y a (.inr (.inr i)))
      invFun p a := Sum.elim (p.1 a) (Sum.elim (bit · (p.2.1 a)) (p.2.2 a))
      left_inv Y := by funext a j; rcases j with j | j | j <;> simp
      right_inv p := Prod.ext rfl (Prod.ext (funext fun a => ext_bits fun i => bit_ofBits _ i) rfl) }
  -- A site sees the first two, and its own gates.
  let seen (Y : G → J ⊕ Idx γ ⊕ Fin (n + 1) → F2) := (((parts Y).1, (parts Y).2.1), (parts Y).2.2 0)
  have wiring : HasCirc seen 0 := by simp only [seen, parts, Equiv.coe_fn_mk]; gates
  refine ⟨Idx γ ⊕ Fin (n + 1), inferInstance, inferInstance, ⟨.inr 0⟩, fun q Y => factor q (seen Y),
    by lengths; rw [card_idx]; omega, fun q => ⟨(isLocal q).reads.comp wiring, fun _ => (isLocal q).values _⟩,
    fun f => ?_⟩
  simp only [value, guessed, Fintype.prod_sum, sum_mul, ← Fintype.sum_prod_type']
  rw [← parts.sum_comp]
  simp only [seen, parts, Equiv.coe_fn_mk, arrays_act, zero_add]

end Superlinear
