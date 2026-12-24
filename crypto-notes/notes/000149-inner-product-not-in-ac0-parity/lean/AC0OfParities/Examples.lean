import AC0OfParities.Asymptotics
import AC0OfParities.Granularity
import Shared.Probability.Conditioning
import Shared.Probability.Distance

/-!
# Checks of the definitions

The proofs do not use this file. It shows that our circuits include those of Definition 1.1, that large circuits do compute inner
product, and that the other definitions say what they should.
-/

namespace AC0OfParities

open Complexity Finset

variable {ι V : Type} {h : ℕ}

/-- The parities are the functions `a · z + b`. -/
theorem mem_parities_iff [Fintype V] {p : (V → ZMod 2) → ZMod 2} : p ∈ parities V ↔ ∃ a b, ∀ z, p z = a ⬝ᵥ z + b :=
  hasDegreeLEIn_one_iff

/-! ## Circuits with explicit NOT gates -/

def notGate : Gate := ⟨1, fun x => !x 0⟩

theorem andOr_of_and_or {g : Gate} (hg : ∃ k, g = .and k ∨ g = .or k) : GateSet.andOr g := by
  obtain ⟨k, rfl | rfl⟩ := hg
  · exact .of ⟨k, rfl⟩
  · refine ⟨.and k, ⟨k, rfl⟩, fun _ => true, true, congrArg (Gate.mk k) (funext fun x => ?_)⟩
    change decide (∃ i, x i = true) = (true ^^ decide (∀ i, (true ^^ x i) = true))
    rw [Bool.eq_iff_iff]
    simp

/-- A circuit as in Definition 1.1, whose NOT gates count in the size but not in the depth, is a circuit in our sense, of no
greater size or depth. Here `depth j` bounds the number of AND and OR gates on a path to the gate `j`.
As in the paper's theorems, `h ≥ 1`. -/
theorem inSizeDepth_of_not_gates (C : Circuit ι Unit) (depth : Fin C.size → ℕ) (hh : 1 ≤ h)
    (le : ∀ j, C.out () = .gate j → depth j ≤ h)
    (gates : ∀ j, C.gate j = notGate ∧ (∀ a i, C.arg j a = .gate i → depth i ≤ depth j) ∨
      (∃ k, C.gate j = .and k ∨ C.gate j = .or k) ∧ 1 ≤ depth j ∧ ∀ a i, C.arg j a = .gate i → depth i < depth j) :
    InSizeDepth .andOr (C.eval · ()) C.size h := by
  classical
  let S : Finset ((ι → Bool) → Bool) := univ.image fun j x => C.value x j
  have mem (j) : (C.value · j) ∈ (S : Set ((ι → Bool) → Bool)) := mem_image_of_mem _ (mem_univ j)
  -- Each wire, or its negation, is computed at the same depth without NOT gates.
  let Computed (d : ℕ) (w : Source ι C.size) := ∃ t, InNetwork .andOr S d fun x => t ^^ C.wire x w
  have wires {d} (w : Source ι C.size) (hw : ∀ i, w = .gate i → depth i ≤ d ∧ Computed (depth i) (.gate i)) : Computed d w := by
    rcases w with i | b | i
    · exact ⟨false, by simpa using .input d i⟩
    · exact ⟨false, by simpa using .const d b⟩
    · exact (hw i rfl).2.imp fun _ network => network.mono subset_rfl (hw i rfl).1
  have computed : ∀ j, Computed (depth j) (.gate j) := C.gate_induction fun j ih => by
    obtain ⟨isNot, below⟩ | ⟨isAndOr, pos, below⟩ := gates j
    · obtain ⟨a, negates⟩ : ∃ a, ∀ x, (C.gate j).fn x = !x a := by rw [isNot]; exact ⟨(0 : Fin 1), fun _ => rfl⟩
      obtain ⟨t, network⟩ := wires (C.arg j a) fun i read => ⟨below a i read, ih a i read⟩
      refine ⟨!t, ?_⟩
      convert network using 2 with x
      rw [show C.wire x (.gate j) = _ from C.value_eq x j, negates, Bool.not_xor_not]
    · choose t network using fun a => wires (d := depth j - 1) (C.arg j a) fun i read =>
        ⟨Nat.le_sub_one_of_lt (below a i read), ih a i read⟩
      have := InNetwork.gate (g := (C.gate j).negate t false) (GateSet.withNegations.negate (andOr_of_and_or isAndOr) _ _) network
      simp only [Gate.negate, Bool.false_xor, ← Bool.xor_assoc, Bool.xor_self, ← C.value_eq, Nat.sub_add_cancel pos] at this
      exact ⟨false, by simpa [GateSet.andOr] using this (mem j)⟩
  -- A negation at the output is absorbed by the last gate.
  have absorb {d f} (network : InNetwork .andOr S d f) (le : d ≤ h) (t : Bool)
      (mem : (t ^^ f ·) ∈ (S : Set ((ι → Bool) → Bool))) : InNetwork .andOr S h (t ^^ f ·) := by
    cases network with
    | input _ i =>
      exact (InNetwork.gate (g := ⟨1, fun x => t ^^ x 0⟩) (h := fun _ x => x i)
        (GateSet.andOr_iff.2 ⟨fun _ => true, t, by simp⟩) (fun _ => .input 0 i) mem).mono subset_rfl hh
    | const _ b => exact .const h _
    | @gate _ g _ hg arguments _ =>
      obtain ⟨s, b, eq⟩ := GateSet.andOr_iff.1 hg
      exact (InNetwork.gate (g := ⟨g.arity, (t ^^ g.fn ·)⟩) (GateSet.andOr_iff.2 ⟨s, t ^^ b, by simp [eq]⟩) arguments mem).mono
        subset_rfl le
  refine inSizeDepth_iff_network.2 ⟨S, card_image_le.trans (by simp), ?_⟩
  simp only [C.eval_eq]
  rcases output : C.out () with i | b | j
  · exact .input h i
  · exact .const h b
  · obtain ⟨t, network⟩ := computed j
    simpa using absorb network (le j output) t (by simpa using mem j)

/-! ## Upper bounds -/

/-- Every function of `n` bits has a circuit of depth 2 and size `2 ^ n + 1`. So the hypotheses of the lower bounds can be met. -/
theorem hasCircuit_depth_two [Fintype V] [DecidableEq V] (f : (V → ZMod 2) → ZMod 2) :
    HasCircuit (parities V) f (2 ^ Fintype.card V + 1) 2 := by
  let input (v : V) : parities V := ⟨_, hasDegreeLE_apply v⟩
  have term (a : {a // f a = 1}) := (inSizeDepth_forall (fun v => toBool (a.1 v)) false).rename input
  refine ⟨_, (InSizeDepth.any term).mono ?_ le_rfl, fun z => ?_⟩
  · simpa using Fintype.card_subtype_le (f · = 1)
  · have inj : ∀ a b, toBool a = toBool b ↔ a = b := by decide
    rw [toBool]
    simp [input, inj, ← funext_iff]

/-- A sum of `a` functions costs two more levels and `2 ^ a + 1` more gates. -/
theorem HasCircuit.sum {Ω : Type} {A : Set (Ω → ZMod 2)} {a s : ℕ} {f : Fin a → Ω → ZMod 2} (hf : ∀ i, HasCircuit A (f i) s h) :
    HasCircuit A (fun z => ∑ i, f i z) (a * s + (2 ^ a + 1)) (h + 2) := by
  choose C hC eq using hf
  have term (v : {v : Fin a → Bool // ∑ i, ofBool (v i) = 1}) := inSizeDepth_forall v.1 false
  refine ⟨_, ((InSizeDepth.any term).comp (MapInSizeDepth.pi (F := fun x i => C i x) hC)).mono ?_ le_rfl, fun z => ?_⟩
  · simpa using Fintype.card_subtype_le fun v : Fin a → Bool => ∑ i, ofBool (v i) = 1
  · conv_rhs => rw [toBool]
    simp [eq, ← funext_iff]

/-- The usual circuit for inner product: a tree of sums, of size `2 ^ O(m ^ (1 / j))` in depth `2j + 1`. So the exponent in
Theorem 1.2(a) has to fall with the depth, and for `a = 2` polynomial size is enough in logarithmic depth. -/
theorem hasCircuit_IP_pow (a j : ℕ) : HasCircuit (parities _) (IP (a ^ j)) ((a + 1) ^ j * (2 ^ a + 1)) (2 * j + 1) := by
  suffices ∀ (Ω : Type) (A : Set (Ω → ZMod 2)) (f : Fin (a ^ j) → Ω → ZMod 2), (∀ i, HasCircuit A (f i) 1 1) →
      HasCircuit A (fun z => ∑ i, f i z) ((a + 1) ^ j * (2 ^ a + 1)) (2 * j + 1) by
    refine this _ _ _ fun i => ?_
    let input (b : Bool) : parities (Fin (a ^ j) ⊕ Fin (a ^ j)) := ⟨_, hasDegreeLE_apply (cond b (.inl i) (.inr i))⟩
    have product : ∀ x y : ZMod 2, (toBool y && toBool x) = toBool (x * y) := by decide
    exact ⟨_, (inSizeDepth_forall (fun _ => true) false).rename input, fun z => by simp [input, product]⟩
  intro Ω A
  induction j with
  | zero =>
    intro f hf
    rw [funext fun z => show ∑ i, f i z = f (0 : Fin 1) z from Fin.sum_univ_one (f · z)]
    exact (hf _).mono (by simp) le_rfl
  | succ j ih =>
    intro f hf
    have split (z) : ∑ i, f i z = ∑ i : Fin a, ∑ i' : Fin (a ^ j), f (finProdFinEquiv (i', i)) z :=
      (Equiv.sum_comp (finProdFinEquiv (m := a ^ j) (n := a)) (f · z)).symm.trans (Fintype.sum_prod_type_right _)
    simp only [split]
    refine (HasCircuit.sum fun i => ih _ fun i' => hf _).mono ?_ le_rfl
    have : 1 ≤ (a + 1) ^ j := Nat.one_le_pow _ _ a.succ_pos
    rw [pow_succ]
    nlinarith [Nat.zero_le (2 ^ a)]

/-- The factor `2 ^ D` in Theorem 7.1(i) is necessary, because of the constant 0. -/
theorem advantage_zero_GIP (m D : ℕ) : advantage 0 (GIP m (D + 1)) = (1 - 1 / 2 ^ D) ^ m / 2 := by
  have block : ((unif (Fin (D + 1) → ZMod 2)).ex fun x => bitSign (∏ j, x j)) = 1 - 1 / 2 ^ D := by
    have one : ∀ b : ZMod 2, b = 1 ↔ b ≠ 0 := by decide
    rw [Law.ex_bitSign,
      Law.pr_congr _ (F := (· = 1)) fun x => by simp only [funext_iff, Pi.one_apply, one, prod_ne_zero_iff]; simp, pr_unif_eq]
    simp [pow_succ]
  have nonneg : (0 : ℝ) ≤ 1 - 1 / 2 ^ D := sub_nonneg.2 ((div_le_one (by positivity)).2 (one_le_pow₀ one_le_two))
  have : ((unif (Fin m → Fin (D + 1) → ZMod 2)).ex fun z => ∏ i, bitSign (∏ j, z i j)) = (1 - 1 / 2 ^ D) ^ m :=
    (ex_unif_prod fun _ (x : Fin (D + 1) → ZMod 2) => bitSign (∏ j, x j)).trans (by simp [block])
  rw [advantage_eq, ← ex_unif_equiv (Equiv.curry _ _ _).symm, ← abs_of_nonneg (pow_nonneg nonneg m), ← this]
  simp [GIP, bitSign_sum]

/-! ## Objects that fail the definitions -/

/-- A function that the circuits may read is not hard, once `ν` exceeds 16. -/
theorem not_hard_of_mem {Ω : Type} [Finite Ω] [Nonempty Ω] {A : Set (Ω → ZMod 2)} {f : Ω → ZMod 2} {ν : ℝ} (hf : f ∈ A)
    (hν : 16 < ν) : ¬Hard A f ν := fun hard =>
  hν.not_ge (by simpa using hard.le_of_hasCircuit (h := 0) le_rfl (.input hf))

/-- Inner product is not an integer polynomial of degree below `m` in parities. -/
theorem le_of_isPolynomialIn_IP {m w : ℕ} (hP : IsPolynomialIn (parities _) (fun z => (IP m z).val) w) : m ≤ w := by
  refine (granular_sign_IP_iff m w).1 ((IsPolynomialIn.granular (.sub (.const 1) (.const_mul 2 hP))).congr fun z => ?_)
  rw [bitSign_eq_one_sub]
  push_cast
  rfl

/-- The barrier of Section 5 needs quadratic polynomials: with parities in their place it fails from `m = 2` on. -/
theorem two_mul_sign_IP_notMem {m : ℕ} (hm : 2 ≤ m) :
    (fun z => 2 * bitSign (IP m z)) ∉ AddSubgroup.closure ((fun a z => bitSign (a z)) '' splitPolynomials m 1 1) := fun mem => by
  have granular : Granular 0 fun z => 2 * bitSign (IP m z) := by
    refine AddSubgroup.closure_induction (p := fun F _ => Granular 0 F) ?_ ((Granular.const 0).congr (by simp))
      (fun _ _ _ _ hF hG => hF.add hG) (fun _ _ hF => ((Granular.const (w := 0) (-1)).mul hF).congr (by simp)) mem
    rintro _ ⟨_, ⟨p, hp, q, hq, rfl⟩, rfl⟩
    exact granular_sign_parity (HasDegreeLEIn.add (rename_mem_parities hp _) (rename_mem_parities hq _))
  exact absurd ((granular_sign_IP_iff m 1).1 granular.half) (by omega)

/-- An output that equals `f` tells its two values apart perfectly, and a constant output does not at all. -/
theorem distinguishing_extremes {Ω : Type} [Finite Ω] [Nonempty Ω] {f : Ω → ZMod 2} {z₁ z₀ : Ω} (one : f z₁ = 1) (zero : f z₀ = 0) :
    distinguishingAdvantage f f = 1 ∧ statDist (lawGiven f f 1) (lawGiven f f 0) = 1 ∧
      distinguishingAdvantage 1 f = 0 ∧ statDist (lawGiven (fun _ => ()) f 1) (lawGiven (fun _ => ()) f 0) = 0 := by
  have pos {z b} (hz : f z = b) : 0 < (unif Ω).pr (f · = b) := pr_unif_pos ⟨z, hz⟩
  have perfect : distinguishingAdvantage f f = 1 := by
    have never : ((unif Ω).pr fun z => f z = 0 ∧ f z = 1) = 0 :=
      (Law.pr_congr _ fun z => iff_false_intro fun ⟨a, b⟩ => zero_ne_one (a.symm.trans b)).trans (Law.pr_false _)
    rw [distinguishingAdvantage, Law.pr_cond_self (pos one), Law.pr_cond (pos zero), never]
    simp
  refine ⟨perfect, le_antisymm (close_one _ _).statDist_le
    (perfect.ge.trans (close_statDist (lawGiven f f 1) (lawGiven f f 0) (· = 1))), by simp [distinguishingAdvantage], ?_⟩
  rw [statDist_eq_half_sum]
  simp [lawGiven, Law.mass]

/-! ## Layers of parity gates -/

/-- Each gate reads the one before it in its first argument, and fresh inputs in the others. -/
def chain {n : ℕ} (gate : Fin (n + 1) → Gate) : Circuit (ℕ × ℕ) Unit where
  size := n + 1
  gate := gate
  arg j a := if a.val = 0 ∧ j.val ≠ 0 then .gate ⟨j - 1, by omega⟩ else .input (j, a)
  out _ := .gate (.last n)
  acyclic j a i read := by
    split_ifs at read with first
    cases read
    exact Fin.mk_lt_mk.2 (by omega)

/-- A parity gate may lie between two other gates. -/
theorem oneParityLayer_example : OneParityLayer (chain ![.and 2, .mod 2 2, .or 2]) := by
  intro i j path
  have lt : i < j := Relation.transGen_minimal (r' := (· < ·)) (fun _ _ ⟨a, read⟩ => Circuit.acyclic _ _ a _ read) i j path
  obtain rfl | rfl := (by decide : ∀ i j : Fin 3, i < j → i = 0 ∨ j = 2) i j lt
  exacts [.inl (andOr_of_and_or ⟨2, .inl rfl⟩), .inr (andOr_of_and_or ⟨2, .inr rfl⟩)]

/-- An AND of two parity gates. -/
def twoParities : Circuit (Fin 4) Unit where
  size := 3
  gate := ![.mod 2 2, .mod 2 2, .and 2]
  arg j a := if j.val = 2 then .gate ⟨a.val % 2, by omega⟩ else .input ⟨(2 * j.val + a.val) % 4, by omega⟩
  out _ := .gate 2
  acyclic j a i read := by
    split_ifs at read with last
    cases read
    exact Fin.lt_def.2 (by simp only [last]; omega)

/-- Parity gates may lie side by side. -/
theorem oneParityLayer_twoParities : OneParityLayer twoParities := by
  intro i j path
  have last : j.val = 2 := by
    obtain ⟨_, read⟩ | ⟨_, _, read⟩ := path <;> exact by_contra fun ne => by simp [twoParities, ne] at read
  obtain rfl : j = (2 : Fin 3) := Fin.ext last
  exact .inr (andOr_of_and_or ⟨2, .inl rfl⟩)

/-- Two parity gates may not lie on one path, even with another gate between them. -/
theorem not_oneParityLayer_example : ¬OneParityLayer (chain ![.mod 2 2, .and 2, .mod 2 2]) := fun one => by
  have xor : ¬GateSet.andOr (.mod 2 2) := fun h => absurd (GateSet.andOr_iff.1 h) (by decide)
  exact (one (0 : Fin 3) (2 : Fin 3) (.tail (b := (1 : Fin 3)) (.single ⟨(0 : Fin 2), rfl⟩) ⟨(0 : Fin 2), rfl⟩)).elim xor xor

end AC0OfParities
