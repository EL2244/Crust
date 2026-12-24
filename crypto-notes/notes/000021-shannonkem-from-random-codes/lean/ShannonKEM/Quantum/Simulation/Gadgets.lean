import ShannonKEM.Quantum.Simulation.Actions
/-!
# Gadgets

A gadget reads some qubits, writes a function of them on new qubits, and changes the sign of the
state. This file has the basic gadgets and the ways to put gadgets together. Since a qubit takes part
in only one gate of a layer, gadgets that run at the same time must read different qubits.
-/
noncomputable section
namespace ShannonKEM.KEM.Simulation
open Classical Sum Function
variable {W W' ι ι' κ μ J : Type} {g g' d d' spare spare' : ℝ}

/-- With `g` gates in `d` layers, a circuit keeps its input `x`, writes `f x` on some of its
ancillas, and multiplies the state by `(-1)^(φ x)`. It may exchange 2^14 names for each gate, and
`spare` of these exchanges are left over. -/
def Gadget (g d : ℝ) (f : RandomFunction → Bits W → Bits ι → Bits κ)
    (φ : RandomFunction → Bits W → Bits ι → Bit) (spare : ℝ := 0) : Prop :=
  ∃ (A : Type) (_ : Fintype A) (a : Action W (ι ⊕ A)) (out : κ ↪ A),
    a.Costs g d (2 ^ 14 * g - spare) ∧ ∀ R c x,
    (∀ i, a.act R c (x ⧺ 0) (inl i) = x i) ∧
    (∀ k, a.act R c (x ⧺ 0) (inr (out k)) = f R c x k) ∧ a.phase R c (x ⧺ 0) = φ R c x

/-- A gadget that only computes. -/
abbrev Writes (g d : ℝ) (f : RandomFunction → Bits W → Bits ι → Bits κ) : Prop :=
  Gadget g d f fun _ _ _ => 0

/-- A gadget that only changes the sign. -/
abbrev Signs (g d : ℝ) (φ : RandomFunction → Bits W → Bits ι → Bit) : Prop :=
  Gadget g d (fun _ _ _ (_ : Empty) => 0) φ

namespace Gadget
variable {f f' : RandomFunction → Bits W → Bits ι → Bits κ}
  {φ φ' : RandomFunction → Bits W → Bits ι → Bit}

/-- Keep some of the outputs, and round the costs up. -/
theorem keep {h : RandomFunction → Bits W → Bits ι → Bits μ} (hf : Gadget g d f φ) (e : μ → κ)
    (injective : Injective e) (gates : g ≤ g') (depth : d ≤ d')
    (outputs : ∀ R c x k, f R c x (e k) = h R c x k) (phase : ∀ R c x, φ R c x = φ' R c x) :
    Gadget g' d' h φ' := by
  obtain ⟨A, _, a, out, costs, spec⟩ := hf
  exact ⟨A, ‹_›, a, Embedding.trans ⟨e, injective⟩ out, costs.mono gates depth (by linarith),
    fun R c x =>
    ⟨(spec R c x).1, fun k => ((spec R c x).2.1 (e k)).trans (outputs ..),
      (spec R c x).2.2.trans (phase ..)⟩⟩

theorem congr (hf : Gadget g d f φ) (gates : g ≤ g') (depth : d ≤ d')
    (outputs : ∀ R c x k, f R c x k = f' R c x k) (phase : ∀ R c x, φ R c x = φ' R c x) :
    Gadget g' d' f' φ' := hf.keep id injective_id gates depth outputs phase

theorem signs (hf : Gadget g d f φ) (gates : g ≤ g') (depth : d ≤ d')
    (phase : ∀ R c x, φ R c x = φ' R c x) : Signs g' d' φ' :=
  hf.keep Empty.elim (fun k => k.elim) gates depth (fun _ _ _ k => k.elim) phase

/-- One gadget after another, which may read its outputs. -/
theorem andThen {h : RandomFunction → Bits W → Bits (ι ⊕ κ) → Bits μ}
    {χ : RandomFunction → Bits W → Bits (ι ⊕ κ) → Bit} (first : Gadget g d f φ)
    (second : Gadget g' d' h χ) :
    Gadget (g + g') (d + d') (fun R c x => f R c x ⧺ h R c (x ⧺ f R c x))
      fun R c x => φ R c x + χ R c (x ⧺ f R c x) := by
  obtain ⟨A, _, a, out, costs, spec⟩ := first
  obtain ⟨B, _, b, out', costs', spec'⟩ := second
  let e : ι ⊕ A ↪ ι ⊕ A ⊕ B := (Embedding.refl ι).sumMap Embedding.inl
  let e' : (ι ⊕ κ) ⊕ B ↪ ι ⊕ A ⊕ B :=
    ⟨(inl ⧺ fun k => inr (inl (out k))) ⧺ fun k => inr (inr k), by
      rintro ((p | p) | p) ((q | q) | q) <;> simp⟩
  obtain ⟨a', ha, placed⟩ := costs.place e
  obtain ⟨b', hb, placed'⟩ := costs'.place e'
  refine ⟨A ⊕ B, inferInstance, a'.andThen b', out.sumMap out',
    (ha.andThen hb).mono le_rfl le_rfl (by linarith), fun R c x => ?_⟩
  obtain ⟨inside, outside, phase⟩ := placed R c (x ⧺ 0)
  have start : (x ⧺ 0 : Bits (ι ⊕ A ⊕ B)) ∘ e = x ⧺ 0 := by funext p; cases p <;> rfl
  rw [start] at inside phase
  have middle : a'.act R c (x ⧺ 0) ∘ e' = (x ⧺ f R c x) ⧺ 0 := by
    funext p
    rcases p with (i | k) | k
    · exact (inside (inl i)).trans ((spec R c x).1 i)
    · exact (inside (inr (out k))).trans ((spec R c x).2.1 k)
    · exact outside (inr (inr k)) (by rintro (q | q) h <;> cases h)
  obtain ⟨inside', -, phase'⟩ := placed' R c (a'.act R c (x ⧺ 0))
  rw [middle] at inside' phase'
  obtain ⟨kept, written, sign⟩ := spec' R c (x ⧺ f R c x)
  refine ⟨fun i => (inside' (inl (inl i))).trans (kept _), ?_,
    congrArg₂ (· + ·) (phase.trans (spec R c x).2.2) (phase'.trans sign)⟩
  rintro (k | k)
  · exact (inside' (inl (inr k))).trans (kept _)
  · exact (inside' (inr (out' k))).trans (written k)

/-- Copies of a gadget at the same time, each with its own qubits and wires. -/
theorem parallel [Fintype J] (h : Gadget g d f φ) (E : J → ι → ι')
    (distinct : Injective fun p : J × ι => E p.1 p.2) (w : J → W → W') :
    Gadget (Fintype.card J * g) d
      (fun R c x (p : J × κ) => f R (fun v => c (w p.1 v)) (fun i => x (E p.1 i)) p.2)
      fun R c x => ∑ j, φ R (fun v => c (w j v)) fun i => x (E j i) := by
  obtain ⟨A, _, a, out, costs, spec⟩ := h
  let E' : J × (ι ⊕ A) ↪ ι' ⊕ J × A :=
    ⟨fun p => p.2.map (E p.1) (Prod.mk p.1), by
      rintro ⟨j, p | p⟩ ⟨j', q | q⟩ h
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (@distinct (j, p) (j', q) (inl.inj h))
        rfl
      · cases h
      · cases h
      · cases h; rfl⟩
  refine ⟨J × A, inferInstance, a.spread E' w, (Embedding.refl J).prodMap out,
    (costs.spread E' w).mono le_rfl le_rfl (by linarith), fun R c x => ?_⟩
  have start (j : J) : (fun q => (x ⧺ 0 : Bits (ι' ⊕ J × A)) (E' (j, q))) =
      (fun i => x (E j i)) ⧺ 0 := by funext p; cases p <;> rfl
  have inside (j : J) (q) := a.spread_inside E' w R c (x ⧺ 0) j q
  simp only [start] at inside
  refine ⟨fun i => ?_, fun p => (inside p.1 (inr (out p.2))).trans ((spec ..).2.1 _),
    Finset.sum_congr rfl fun j _ => by rw [start]; exact (spec ..).2.2⟩
  by_cases used : ∃ p, E' p = inl i
  · obtain ⟨⟨j, p | p⟩, hp⟩ := used
    · obtain rfl : E j p = i := inl.inj hp
      exact (inside j (inl p)).trans ((spec ..).1 p)
    · cases hp
  · exact a.spread_outside E' w R c _ used

/-- A gadget on some of the qubits and wires. -/
theorem within (h : Gadget g d f φ) (e : ι → ι') (distinct : Injective e) (w : W → W') :
    Gadget g d (fun R c x => f R (fun v => c (w v)) fun i => x (e i))
      fun R c x => φ R (fun v => c (w v)) fun i => x (e i) :=
  (h.parallel (fun _ : Unit => e) (fun _ _ h => Prod.ext rfl (distinct h)) fun _ => w).keep
    (Prod.mk ()) (fun _ _ h => congrArg Prod.snd h) (by simp) le_rfl (fun _ _ _ _ => rfl)
    fun _ _ _ => by rw [Fintype.sum_unique]

/-- If a wire holds 1, rename the inputs `s` before the gadget and restore their names after it. -/
theorem renamed (s : Finset ι) (h : Gadget g d f φ spare') (enough : spare + s.card * 4 ≤ spare') (w : W)
    (π : ι → ι) (undo : ∀ i, π (π i) = i) (fixed : ∀ i ∉ s, π i = i) :
    Gadget g d (fun R c x => f R c (if c w = 1 then x ∘ π else x))
      (fun R c x => φ R c (if c w = 1 then x ∘ π else x)) spare := by
  obtain ⟨A, _, a, out, costs, spec⟩ := h
  have names := Action.costs_rename w (s.map (Embedding.inl : ι ↪ ι ⊕ A))
    (π := Sum.map π id) ((LeftInverse.injective undo).sumMap injective_id)
    (by rintro (i | i) h; exacts [congrArg inl (fixed i (by simpa using h)), rfl])
  rw [Finset.card_map] at names
  refine ⟨A, ‹_›, _, out, ((names.andThen costs).andThen names).mono (by linarith)
    (by linarith) (by linarith), fun R c x => ?_⟩
  by_cases lit : c w = 1
  · have start : (x ⧺ 0 : Bits (ι ⊕ A)) ∘ Sum.map π id = x ∘ π ⧺ 0 := by
      funext p; cases p <;> rfl
    simp only [Action.andThen, Action.rename, ite_eq_left lit, start, zero_add, add_zero]
    exact ⟨fun i => ((spec ..).1 (π i)).trans (congrArg x (undo i)), (spec ..).2⟩
  · simp only [Action.andThen, Action.rename, ite_eq_right lit, zero_add, add_zero]
    exact spec R c x

/-! ## Basic gadgets -/

theorem zeros [Fintype κ] : Writes 0 0 fun _ (_ : Bits W) (_ : Bits ι) (_ : κ) => 0 :=
  ⟨κ, ‹_›, .skip, Embedding.refl κ, .nil le_rfl le_rfl (by simp), fun _ _ _ =>
    ⟨fun _ => rfl, fun _ => rfl, rfl⟩⟩

/-- Any function of two of the qubits, possibly under the control of a wire. -/
theorem controlled [Fintype J] (small : Fintype.card J ≤ 2) (e : J ↪ ι) (control : Option W)
    (op : Bits J → Bit) : Gadget 2 2
      (fun _ (c : Bits W) (x : Bits ι) (_ : Unit) =>
        if ∀ w ∈ control, c w = 1 then op fun j => x (e j) else 0) (fun _ _ _ => 0) (2 ^ 14) := by
  obtain ⟨a, costs, placed⟩ := (Action.IsBasic.gate (Q := J ⊕ Unit)
    (by rw [Fintype.card_sum, Fintype.card_unit]; omega) control
    (fun z => z ∘ inl ⧺ fun u => z (inr u) + op (z ∘ inl)) fun z => funext fun
      | inl _ => rfl
      | inr u => (by decide : ∀ a b : Bit, a + b + b = a) (z (inr u)) (op (z ∘ inl))).costs.place
    (e.sumMap (Embedding.refl Unit))
  refine ⟨Unit, inferInstance, a, Embedding.refl _, costs.mono le_rfl le_rfl (by norm_num), fun R c x => ?_⟩
  obtain ⟨inside, outside, phase⟩ := placed R c (x ⧺ 0)
  refine ⟨fun i => ?_, fun u => (inside (inr u)).trans ?_, phase⟩
  · by_cases used : ∃ j, e j = i
    · obtain ⟨j, rfl⟩ := used
      exact (inside (inl j)).trans (by dsimp only; split_ifs <;> rfl)
    · exact outside (inl i) fun | inl j, h => used ⟨j, inl.inj h⟩ | inr _, h => inr_ne_inl h
  · dsimp only
    split_ifs
    exacts [zero_add (op fun j => x (e j)), rfl]

/-- A sign that depends on three of the qubits. -/
theorem signOf [Fintype J] (small : Fintype.card J ≤ 3) (e : J ↪ ι) (φ : Bits J → Bit) :
    Gadget 1 1 (fun _ _ _ (_ : Empty) => 0) (fun _ (_ : Bits W) (x : Bits ι) => φ fun j => x (e j))
      (2 ^ 14) := by
  obtain ⟨a, costs, placed⟩ := (Action.IsBasic.sign (W := W) small φ).costs.place
    (e.trans (Embedding.inl : ι ↪ ι ⊕ Empty))
  refine ⟨Empty, inferInstance, a, Embedding.refl _, costs.mono le_rfl le_rfl (by norm_num), fun R c x => ?_⟩
  obtain ⟨inside, outside, phase⟩ := placed R c (x ⧺ 0)
  refine ⟨fun i => ?_, fun k => k.elim, phase⟩
  by_cases used : ∃ j, e j = i
  · obtain ⟨j, rfl⟩ := used
    exact inside j
  · exact outside (inl i) fun j h => used ⟨j, inl.inj h⟩

theorem waste (h : Gadget g d f φ spare') (less : spare ≤ spare') : Gadget g d f φ spare := by
  obtain ⟨A, _, a, out, costs, spec⟩ := h
  exact ⟨A, ‹_›, a, out, costs.mono le_rfl le_rfl (by linarith), spec⟩

theorem gate [Fintype ι] (small : Fintype.card ι ≤ 2) (op : Bits ι → Bit) :
    Writes 2 2 fun _ (_ : Bits W) x (_ : Unit) => op x :=
  ((controlled small (Embedding.refl ι) none op).waste (by norm_num)).congr le_rfl le_rfl
    (fun _ _ _ _ => ite_eq_left (by simp)) fun _ _ _ => rfl

theorem sign [Fintype ι] (small : Fintype.card ι ≤ 3) (φ : Bits ι → Bit) :
    Signs 1 1 fun _ (_ : Bits W) x => φ x := (signOf small (Embedding.refl ι) φ).waste (by norm_num)

/-- A query to the random function. -/
theorem query : Writes 301124 388 fun R (_ : Bits W) x => R x :=
  ⟨Fin 1088, inferInstance, _, Embedding.refl _, 
    Action.IsBasic.query.costs.mono le_rfl le_rfl (by norm_num), fun _ _ _ =>
    ⟨fun _ => add_zero _, fun _ => zero_add _, rfl⟩⟩

/-- A query whose answer goes only into the sign need not be undone. -/
theorem phaseQuery : Signs 152738 196
    fun R (_ : Bits W) (x : Bits (Fin 1600 ⊕ Fin 1088)) => ∑ o, x (inr o) * R (x ∘ inl) o := by
  obtain ⟨a, costs, placed⟩ := (Action.IsBasic.phaseQuery (W := W)).costs.place
    (Embedding.inl : Fin 1600 ⊕ Fin 1088 ↪ (Fin 1600 ⊕ Fin 1088) ⊕ Empty)
  refine ⟨Empty, inferInstance, a, Embedding.refl _, costs.mono le_rfl le_rfl (by norm_num), fun R c x => ?_⟩
  obtain ⟨kept, -, phase⟩ := placed R c (x ⧺ 0)
  rw [show (x ⧺ 0 : Bits (_ ⊕ Empty)) ∘ Embedding.inl = x from rfl] at phase
  dsimp only at phase ⊢
  exact ⟨kept, fun k => k.elim, phase⟩

end Gadget
end ShannonKEM.KEM.Simulation
