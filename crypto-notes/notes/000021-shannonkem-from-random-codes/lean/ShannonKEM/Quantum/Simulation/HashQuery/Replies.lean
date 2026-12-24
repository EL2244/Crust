import ShannonKEM.Quantum.Simulation.HashQuery.Circuits
/-!
# Answers that go into the sign

Between two layers of Hadamard gates, adding `F x` to the register `y` is the same as multiplying by the
sign `(-1)^⟨y, F x⟩`. In this form the terms of an answer need not be added up, and the last query to the
random function need not be undone.
-/
noncomputable section
namespace ShannonKEM.KEM.Simulation.HashQuery
open Classical Sum Function
variable {Ω ι ι' κ μ : Type} [Fintype κ]

/-- A gadget of `g` gates in `d` layers gives the sign `(-1)^⟨y, F x⟩`, and a classical circuit of cost `n`
computes `F x`. -/
structure Replies (R : Ω → RandomFunction) (K : Set (Item Ω)) (g d n : ℕ) (F : Ω → Bits ι → Bits κ) :
    Prop where
  gadget : ∃ φ, Signs (W := BitsIn K) g d φ ∧
    ∀ ω x y, φ (R ω) (fun w => w.1 ω) (x ⧺ y) = ∑ o, y o * F ω x o
  circuit : Evaluates R K n F

variable {R : Ω → RandomFunction} {K : Set (Item Ω)} {g g' d d' n n' : ℕ} {F F' : Ω → Bits ι → Bits κ}
  {G : Ω → Bits ι → Bits μ}

/-- Compute `G` first, and read its result beside the input. -/
theorem Makes.before {F : Ω → Bits (ι ⊕ μ) → Bits κ} (h : Makes R K n' d' G) (h' : Replies R K g d n F) :
    Replies R K (2 * n' + g) (d' + d) (n' + 32 * d' + n) fun ω x => F ω (x ⧺ G ω x) := by
  obtain ⟨⟨f, gadget, spec⟩, circuit⟩ := h
  obtain ⟨⟨φ, gadget', spec'⟩, circuit'⟩ := h'
  have second := Gadget.within gadget' (ι' := (ι ⊕ κ) ⊕ μ) (Sum.map inl id ⧺ fun o => inl (inr o))
    (by rintro ((_ | _) | _) ((_ | _) | _) <;> simp) id
  refine ⟨⟨_, ((Gadget.within gadget inl inl_injective id).andThen second).signs (by simp) (by simp)
    fun _ _ _ => zero_add _, fun ω x y => Eq.trans (congrArg _ (funext ?_)) (spec' ω _ y)⟩,
    fun _ sub _ hx => ((circuit'.more sub).apply (hx.append (circuit sub hx))).le (by omega)⟩
  rintro ((_ | k) | _)
  exacts [rfl, congrFun (spec ω x) k, rfl]

namespace Replies

theorem congr (h : Replies R K g d n F) (le : g ≤ g' ∧ d ≤ d' ∧ n ≤ n')
    (same : ∀ ω x k, F ω x k = F' ω x k) : Replies R K g' d' n' F' := by
  obtain ⟨⟨φ, gadget, spec⟩, circuit⟩ := h
  exact ⟨⟨φ, Gadget.mono gadget (Nat.cast_le.2 le.1) (Nat.cast_le.2 le.2.1),
    fun ω x y => by simp only [spec, same]⟩, circuit.congr le.2.2 same⟩

theorem add (h : Replies R K g d n F) (h' : Replies R K g' d' n' F') :
    Replies R K (g + g') (d + d') (n + n' + Fintype.card κ) fun ω x o => F ω x o + F' ω x o := by
  obtain ⟨⟨φ, gadget, spec⟩, circuit⟩ := h
  obtain ⟨⟨φ', gadget', spec'⟩, circuit'⟩ := h'
  exact ⟨⟨_, Gadget.mono (Gadget.add gadget gadget') (by simp) (by simp),
    fun ω x y => by simp only [spec, spec', mul_add, Finset.sum_add_distrib]⟩,
    fun _ sub _ hx => (circuit sub hx).add (circuit' sub hx)⟩

theorem append [Fintype μ] (h : Replies R K g d n F) (h' : Replies R K g' d' n' G) :
    Replies R K (g + g') (d + d') (n + n') fun ω x => F ω x ⧺ G ω x := by
  obtain ⟨⟨φ, gadget, spec⟩, circuit⟩ := h
  obtain ⟨⟨φ', gadget', spec'⟩, circuit'⟩ := h'
  refine ⟨⟨_, Gadget.mono (Gadget.add
    (Gadget.within gadget (Sum.map id inl) (injective_id.sumMap inl_injective) id)
    (Gadget.within gadget' (Sum.map id inr) (injective_id.sumMap inr_injective) id)) (by simp) (by simp),
    fun ω x y => ?_⟩, fun _ sub _ hx => (circuit sub hx).append (circuit' sub hx)⟩
  rw [Fintype.sum_sum_type]
  exact congrArg₂ (· + ·)
    (Eq.trans (congrArg _ (funext (by rintro (_ | _) <;> rfl))) (spec ω x fun o => y (inl o)))
    (Eq.trans (congrArg _ (funext (by rintro (_ | _) <;> rfl))) (spec' ω x fun o => y (inr o)))

/-- Two fields of the input, combined bit by bit, at the places `e` of the answer. -/
theorem zipFields [Fintype μ] (op : Bit → Bit → Bit) (a b : μ → ι) (fields : Injective (a ⧺ b))
    (e : μ → κ) (distinct : Injective e) : Replies R K (Fintype.card μ) 1 (Fintype.card μ + 2)
      fun _ (x : Bits ι) => extend e (fun k => op (x (a k)) (x (b k))) 0 := by
  have signs := Gadget.parallel (Gadget.sign (W := BitsIn K) (ι := (Unit ⊕ Unit) ⊕ Unit) (by simp)
    fun x => x (inr ()) * op (x (inl (inl ()))) (x (inl (inr ()))))
    (fun k : μ => Sum.map (Sum.map (fun _ => k) fun _ => k) fun _ => k)
    (by rintro ⟨_, (_ | _) | _⟩ ⟨_, (_ | _) | _⟩ <;> simp) fun _ => id
  refine ⟨⟨fun _ _ x => ∑ k, x (inr (e k)) * op (x (inl (a k))) (x (inl (b k))),
    (signs.within _ (fields.sumMap distinct) id).signs (by simp) (by simp) fun _ _ _ => rfl,
    fun _ x y => ?_⟩, fun _ _ _ hx => ?_⟩
  · rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map ⟨e, distinct⟩)) fun o _ other => by
      rw [extend_apply' _ _ _ (by simpa using other)]; exact mul_zero _, Finset.sum_map]
    exact Finset.sum_congr rfl fun k _ => congrArg (y (e k) * ·)
      (distinct.extend_apply (fun k => op (x (a k)) (x (b k))) 0 k).symm
  refine ((Known.zipWith op (hx.comp a) (hx.comp b)).append (.const (0 : Bits κ))).select (by omega)
    fun o => ?_
  by_cases used : ∃ k, e k = o
  · obtain ⟨k, rfl⟩ := used
    exact ⟨inl k, fun _ => by simp only [distinct.extend_apply, Sum.elim_inl]⟩
  · exact ⟨inr o, fun _ => by simp only [extend_apply' _ _ _ used, Sum.elim_inr]⟩

/-- The bits of a value of the random function that a mask picks out. -/
theorem maskedQuery {input : Ω → Bits ι → Bits (Fin 1600)} {mask : Ω → Bits ι → Bits (Fin 1088)}
    (h : Makes R K n d fun ω x => input ω x ⧺ mask ω x) :
    Replies R K (2 * n + 154914) (d + 198) (n + 32 * d + 152738)
      fun ω x o => mask ω x o * R ω (input ω x) o := by
  have masking := Gadget.within (Gadget.bitwise₂ (W := BitsIn K) (ι := Fin 1088) (· * ·))
    (ι' := (ι ⊕ Fin 1600 ⊕ Fin 1088) ⊕ Fin 1088) (inr ⧺ fun o => inl (inr (inr o)))
    (by rintro (_ | _) (_ | _) <;> simp) id
  have both := masking.andThen (Gadget.within Gadget.phaseQuery
    ((fun i => inl (inl (inr (inl i)))) ⧺ inr) (by rintro (_ | _) (_ | _) <;> simp) id)
  exact h.before (F := fun ω x o => x (inr (inr o)) * R ω (fun i => x (inr (inl i))) o)
    ⟨⟨_, both.signs (by norm_num) (by norm_num) fun _ _ _ => zero_add _,
      fun _ _ _ => Finset.sum_congr rfl fun _ _ => mul_assoc ..⟩,
    fun _ _ _ hx => (Known.zipWith (· * ·) (hx.comp fun o => inr (inr o))
      (hx.comp fun i => inr (inl i)).query).le (by count_positions)⟩

end Replies

/-- If the condition holds, the answer has the field `z` of the input at the places `e`. -/
theorem Decides.shows [Fintype μ] {p : Bits ι → Prop} {V : Bits ι → Bits κ} (h : Decides R K n d p)
    (z : μ → ι) (field : Injective z) (e : μ → κ) (distinct : Injective e)
    (short : Fintype.card μ ≤ 2048) (inside : ∀ x k, V x (e k) = x (z k))
    (outside : ∀ x o, (¬ ∃ k, e k = o) → V x o = 0) :
    Replies R K (2 * n + 3 * Fintype.card μ) (d + 25) (n + 32 * d + 2 * Fintype.card μ + 770)
      fun _ x o => truth (p x) * V x o := by
  refine ((h.copies μ short).before (.zipFields (· * ·) inr (fun k => inl (z k))
    (by rintro (_ | _) (_ | _) <;> simp [field.eq_iff]) e distinct)).congr (by omega) fun _ x o => ?_
  by_cases used : ∃ k, e k = o
  · obtain ⟨k, rfl⟩ := used
    rw [distinct.extend_apply, inside]
    rfl
  · rw [extend_apply' _ _ _ used, outside x o used, mul_zero]
    rfl

/-- Compute the whole answer first. -/
theorem Makes.replies (h : Makes R K n d F) :
    Replies R K (2 * n + Fintype.card κ + 4) (d + 1) (n + 32 * d + Fintype.card κ + 4) F :=
  ((h.pair (.zeros (κ := κ))).before (.zipFields (fun a _ => a) (fun k => inr (inl k))
    (fun k => inr (inr k)) (by rintro (_ | _) (_ | _) <;> simp) id injective_id)).congr (by omega)
    fun _ _ o => injective_id.extend_apply _ _ o

end ShannonKEM.KEM.Simulation.HashQuery
