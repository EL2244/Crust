import ShannonKEM.Quantum.Programs.Embedding
import ShannonKEM.Quantum.Watching.Probes
/-!
# A layer of queries with a probe for each flag

Each query of the layer gets `n` probes, which are named after one of its answer qubits.
-/
noncomputable section
namespace ShannonKEM.KEM.Watching
open Classical Sum Function Shared.Quantum
variable {W Q A In Out Out' : Type} {m n : ℕ}

/-- The old qubits, among the old ones and the probes. -/
abbrev oldQubit : Q ↪ Q ⊕ A := ⟨inl, fun _ _ => inl.inj⟩

/-- The state `ψ`, with all probes in the state |0⟩. -/
abbrev withProbes (ψ : Ket (Bits Q)) : Ket (Bits (Q ⊕ A)) := beside oldQubit (blank oldQubit) ψ

theorem attach_idle [Fintype A] (ψ : Ket (Bits Q)) :
    attach (A := A) ψ (fun _ _ => idle) = withProbes ψ := by
  funext w
  refine congrArg (ψ (w ∘ inl) * ·) ?_
  by_cases h : ∀ a, w (inr a) = 0
  · rw [blank, ite_eq_left (by rintro (q | a) hq; exacts [(hq q rfl).elim, h a])]
    simp [idle, h]
  · obtain ⟨a, ha⟩ := not_forall.1 h
    rw [blank, ite_eq_right fun h => ha (h (inr a) fun _ => inl_ne_inr)]
    exact Finset.prod_eq_zero (Finset.mem_univ a) (ite_eq_right ha)

variable (ρ : Reflection) (e : Out' ≃ Out ⊕ Fin n) (a₀ : Out) (registers : Fin m × (In ⊕ Out) ↪ Q)

/-- The probe for flag `j` of each query. -/
def probe (j : Fin n) : Fin m ↪ Q × Fin n :=
  ⟨fun i => (registers (i, inr a₀), j), fun _ _ h =>
    (Prod.mk.inj (registers.injective (Prod.mk.inj h).1)).1⟩

@[simp] theorem probe_inj {i i' : Fin m} {j j' : Fin n} :
    probe a₀ registers j i = probe a₀ registers j' i' ↔ i = i' ∧ j = j' := by
  show (registers (i, inr a₀), j) = (registers (i', inr a₀), j') ↔ _
  simp [registers.injective.eq_iff]

def probes (n : ℕ) : List (Q × Fin n) :=
  (Finset.univ : Finset (Fin m × Fin n)).toList.map fun p => probe a₀ registers p.2 p.1

theorem nodup_probes : (probes a₀ registers n).Nodup :=
  (Finset.nodup_toList _).map fun _ _ h => Prod.ext_iff.2 ((probe_inj a₀ registers).1 h)

@[simp] theorem length_probes : (probes a₀ registers n).length = m * n := by simp [probes]

/-- The registers of the queries, with the probes in the place of the flags. -/
def probedRegisters : Fin m × (In ⊕ Out') ↪ Q ⊕ Q × Fin n where
  toFun p := p.2.elim (fun a => inl (registers (p.1, inl a))) fun b =>
    (e b).elim (fun b => inl (registers (p.1, inr b))) fun j => inr (probe a₀ registers j p.1)
  inj' := by
    have split (b : Out') : (∃ c, b = e.symm (inl c)) ∨ ∃ j, b = e.symm (inr j) := by
      obtain ⟨c | j, rfl⟩ := e.symm.surjective b
      exacts [.inl ⟨c, rfl⟩, .inr ⟨j, rfl⟩]
    rintro ⟨i, a | b⟩ ⟨i', a' | b'⟩
    · simp [registers.injective.eq_iff]
    · obtain ⟨_, rfl⟩ | ⟨_, rfl⟩ := split b' <;> simp [registers.injective.eq_iff]
    · obtain ⟨_, rfl⟩ | ⟨_, rfl⟩ := split b <;> simp [registers.injective.eq_iff]
    · obtain ⟨_, rfl⟩ | ⟨_, rfl⟩ := split b <;> obtain ⟨_, rfl⟩ | ⟨_, rfl⟩ := split b' <;>
        simp [registers.injective.eq_iff]

variable (H : Bits In → Bits Out) (F : Fin n → Bits In → Prop)

/-- The probes whose flags are 1 on the basis state `y`. -/
def raised (y : Bits Q) (a : Q × Fin n) : Prop :=
  ∃ i j, probe a₀ registers j i = a ∧ F j (queryInput registers y i)

@[simp] theorem raised_probe (y : Bits Q) (i : Fin m) (j : Fin n) :
    raised a₀ registers F y (probe a₀ registers j i) ↔ F j (queryInput registers y i) :=
  ⟨fun ⟨_, _, h, f⟩ => by obtain ⟨rfl, rfl⟩ := (probe_inj a₀ registers).1 h; exact f,
    fun f => ⟨i, j, rfl, f⟩⟩

theorem answered_probedRegisters (w : Bits (Q ⊕ Q × Fin n)) :
    answered (fun x => (H x ⧺ fun j => if F j x then 1 else 0) ∘ e) (probedRegisters e a₀ registers) w =
      answered H registers (w ∘ inl) ⧺
        fun a => w (inr a) + if raised a₀ registers F (w ∘ inl) a then 1 else 0 := by
  let R := probedRegisters e a₀ registers
  have input (i a) : R (i, inl a) = inl (registers (i, inl a)) := rfl
  have answer (i b) : R (i, inr b) = (e b).elim (fun b => inl (registers (i, inr b)))
    fun j => inr (probe a₀ registers j i) := rfl
  have output (i b) : R (i, inr (e.symm (inl b))) = inl (registers (i, inr b)) := by
    rw [answer, e.apply_symm_apply]; rfl
  have flag (i j) : R (i, inr (e.symm (inr j))) = inr (probe a₀ registers j i) := by
    rw [answer, e.apply_symm_apply]; rfl
  have range (p) : (∃ r, R p = inl (registers r)) ∨ ∃ i j, R p = inr (probe a₀ registers j i) := by
    obtain ⟨i, a | b⟩ := p
    · exact .inl ⟨_, input i a⟩
    · obtain ⟨c | j, rfl⟩ := e.symm.surjective b
      exacts [.inl ⟨_, output i c⟩, .inr ⟨i, j, flag i j⟩]
  have read : queryInput R w = queryInput registers (w ∘ inl) := rfl
  change answered _ R w = _
  funext p
  rcases p with q | a <;> simp only [answered, Pi.add_apply, elim_inl, elim_inr, read] <;>
    refine congrArg (w _ + ·) ?_
  · by_cases h : ∃ r, registers r = q
    · obtain ⟨⟨i, a | b⟩, rfl⟩ := h
      · rw [← input, R.injective.extend_apply, registers.injective.extend_apply]; rfl
      · rw [← output, R.injective.extend_apply, registers.injective.extend_apply]; simp
    · rw [extend_outside (v := registers) _ _ (not_exists.1 h), extend_outside]
      · rfl
      · intro p; have := range p; grind
  · by_cases h : ∃ i j, probe a₀ registers j i = a
    · obtain ⟨i, j, rfl⟩ := h
      rw [← flag, R.injective.extend_apply]; simp
    · rw [ite_eq_right fun ⟨i, j, same, _⟩ => h ⟨i, j, same⟩, extend_outside]
      · rfl
      · intro p; have := range p; grind

/-- The reflection, on every probe of the layer. -/
def reflections (n : ℕ) : List (List W × Gate (Q ⊕ Q × Fin n)) :=
  (probes a₀ registers n).map fun a => ([], ρ.gate (inr a))

theorem reflections_disjoint : (reflections (W := W) ρ a₀ registers n).Pairwise
    fun g g' => ∀ a b, g.2.qubits a ≠ g'.2.qubits b :=
  List.pairwise_map.2 ((nodup_probes a₀ registers).imp fun h _ _ same => h (inr.inj same))

/-- Reflect, query, reflect: the queries are answered, and the probes of the raised flags fire. -/
theorem reflect_query_reflect [Fintype Q] [DecidableEq Q] (wires : Bits W) (ψ : Ket (Bits Q)) :
    applyGates wires (reflections ρ a₀ registers n)
      (applyQueries (fun x => (H x ⧺ fun j => if F j x then 1 else 0) ∘ e)
        (probedRegisters e a₀ registers)
        (applyGates wires (reflections ρ a₀ registers n) (withProbes ψ))) =
      probed ρ (applyQueries H registers ψ) (raised a₀ registers F) := by
  have query (φ : Q × Fin n → Bit → ℂ) :
      applyQueries (fun x => (H x ⧺ fun j => if F j x then 1 else 0) ∘ e)
        (probedRegisters e a₀ registers) (attach ψ fun _ => φ) =
      attach (applyQueries H registers ψ)
        fun y a b => φ a (b + if raised a₀ registers F y a then 1 else 0) := by
    funext w; rw [applyQueries_apply, answered_probedRegisters]; rfl
  rw [← attach_idle, reflections, applyGates_attach ρ wires (nodup_probes a₀ registers), query,
    applyGates_attach ρ wires (nodup_probes a₀ registers), probed]
  congr 1; funext y a
  by_cases used : a ∈ probes a₀ registers n
  · simp only [ite_eq_left used, ρ.act_flag_act]
    by_cases up : raised a₀ registers F y a <;> simp [up]
  · have : ¬ raised a₀ registers F y a := fun ⟨i, j, same, _⟩ =>
      used (List.mem_map.2 ⟨(i, j), by simp, same⟩)
    simp [used, this]

end ShannonKEM.KEM.Watching
