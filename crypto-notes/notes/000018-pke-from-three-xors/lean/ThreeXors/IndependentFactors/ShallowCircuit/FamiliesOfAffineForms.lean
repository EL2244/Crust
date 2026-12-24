import ThreeXors.IndependentFactors.ShallowCircuit.ProgramsCarryingTables

/-! # Writing a program by giving its values

A tool for the proof of Proposition 16.20. It is easier to say what values the wires of a program should have than to
list its coefficients. The space `formed` consists of the values of admissible forms whose coefficients are affine in a
public parameter. If each gate is a product of two members of such spaces and each output is a member, then there is a
program with these values, and it is affine in the parameter (`exists_coef`). -/

open scoped Classical

noncomputable section

set_option synthInstance.maxSize 1024

namespace Pke

/-- An affine function of a parameter and of hidden bits is an affine function of the parameter plus a fixed combination
of the bits. -/
theorem IsAffine.exists_add_sum {α V : Type} [Bits α] [Fintype V] {f : α × (V → F2) → F2} (h : IsAffine f) :
    ∃ (f₁ : α → F2) (a : V → F2), IsAffine f₁ ∧ ∀ y c, f (y, c) = f₁ y + ∑ v, a v * c v := by
  obtain ⟨f₁, f₂, h₁, h₂, e⟩ := h.exists_add
  obtain ⟨b, a, e₂⟩ := isAffine_iff.1 h₂
  let φ : V ≃ Idx (V → F2) := (Equiv.sigmaPUnit V).symm
  refine ⟨fun y => f₁ y + b, fun v => a (φ v), by fun_prop, fun y c => ?_⟩
  rw [e, e₂, add_assoc, ← φ.sum_comp]
  rfl

namespace Keys.Wiring

variable {X V Car α S : Type} {w : Wiring Car}

namespace Form

/-- The form that has only a constant term. -/
def const (a : Table X) : w.Form X V := fun u => u.elim a 0

open Classical in
/-- The form with coefficient `a` at the wire `u`. -/
noncomputable def term (u : w.Wire V) (a : Table X) : w.Form X V := Pi.single (some u) a

section Eval
variable [Fintype V] (val : w.Wire V → Table X)

@[simp] theorem eval_zero : eval 0 val = 0 := by simp [eval]

@[simp] theorem eval_add (f g : w.Form X V) : (f + g).eval val = f.eval val + g.eval val := by
  simp only [eval, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  abel

@[simp] theorem eval_const (a : Table X) : (const a).eval val = a := by simp [eval, const]

@[simp] theorem eval_term (u : w.Wire V) (a : Table X) : (term u a).eval val = a * val u := by
  classical
  simp [eval, term, Pi.single_apply]

end Eval

variable [Fintype X] {win : Car → Finset X} {i : Option Car} {r r' : ℕ∞} {f g : w.Form X V} {a : Table X}

theorem On.mono (h : f.On win i r) (hr : r ≤ r') : f.On win i r' :=
  ⟨h.mem, h.input, fun γ hγ => (h.gate γ hγ).imp_right (·.trans_le hr)⟩

/-- A constant form is admissible if its table is blind to the window. -/
theorem on_const (ha : a ∈ Bl (i.elim Finset.univ win)) : On win (const a : w.Form X V) i r :=
  ⟨fun u => by cases u; exacts [ha, Submodule.zero_mem _], fun _ h => absurd rfl h, fun _ h => absurd rfl h⟩

theorem On.add (hf : f.On win i r) (hg : g.On win i r) : (f + g).On win i r := by
  have split (u) (h : (f + g) u ≠ 0) : f u ≠ 0 ∨ g u ≠ 0 := by
    by_contra! both
    exact h (by rw [Pi.add_apply, both.1, both.2, add_zero])
  exact ⟨fun u => Submodule.add_mem _ (hf.mem u) (hg.mem u), fun p h => (split _ h).elim (hf.input p) (hg.input p),
    fun γ h => (split _ h).elim (hf.gate γ) (hg.gate γ)⟩

/-- A single term is admissible if its coefficient is blind to the window and its wire may be read. -/
theorem on_term {u : w.Wire V} (ha : a ∈ Bl (i.elim Finset.univ win)) (input : ∀ p, u = .inl p → i = none)
    (gate : ∀ γ, u = .inr γ → w.item γ = i ∧ (w.rank γ : ℕ∞) < r) : On win (term u a) i r := by
  classical
  have support (v) (h : term u a (some v) ≠ 0) : u = v := by
    by_contra ne
    exact h (Pi.single_eq_of_ne (by simpa using Ne.symm ne) _)
  refine ⟨fun v => ?_, fun p h => input p (support _ h), fun γ h => gate γ (support _ h)⟩
  rw [term, Pi.single_apply]
  split_ifs
  exacts [ha, Submodule.zero_mem _]

variable [Fintype V] [Bits α] {a : α → Table X}

theorem isAffine_const (h : IsAffine a) : IsAffine fun ρ => (const (a ρ) : w.Form X V) :=
  .pi fun u => .elim u h (.const _)

theorem isAffine_term (u : w.Wire V) (h : IsAffine a) : IsAffine fun ρ => term u (a ρ) :=
  .comp (.of_additive fun _ _ => by classical exact Pi.single_add _ _ _) h

end Form

variable [Fintype X] [Fintype V] [Bits α]

/-- The values of the forms that are admissible for the item `i` below the rank `r` and affine in a public parameter. A
value is a function of the situation `s`, which determines the parameter `π s` and the wires `val s`. The same form must
serve in all situations. -/
def formed (win : Car → Finset X) (π : S → α) (val : S → w.Wire V → Table X) (i : Option Car) (r : ℕ∞) :
    Submodule F2 (S → Table X) where
  carrier := {F | ∃ f : α → w.Form X V, IsAffine f ∧ (∀ a, (f a).On win i r) ∧ ∀ s, (f (π s)).eval (val s) = F s}
  add_mem' := fun ⟨f, hf, on, e⟩ ⟨g, hg, on', e'⟩ =>
    ⟨fun a => f a + g a, hf.add hg, fun a => (on a).add (on' a), fun s => by rw [Form.eval_add, e, e', Pi.add_apply]⟩
  zero_mem' := ⟨fun _ => .const 0, .const _, fun _ => Form.on_const (Submodule.zero_mem _), fun _ => Form.eval_const ..⟩
  smul_mem' b F h := by
    rcases F2.eq_zero_or_one b with rfl | rfl
    · exact ⟨fun _ => .const 0, .const _, fun _ => Form.on_const (Submodule.zero_mem _), fun _ => by simp⟩
    · rwa [one_smul]

variable {win : Car → Finset X} {π : S → α} {val : S → w.Wire V → Table X} {i : Option Car} {r r' : ℕ∞}
  {c : S → V → F2} {g : α → Table X}

/-- A larger rank allows more forms. -/
theorem formed_mono (hr : r ≤ r') : formed win π val i r ≤ formed win π val i r' :=
  fun _ ⟨f, hf, on, e⟩ => ⟨f, hf, fun a => (on a).mono hr, e⟩

/-- A known table that is blind to the window is the value of a form. -/
theorem const_mem_formed (hg : IsAffine g) (mem : ∀ a, g a ∈ Bl (i.elim Finset.univ win)) :
    (fun s => g (π s)) ∈ formed win π val i r :=
  ⟨fun a => .const (g a), Form.isAffine_const hg, fun a => Form.on_const (mem a), fun _ => Form.eval_const ..⟩

theorem one_mem_formed : 1 ∈ formed win π val i r := const_mem_formed (.const 1) fun _ => one_mem_Bl

/-- A known table times an earlier gate of the same item is the value of a form. -/
theorem mul_gate_mem_formed {γ : w.Gate} (hg : IsAffine g) (mem : ∀ a, g a ∈ Bl (i.elim Finset.univ win))
    (hi : w.item γ = i) (hr : (w.rank γ : ℕ∞) < r) : (fun s => g (π s) * val s (.inr γ)) ∈ formed win π val i r :=
  ⟨fun a => .term (.inr γ) (g a), Form.isAffine_term _ hg,
    fun a => Form.on_term (mem a) nofun fun _ h => Sum.inr.inj h ▸ ⟨hi, hr⟩,
    fun _ => Form.eval_term ..⟩

/-- An earlier gate of the same item is the value of a form. -/
theorem gate_mem_formed {γ : w.Gate} (hi : w.item γ = i) (hr : (w.rank γ : ℕ∞) < r) :
    (fun s => val s (.inr γ)) ∈ formed win π val i r := by
  simpa using mul_gate_mem_formed (π := π) (val := val) (.const 1) (fun _ => one_mem_Bl) hi hr

/-- A known bit times an input wire is the value of a form with constant coefficients. -/
theorem input_mem_formed (input : ∀ s p, val s (.inl p) = fun _ => c s p.1 * c s p.2) {b : α → F2} (hb : IsAffine b)
    (p : V × V) : (fun s _ => b (π s) * (c s p.1 * c s p.2)) ∈ formed win π val none r :=
  ⟨fun a => .term (.inl p) fun _ => b a, Form.isAffine_term _ (by fun_prop),
    fun _ => Form.on_term (const_mem_Bl _) (fun _ _ => rfl) nofun,
    fun s => (Form.eval_term ..).trans (congrArg _ (input s p))⟩

/-- An affine function of the parameter and the hidden bits is the value of a form with constant coefficients, since the
input wire (v, v) carries the hidden bit v. -/
theorem affine_mem_formed (input : ∀ s p, val s (.inl p) = fun _ => c s p.1 * c s p.2) {f : α × (V → F2) → F2}
    (hf : IsAffine f) : (fun s _ => f (π s, c s)) ∈ formed win π val none r := by
  obtain ⟨f₁, a, h₁, e⟩ := hf.exists_add_sum
  convert add_mem (const_mem_formed (g := fun y _ => f₁ y) (by fun_prop) fun _ => const_mem_Bl _)
    (sum_mem fun v (_ : v ∈ Finset.univ) => input_mem_formed input (.const (a v)) (v, v)) using 1
  funext s x
  simp [e, F2.mul_self]

/-- If the intended value of every gate is a product of the values of two admissible forms, and every intended output is
the value of one, then some program has these values and outputs. Its coefficients are affine in the parameter. -/
theorem exists_coef [Finite Car] {out : S → Car → Table X} (input : ∀ s p, val s (.inl p) = fun _ => c s p.1 * c s p.2)
    (gate : ∀ γ, ∃ L ∈ formed win π val (w.item γ) (w.rank γ), ∃ R ∈ formed win π val none (w.rank γ),
      ∀ s, val s (.inr γ) = L s * R s)
    (last : ∀ i, (fun s => out s i) ∈ formed win π val (some i) ⊤) :
    ∃ κ : α → w.Coef X V, IsAffine κ ∧ ∀ s, Runs win (κ (π s)) (c s) (val s) (out s) := by
  choose L hL R hR gate using gate
  choose l al ol el using hL
  choose r ar or er using hR
  choose o ao oo eo using last
  refine ⟨fun a => (fun γ => ![l γ a, r γ a], fun i => o i a),
    .prodMk (.pi fun γ => .pi (Fin.forall_fin_two.2 ⟨al γ, ar γ⟩)) (.pi ao), fun s =>
    ⟨fun γ => ol γ _, fun γ => or γ _, fun i => oo i _, input s, fun γ => ?_, fun i => (eo i s).symm⟩⟩
  rw [gate, ← el, ← er]
  rfl

end Keys.Wiring

end Pke
