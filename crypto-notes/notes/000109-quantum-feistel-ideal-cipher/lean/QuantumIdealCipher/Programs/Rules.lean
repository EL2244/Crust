import QuantumIdealCipher.Programs.Language

/-! # Rules for reasoning about programs and their costs

There is one rule for each instruction, for a single state (`Runs`) and for a set of states (`Takes`). Sets of states
are needed because the order of the cells in a table is left open. -/

noncomputable section
namespace QuantumIdealCipher.Program
variable {σ : Shape} {C W V E E' ι I J : Type}

section Costs
variable {M : Type} [AddCommMonoid M] (a b : M) (c : TestKind → ℕ → M)

theorem price_each (l : List ι) (body : ι → Program σ C W E) :
    (each l body).price a b c = (l.map fun i => (body i).price a b c).sum := by
  induction l with
  | nil => rfl
  | cons i l ih => rw [each, price, ih, List.map_cons, List.sum_cons]

/-- The price of a loop whose iterations all have the same price. -/
theorem price_each_eq {m : M} (l : List ι) {body : ι → Program σ C W E} (h : ∀ i, (body i).price a b c = m) :
    (each l body).price a b c = l.length • m := by
  simp [price_each, h]

end Costs

variable [Fintype W] [DecidableEq W] [AddCommGroup V] [Module F2 V] {O : Oracle σ V} {K : Submodule F2 V}
  {p q : Program σ C W E} {e : E} {s m t : C × (W → V)} {P Q R : C × (W → V) → Prop}

@[simp] theorem outcome_equality (x : W → V) (a : Form W) : outcome O K .equality x a = true ↔ combine x a = 0 := by
  simp [outcome]

@[simp] theorem outcome_uniformity (x : W → V) (u : Form W) : outcome O K .uniformity x u = true ↔ Uniform O K x u := by
  simp [outcome]

/-! ## Single states -/

namespace Runs

theorem seq (h : p.Runs O K e s m) (h' : q.Runs O K e m t) : (p ;; q).Runs O K e s t := ⟨m, h, h'⟩

theorem inv (h : p.Runs O K e s t) : p.inv.Runs O K e t s := h

theorem call {p : Program σ C W E'} {f : E → E'} (h : p.Runs O K (f e) s t) : (p.call f).Runs O K e s t := h

theorem when_true {cond : E → C → Bool} (hs : cond e s.1) (h : p.Runs O K e s t) (ht : cond e t.1) :
    (when cond p).Runs O K e s t := by
  rw [Runs, ite_eq_left hs]
  exact ⟨h, ht⟩

theorem when_false {cond : E → C → Bool} (hs : ¬ cond e s.1) : (when cond p).Runs O K e s s := by
  rw [Runs, ite_eq_right hs]

theorem control {f undo : E → C → C} (hf : f e s.1 = t.1) (hu : undo e t.1 = s.1) (hx : t.2 = s.2) :
    (Program.control f undo : Program σ C W E).Runs O K e s t := ⟨Prod.ext hf.symm hx, hu⟩

theorem assign {M undo : E → C → W → Form W} (hc : t.1 = s.1) (h : ∀ i, t.2 i = combine s.2 (M e s.1 i))
    (hu : ∀ i, s.2 i = combine t.2 (undo e s.1 i)) : (Program.assign M undo : Program σ C W E).Runs O K e s t :=
  ⟨hc, h, hu⟩

theorem observe [Fintype I] [Fintype J] {kind : TestKind} {test : E → C → I → Form W}
    {before after : E → C → (I → Bool) → J} {body : Program σ C W (E × J)} (j : J)
    (hs : before e s.1 (fun i => outcome O K kind s.2 (test e s.1 i)) = j) (h : body.Runs O K (e, j) s t)
    (ht : after e t.1 (fun i => outcome O K kind t.2 (test e t.1 i)) = j) :
    (Program.observe kind test before after body).Runs O K e s t := ⟨j, hs, h, ht⟩

/-- A loop, where `state done` is the state after the iterations in `done`. -/
theorem each {l : List ι} {body : ι → Program σ C W E} (state : List ι → C × (W → V))
    (h : ∀ done i rest, l = done ++ i :: rest → (body i).Runs O K e (state done) (state (done ++ [i]))) :
    (Program.each l body).Runs O K e (state []) (state l) := by
  induction l generalizing state with
  | nil => exact rfl
  | cons i l ih =>
    refine (h [] i l rfl).seq (ih (fun done => state (i :: done)) fun done j rest split => ?_)
    exact h (i :: done) j rest (congrArg _ split)

/-- A loop over `0, …, n - 1`, where `state j` is the state before iteration `j`. -/
theorem upTo {n : ℕ} {body : Fin n → Program σ C W E} (state : ℕ → C × (W → V))
    (h : ∀ j : Fin n, (body j).Runs O K e (state j) (state (j + 1))) :
    (Program.each (List.finRange n) body).Runs O K e (state 0) (state n) := by
  have step (done j rest) (split : List.finRange n = done ++ j :: rest) :
      (body j).Runs O K e (state done.length) (state (done ++ [j]).length) := by
    have position : (List.finRange n)[done.length]? = some j := by simp [split]
    obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.1 position
    simpa using h ⟨done.length, by simpa using lt⟩
  simpa using each (fun done => state done.length) step

theorem takes (h : p.Runs O K e s t) : p.Takes O K e (· = s) (· = t) :=
  ⟨fun _ hs => ⟨t, rfl, hs ▸ h⟩, fun _ ht => ⟨s, rfl, ht ▸ h⟩⟩

end Runs

/-! ## Sets of states -/

namespace Takes

theorem seq (h : p.Takes O K e P Q) (h' : q.Takes O K e Q R) : (p ;; q).Takes O K e P R := by
  refine ⟨fun s hs => ?_, fun t ht => ?_⟩
  · obtain ⟨m, hm, first⟩ := h.1 s hs
    obtain ⟨t, ht, second⟩ := h'.1 m hm
    exact ⟨t, ht, first.seq second⟩
  · obtain ⟨m, hm, second⟩ := h'.2 t ht
    obtain ⟨s, hs, first⟩ := h.2 m hm
    exact ⟨s, hs, first.seq second⟩

theorem inv (h : p.Takes O K e P Q) : p.inv.Takes O K e Q P := ⟨h.2, h.1⟩

theorem call {p : Program σ C W E'} {f : E → E'} (h : p.Takes O K (f e) P Q) : (p.call f).Takes O K e P Q := h

theorem congr {P' Q' : C × (W → V) → Prop} (h : p.Takes O K e P Q) (hP : ∀ s, P s ↔ P' s) (hQ : ∀ s, Q s ↔ Q' s) :
    p.Takes O K e P' Q' := by
  simpa only [Takes, hP, hQ] using h

/-- A part of the state that the program leaves alone may range over the values that satisfy `ok`. -/
theorem forAll {ι : Type} {ok : ι → Prop} {P Q : ι → C × (W → V) → Prop}
    (h : ∀ i, ok i → p.Takes O K e (P i) (Q i)) :
    p.Takes O K e (fun s => ∃ i, ok i ∧ P i s) fun t => ∃ i, ok i ∧ Q i t :=
  ⟨fun s ⟨i, hi, hs⟩ => ((h i hi).1 s hs).imp fun _ ht => ⟨⟨i, hi, ht.1⟩, ht.2⟩,
    fun t ⟨i, hi, ht⟩ => ((h i hi).2 t ht).imp fun _ hs => ⟨⟨i, hi, hs.1⟩, hs.2⟩⟩

theorem when_true {cond : E → C → Bool} (hP : ∀ s, P s → cond e s.1) (h : p.Takes O K e P Q)
    (hQ : ∀ t, Q t → cond e t.1) : (when cond p).Takes O K e P Q :=
  ⟨fun s hs => (h.1 s hs).imp fun t ht => ⟨ht.1, .when_true (hP s hs) ht.2 (hQ t ht.1)⟩,
    fun t ht => (h.2 t ht).imp fun s hs => ⟨hs.1, .when_true (hP s hs.1) hs.2 (hQ t ht)⟩⟩

theorem when_false {cond : E → C → Bool} (hP : ∀ s, P s → ¬ cond e s.1) : (when cond p).Takes O K e P P :=
  ⟨fun s hs => ⟨s, hs, .when_false (hP s hs)⟩, fun s hs => ⟨s, hs, .when_false (hP s hs)⟩⟩

theorem observe [Fintype I] [Fintype J] {kind : TestKind} {test : E → C → I → Form W}
    {before after : E → C → (I → Bool) → J} {body : Program σ C W (E × J)} (j : J)
    (hP : ∀ s, P s → before e s.1 (fun i => outcome O K kind s.2 (test e s.1 i)) = j) (h : body.Takes O K (e, j) P Q)
    (hQ : ∀ t, Q t → after e t.1 (fun i => outcome O K kind t.2 (test e t.1 i)) = j) :
    (Program.observe kind test before after body).Takes O K e P Q :=
  ⟨fun s hs => (h.1 s hs).imp fun t ht => ⟨ht.1, .observe j (hP s hs) ht.2 (hQ t ht.1)⟩,
    fun t ht => (h.2 t ht).imp fun s hs => ⟨hs.1, .observe j (hP s hs.1) hs.2 (hQ t ht)⟩⟩

/-- A loop, where `invariant done` holds after the iterations in `done`. -/
theorem each {l : List ι} {body : ι → Program σ C W E} (invariant : List ι → C × (W → V) → Prop)
    (h : ∀ done i rest, l = done ++ i :: rest → (body i).Takes O K e (invariant done) (invariant (done ++ [i]))) :
    (Program.each l body).Takes O K e (invariant []) (invariant l) := by
  induction l generalizing invariant with
  | nil => exact ⟨fun s hs => ⟨s, hs, rfl⟩, fun s hs => ⟨s, hs, rfl⟩⟩
  | cons i l ih =>
    refine (h [] i l rfl).seq (ih (fun done => invariant (i :: done)) fun done j rest split => ?_)
    exact h (i :: done) j rest (congrArg _ split)

end Takes
end QuantumIdealCipher.Program
