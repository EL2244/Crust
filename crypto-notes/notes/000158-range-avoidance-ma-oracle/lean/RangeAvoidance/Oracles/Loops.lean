import RangeAvoidance.Oracles.Questions

/-!
# Iteration, sums and decisions

Further rules for procedures whose result does not depend on the answers.
-/

noncomputable section

namespace RangeAvoidance

open Complexity

variable {α Ω : Type} {e : α → Tree} {K : Questions Ω} {β ι : α → Type} [∀ a, Coded (β a)] [∀ a, Coded (ι a)]

theorem Computes.congr {f g : ∀ a, Ω → β a} (h : Computes e K f) (eq : ∀ a ω, g a ω = f a ω) : Computes e K g :=
  h.mono fun a ω _ h => h.trans (eq a ω).symm

/-- Iterating a computed map, as long as the values stay in a set `P` of values with short codes. -/
theorem Finds.iterate {f : ∀ a, Ω → β a → β a} {n : α → ℕ} {x : ∀ a, β a} (P : ∀ a, β a → Prop)
    (hf : Finds (ext e β) K fun p ω y => P p.1 p.2 → y = f p.1 ω p.2) (hn : PTime e n) (hx : PTime e x)
    (hP : Bounded e fun a => {y // P a y}) (stays : ∀ a ω, ∀ i ≤ n a, P a ((f a ω)^[i] (x a))) :
    Computes e K fun a ω => (f a ω)^[n a] (x a) := by
  obtain ⟨b, hb, le⟩ := exists_bound (m := fun p : Σ a, {y // P a y} => codeLength p.2) (.codeLength .var) hP
  have bounded : Bounded e fun a => {y : β a // codeLength y ≤ b a + codeLength (x a)} :=
    ⟨_, (hb.addNat hx.codeLength).pbound, fun a y => (codeLength_eq y.1).ge.trans y.2⟩
  refine (Finds.loop (x := fun a => (⟨x a, Nat.le_add_left _ _⟩ : {y : β a // codeLength y ≤ b a + codeLength (x a)}))
    (fun a ω i y => y.1 = (f a ω)^[i] (x a)) bounded hn hx ?_).map (fun _ y => y.1) PTime.var.subtypeVal
    fun _ _ _ h => h rfl
  refine (hf.pull (fun p => ⟨p.1.1, p.2.1⟩) (by ptree)).map
    (fun p y => if h : codeLength y ≤ b p.1.1 + codeLength (x p.1.1) then ⟨y, h⟩ else p.2)
    (by ptime [PTime.codeLength]; exact PTree.congr (PTree.snd .self) fun _ => rfl)
    fun p ω y eq lt old => ?_
  have next : y = (f p.1.1 ω)^[p.1.2 + 1] (x p.1.1) := by
    rw [Function.iterate_succ_apply', ← old]
    exact eq (show P p.1.1 p.2.1 from old ▸ stays _ ω _ lt.le)
  exact (congrArg Subtype.val (dite_eq_left ((le p.1.1 ⟨y, next ▸ stays _ ω _ lt⟩).trans (Nat.le_add_right _ _)))).trans next

theorem Computes.iterate {f : ∀ a, Ω → β a → β a} {n : α → ℕ} {x : ∀ a, β a} (P : ∀ a, β a → Prop)
    (hf : Computes (ext e β) K fun p ω => f p.1 ω p.2) (hn : PTime e n) (hx : PTime e x)
    (hP : Bounded e fun a => {y // P a y}) (stays : ∀ a ω, ∀ i ≤ n a, P a ((f a ω)^[i] (x a))) :
    Computes e K fun a ω => (f a ω)^[n a] (x a) := Finds.iterate P (hf.mono fun _ _ _ eq _ => eq) hn hx hP stays

/-- A sum of computed numbers that are at most `M`. -/
theorem Computes.sum {s : ∀ a, Finset (ι a)} {f : ∀ a, Ω → ι a → ℕ} {M : α → ℕ} (hs : PTime e s)
    (hf : Computes (ext e ι) K fun p ω => f p.1 ω p.2) (hM : PTime e M) (le : ∀ a ω i, f a ω i ≤ M a) :
    Computes e K fun a ω => ∑ i ∈ s a, f a ω i := by
  have terms : Finds e K fun a ω (t : s a → Fin (M a + 1)) => ∀ i, (t i).val = f a ω i.1 :=
    .table (R := fun a ω (i : s a) (y : Fin (M a + 1)) => y.val = f a ω i.1) (x := fun a => Fin.last (M a))
      (by ptime) (by ptime) (by ptime) <| (hf.pull (e' := ext e fun a => s a) (fun p => ⟨p.1, p.2.1⟩) .self).map
        (fun p y => ⟨min y (M p.1), Nat.lt_succ_of_le (min_le_right _ _)⟩) (by ptime)
        fun _ _ _ eq => eq ▸ min_eq_left (le ..)
  exact terms.map (fun a t => ∑ i, (t i).val) (by ptime) fun a ω t eq =>
    (Finset.sum_congr rfl fun i _ => eq i).trans (Finset.sum_coe_sort _ _)

/-- An algorithm finds out whether `P` holds. -/
abbrev Decides (e : α → Tree) (K : Questions Ω) (P : α → Ω → Prop) : Prop := Finds e K fun a ω b => b = true ↔ P a ω

variable {P Q : α → Ω → Prop}

theorem Decides.congr (h : Decides e K P) (iff : ∀ a ω, Q a ω ↔ P a ω) : Decides e K Q :=
  h.mono fun a ω _ h => h.trans (iff a ω).symm

/-- Testing a computed value. -/
theorem Computes.test {f : ∀ a, Ω → β a} (hf : Computes e K f) (c : ∀ a, β a → Prop)
    (hc : PDec (ext e β) fun p => c p.1 p.2) : Decides e K fun a ω => c a (f a ω) := by
  classical
  exact hf.map (fun a y => decide (c a y)) (.decide hc) fun a ω y eq => by rw [eq, decide_eq_true_iff]

/-- No question is needed. -/
theorem Decides.of_pdec {c : α → Prop} (hc : PDec e c) : Decides e K fun a _ => c a :=
  (Computes.of_ptime (.const ())).test (fun a _ => c a) hc.weaken

theorem Decides.not (h : Decides e K P) : Decides e K fun a ω => ¬P a ω :=
  h.map (fun _ b => decide (b = false)) (by ptime) fun _ _ _ h => by simp [← h]

/-- Checking polynomially many cases. -/
theorem Decides.forall_lt {n : α → ℕ} (P : α → Ω → ℕ → Prop) (hn : PTime e n)
    (h : Decides (ext e fun _ => ℕ) K fun p ω => P p.1 ω p.2) : Decides e K fun a ω => ∀ i < n a, P a ω i := by
  have each : Finds e K fun a ω (t : Fin (n a) → Bool) => ∀ i, t i = true ↔ P a ω i.val :=
    .table (R := fun a ω (i : Fin (n a)) b => b = true ↔ P a ω i.val) (x := fun _ => true) (by ptime) (.const _) (.const _)
      (h.pull (fun p : Σ a, Fin (n a) => ⟨p.1, p.2.val⟩) .self)
  refine each.map (fun a t => decide (∀ i, t i = true)) (by ptime) fun a ω t iff => ?_
  simp only [decide_eq_true_iff, iff]
  exact ⟨fun h i lt => h ⟨i, lt⟩, fun h i => h i i.2⟩

end RangeAvoidance
