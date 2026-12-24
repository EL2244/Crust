import RamSpace.Background.Attribute
import RamSpace.Background.Numbering

/-!
# A calculus of space bounds

`Γ.Computes f` says that one program computes `f a` in every situation `a`, in space `O(Γ.space a)`. The program does not see
`a`. It has the read-only input `Γ.input a` and the values that the context `Γ` knows. Scratch space is reused, so constant
factors are all that is lost by composing computations, and a loop of any length costs only its state.

`Background.Compile` turns such a program into a Turing machine, and `Background.Universal` goes the other way.
-/

namespace RamSpace

/-- What a computation is given, in each situation `a : α`. -/
structure Context (α : Type) where
  input : α → List Bool
  space : α → ℕ
  known : List (α → ℕ) := []
  known_le : ∀ v ∈ known, ∀ a, Nat.size (v a) ≤ space a := by simp

namespace Context

variable {α α' : Type} {β γ : α → Type} [∀ a, Numbered (β a)] [∀ a, Numbered (γ a)]

/-- `s = O(Γ.space)`. -/
def Fits (Γ : Context α) (s : α → ℕ) : Prop := ∃ c, ∀ a, s a ≤ c * (Γ.space a + 1)

/-- `f` is computed in space `O(Γ.space)`. -/
def Computes (Γ : Context α) {β : α → Type} [∀ a, Numbered (β a)] (f : ∀ a, β a) : Prop :=
  ∃ t c, ∀ a, Eval (Γ.input a) (c * (Γ.space a + 1)) t (Γ.known.map (· a)) (num (f a))

open Classical in
/-- `p` is decided in space `O(Γ.space)`. -/
def Decides (Γ : Context α) (p : α → Prop) : Prop := Γ.Computes fun a => decide (p a)

/-- The same context, for situations that are described in more detail. -/
def comap (Γ : Context α) (φ : α' → α) : Context α' where
  input a := Γ.input (φ a)
  space a := Γ.space (φ a)
  known := Γ.known.map fun v a => v (φ a)
  known_le := List.forall_mem_map.2 fun v hv a => Γ.known_le v hv (φ a)

/-- The context also knows `v`, and has room for it. -/
def know (Γ : Context α) (v : ∀ a, β a) : Context α where
  input := Γ.input
  space a := Γ.space a + size (v a)
  known := (fun a => num (v a)) :: Γ.known
  known_le := List.forall_mem_cons.2
    ⟨fun _ => Nat.le_add_left .., fun v hv a => (Γ.known_le v hv a).trans (Nat.le_add_right ..)⟩

/-- The context with a new variable of the type `β`. -/
def ext (Γ : Context α) (β : α → Type) [∀ a, Numbered (β a)] : Context (Σ a, β a) :=
  (Γ.comap Sigma.fst).know fun p => p.2

variable {Γ : Context α} {Δ : Context α'} {φ : α' → α} {s s' m n : α → ℕ} {f g : ∀ a, β a} {p q : α → Prop}

/-! ## Bounds -/

theorem Fits.of_le (h : Γ.Fits s) (le : ∀ a, s' a ≤ s a) : Γ.Fits s' := h.imp fun _ hc a => (le a).trans (hc a)

theorem Fits.space : Γ.Fits Γ.space := ⟨1, fun a => by omega⟩

theorem Fits.const (c : ℕ) : Γ.Fits fun _ => c := ⟨c, fun _ => Nat.le_mul_of_pos_right c (Nat.succ_pos _)⟩

@[space_rule] theorem Fits.add (h : Γ.Fits s) (h' : Γ.Fits s') : Γ.Fits fun a => s a + s' a :=
  let ⟨c, h⟩ := h
  let ⟨c', h'⟩ := h'
  ⟨c + c', fun a => Nat.add_mul .. ▸ Nat.add_le_add (h a) (h' a)⟩

@[space_rule] theorem Fits.const_mul (h : Γ.Fits s) (k : ℕ) : Γ.Fits fun a => k * s a :=
  let ⟨c, h⟩ := h
  ⟨k * c, fun a => Nat.mul_assoc .. ▸ Nat.mul_le_mul_left k (h a)⟩

theorem Fits.room (h : Γ.Fits s) (c : ℕ) : Γ.Fits fun a => c * (s a + 1) := (h.add (.const 1)).const_mul c

theorem Computes.intro (t : Term) (hs : Γ.Fits s) (ev : ∀ a, Eval (Γ.input a) (s a) t (Γ.known.map (· a)) (num (f a))) :
    Γ.Computes f :=
  let ⟨c, hc⟩ := hs
  ⟨t, c, fun a => (ev a).mono (hc a)⟩

/-- What is computed fits. -/
@[space_rule] theorem Computes.fits (h : Γ.Computes f) : Γ.Fits fun a => size (f a) :=
  let ⟨_, c, ev⟩ := h
  ⟨c, fun a => Nat.size_le.2 (ev a).lt⟩

theorem Computes.of_num {g : ∀ a, γ a} (h : Γ.Computes f) (eq : ∀ a, num (g a) = num (f a)) : Γ.Computes g := by
  simpa only [Computes, eq] using h

theorem Computes.congr (h : Γ.Computes f) (eq : ∀ a, g a = f a) : Γ.Computes g := h.of_num fun a => by rw [eq]

@[space_rule] protected theorem Computes.num (h : Γ.Computes f) : Γ.Computes fun a => num (f a) := h

theorem Decides.congr (h : Γ.Decides p) (iff : ∀ a, q a ↔ p a) : Γ.Decides q :=
  Computes.congr h fun a => decide_eq_decide.2 (iff a)

@[space_rule] protected theorem Decides.decide [∀ a, Decidable (p a)] (h : Γ.Decides p) : Γ.Computes fun a => decide (p a) :=
  Computes.congr h fun _ => decide_eq_decide.2 .rfl

/-! ## Changing the context -/

/-- Whatever `Γ` provides in the situation `φ a`, the context `Δ` provides in the situation `a`. -/
structure Extends (Δ : Context α') (Γ : Context α) (φ : α' → α) : Prop where
  input : ∀ a, Δ.input a = Γ.input (φ a)
  space : Δ.Fits fun a => Γ.space (φ a)
  known : ∀ v ∈ Γ.known, Δ.Computes fun a => v (φ a)

theorem Fits.pull (h : Γ.Fits s) (e : Δ.Extends Γ φ) : Δ.Fits fun a => s (φ a) :=
  let ⟨c, h⟩ := h
  (e.space.room c).of_le fun a => h (φ a)

/-- The values that `Γ` knows are computed one after another, and then the program is run. -/
theorem Computes.pull (h : Γ.Computes f) (e : Δ.Extends Γ φ) : Δ.Computes fun a => f (φ a) := by
  suffices ∀ (l : List (α → ℕ)) (t : Term) (s : α' → ℕ), (∀ v ∈ l, Δ.Computes fun a => v (φ a)) → Δ.Fits s →
      (∀ a, Eval (Δ.input a) (s a) t (l.map (· (φ a)) ++ Δ.known.map (· a)) (num (f (φ a)))) →
      Δ.Computes fun a => f (φ a) from
    let ⟨t, c, ev⟩ := h
    this _ t _ e.known (e.space.room c) fun a => e.input a ▸ (ev (φ a)).append _
  intro l
  induction l with
  | nil => exact fun t s _ hs ev => .intro t hs ev
  | cons v l ih =>
    intro t s hl hs ev
    obtain ⟨⟨u, c, first⟩, rest⟩ := List.forall_mem_cons.1 hl
    refine ih (.bind (u.skips l.length) t) _ rest ((Fits.space.room c).add hs) fun a =>
      .bind (Eval.mono ?_ (Nat.le_add_right ..)) ((ev a).mono (Nat.le_add_left ..))
    exact List.length_map (as := l) (· (φ a)) ▸ (first a).skips _

theorem Extends.refl : Γ.Extends Γ fun a => a := by
  refine ⟨fun _ => rfl, .space, fun v hv => ?_⟩
  obtain ⟨l, r, eq⟩ := List.append_of_mem hv
  refine .intro (Term.var.skips l.length) .space fun a => ?_
  rw [eq, List.map_append, ← List.length_map (as := l) (· a)]
  exact (Eval.var (Nat.size_le.1 (Γ.known_le v hv a))).skips _

theorem Fits.comap (h : Γ.Fits s) (φ : α' → α) : (Γ.comap φ).Fits fun a => s (φ a) := h.imp fun _ h a => h (φ a)

theorem Computes.comap (h : Γ.Computes f) (φ : α' → α) : (Γ.comap φ).Computes fun a => f (φ a) :=
  h.pull ⟨fun _ => rfl, .space, fun _ hv => Extends.refl.known _ (List.mem_map_of_mem hv)⟩

theorem Fits.know (h : Γ.Fits s) {v : ∀ a, γ a} : (Γ.know v).Fits s :=
  h.imp fun c h a => (h a).trans (Nat.mul_le_mul_left c (Nat.succ_le_succ (Nat.le_add_right ..)))

theorem Computes.know (h : Γ.Computes f) {v : ∀ a, γ a} : (Γ.know v).Computes f :=
  h.pull (φ := fun a => a) ⟨fun _ => rfl, Fits.space.know, fun _ hv => Extends.refl.known _ (.tail _ hv)⟩

theorem Computes.known : (Γ.know f).Computes f := Extends.refl.known (fun a => num (f a)) (.head _)

theorem Computes.var : (Γ.ext β).Computes fun p => p.2 := .known

theorem Fits.weaken (h : Γ.Fits s) : (Γ.ext γ).Fits fun p => s p.1 := (h.comap _).know

theorem Computes.weaken (h : Γ.Computes f) : (Γ.ext γ).Computes fun p => f p.1 := (h.comap _).know

theorem Decides.weaken (h : Γ.Decides p) : (Γ.ext γ).Decides fun x => p x.1 := Computes.weaken h

theorem Decides.pull (h : Γ.Decides p) (e : Δ.Extends Γ φ) : Δ.Decides fun a => p (φ a) := Computes.pull h e

theorem Extends.comap {α'' : Type} (e : Δ.Extends Γ φ) (ψ : α'' → α') : (Δ.comap ψ).Extends Γ fun a => φ (ψ a) :=
  ⟨fun a => e.input (ψ a), e.space.comap ψ, fun v hv => (e.known v hv).comap ψ⟩

theorem Extends.know {δ : α' → Type} [∀ a, Numbered (δ a)] (e : Δ.Extends Γ φ) {v : ∀ a, δ a} : (Δ.know v).Extends Γ φ :=
  ⟨e.input, e.space.know, fun v hv => (e.known v hv).know⟩

theorem Extends.weaken {δ : α' → Type} [∀ a, Numbered (δ a)] (e : Δ.Extends Γ φ) : (Δ.ext δ).Extends Γ fun p => φ p.1 :=
  (e.comap _).know

theorem Extends.ext {x : ∀ a, β (φ a)} (e : Δ.Extends Γ φ) (hx : Δ.Computes x) :
    Δ.Extends (Γ.ext β) fun a => ⟨φ a, x a⟩ :=
  ⟨e.input, e.space.add hx.fits, List.forall_mem_cons.2 ⟨hx, List.forall_mem_map.2 e.known⟩⟩

/-! ## The constructions of the language -/

theorem Computes.succ (h : Γ.Computes n) : Γ.Computes fun a => n a + 1 :=
  let ⟨t, c, ev⟩ := h
  .intro t.succ ((Fits.space.room c).add (.const 1)) fun a => .succ ((ev a).mono (Nat.le_succ _))
    (Nat.lt_of_le_of_lt (ev a).lt (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _)))

theorem Computes.const {β : Type} [Numbered β] (b : β) : Γ.Computes fun _ => b := by
  suffices ∀ k : ℕ, Γ.Computes fun _ => k from this (num b)
  intro k
  induction k with
  | zero => exact ⟨.zero, 0, fun _ => .zero⟩
  | succ k ih => exact ih.succ

theorem Computes.cell (h : Γ.Computes n) : Γ.Computes fun a => (Γ.input a)[n a]? := by
  obtain ⟨t, c, ev⟩ := h
  refine .intro t.cell ((Fits.space.room c).add (.const 2)) fun a => ?_
  rw [show num (Γ.input a)[n a]? = cellNumber (Γ.input a)[n a]? by cases (Γ.input a)[n a]? <;> rfl]
  exact .cell ((ev a).mono (Nat.le_add_right ..)) (Nat.le_add_left ..)

theorem Computes.ne_zero (h : Γ.Computes n) : Γ.Decides fun a => n a ≠ 0 := by
  obtain ⟨t, c, ev⟩ := h
  refine Computes.congr (f := fun a => n a != 0)
    (.intro (.ite t (.succ .zero) .zero) ((Fits.space.room c).add (.const 1)) fun a => ?_) fun a => by simp [bne]; rfl
  replace ev := (ev a).mono (Nat.le_succ _)
  generalize n a = k at ev
  cases k
  · exact .no ev .zero
  · exact .yes ev (.succ .zero (Nat.one_lt_two_pow (Nat.succ_ne_zero _)))

/-- Each branch of a test has to work only where it is taken. -/
theorem Decides.cases (hp : Γ.Decides p) (yes : (Γ.comap (Subtype.val (p := p))).Computes fun a => f a.1)
    (no : (Γ.comap (Subtype.val (p := fun a => ¬ p a))).Computes fun a => f a.1) : Γ.Computes f := by
  obtain ⟨t, c, test⟩ := hp
  obtain ⟨t₁, c₁, yes⟩ := yes
  obtain ⟨t₂, c₂, no⟩ := no
  simp only [Context.comap, List.map_map] at yes no
  refine ⟨.ite t t₁ t₂, c + c₁ + c₂, fun a => ?_⟩
  replace test := (test a).mono (Nat.mul_le_mul_right _ (show c ≤ c + c₁ + c₂ by omega))
  by_cases h : p a <;> simp only [h, decide_true, decide_false] at test
  · exact .yes (n := 0) test ((yes ⟨a, h⟩).mono (Nat.mul_le_mul_right _ (by omega)))
  · exact .no test ((no ⟨a, h⟩).mono (Nat.mul_le_mul_right _ (by omega)))

@[space_rule] theorem Computes.ite [∀ a, Decidable (p a)] (hp : Γ.Decides p) (hf : Γ.Computes f) (hg : Γ.Computes g) :
    Γ.Computes fun a => if p a then f a else g a :=
  hp.cases ((hf.comap _).congr fun a => ite_eq_left a.2) ((hg.comap _).congr fun a => ite_eq_right a.2)

/-- A sequence is computed from its recurrence if its terms fit. -/
theorem Computes.recurrence (σ : ∀ a, ℕ → β a) (step : ∀ a, Fin (n a) → β a → β a)
    (eq : ∀ a (i : Fin (n a)), σ a (i + 1) = step a i (σ a i)) (hs : Γ.Fits s) (small : ∀ a, ∀ i ≤ n a, size (σ a i) ≤ s a)
    (hn : Γ.Computes n) (start : Γ.Computes fun a => σ a 0)
    (hstep : ((Γ.ext fun a => Fin (n a)).ext fun p => β p.1).Computes fun q => step q.1.1 q.1.2 q.2) :
    Γ.Computes fun a => σ a (n a) := by
  have room := ((Fits.space.add hn.fits).add hs).room
  obtain ⟨t₁, c₁, hn⟩ := hn
  obtain ⟨t₂, c₂, start⟩ := start
  obtain ⟨t₃, c₃, hstep⟩ := hstep
  simp only [Context.ext, Context.know, Context.comap, List.map_cons, List.map_map] at hstep
  refine .intro (.recur t₁ t₂ t₃) (((Fits.space.room c₁).add (Fits.space.room c₂)).add (room c₃)) fun a =>
    .recur (fun i => num (σ a i)) ((hn a).mono (by omega)) ((start a).mono (by omega)) fun i hi => ?_
  have index : size (⟨i, hi⟩ : Fin (n a)) ≤ size (n a) := Nat.size_le_size hi.le
  have value := small a i hi.le
  exact eq a ⟨i, hi⟩ ▸ (hstep ⟨⟨a, i, hi⟩, σ a i⟩).mono
    (le_trans (Nat.mul_le_mul_left c₃ (by dsimp only; omega)) (Nat.le_add_left ..))

/-- A while loop. The number `n` of rounds is not known, and the test and the step see only the current term. -/
theorem Computes.loop (σ : ∀ a, ℕ → β a) (n : α → ℕ) (hs : Γ.Fits s) (small : ∀ a, ∀ i ≤ n a, size (σ a i) ≤ s a)
    (start : Γ.Computes fun a => σ a 0)
    (test : ((Γ.comap fun p : Σ a, Fin (n a + 1) => p.1).know fun p => σ p.1 p.2).Decides fun p => p.2 < n p.1)
    (step : ((Γ.comap fun p : Σ a, Fin (n a) => p.1).know fun p => σ p.1 p.2).Computes fun p => σ p.1 (p.2 + 1)) :
    Γ.Computes fun a => σ a (n a) := by
  obtain ⟨t₁, c₁, start⟩ := start
  obtain ⟨t₂, c₂, test⟩ := test
  obtain ⟨t₃, c₃, step⟩ := step
  simp only [Context.know, Context.comap, List.map_cons, List.map_map] at test step
  refine .intro (.bind t₁ (.loop t₂ t₃)) ((Fits.space.add hs).room (c₁ + c₂ + c₃ + 1)) fun a =>
    .bind ((start a).mono (Nat.mul_le_mul (by omega) (by omega))) ?_
  suffices ∀ d i, i + d = n a → Eval (Γ.input a) ((c₁ + c₂ + c₃ + 1) * (Γ.space a + s a + 1)) (.loop t₂ t₃)
    (num (σ a i) :: Γ.known.map (· a)) (num (σ a (n a))) from this _ 0 (zero_add _)
  intro d
  induction d with
  | zero =>
    rintro i (rfl : i = n a)
    have value := small a _ le_rfl
    replace test := test ⟨a, n a, by omega⟩
    simp only [lt_irrefl, decide_false] at test
    exact .done (test.mono (Nat.mul_le_mul (by omega) (by omega)))
      (Nat.size_le.1 (value.trans (le_trans (by omega) (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)))))
  | succ d ih =>
    intro i hi
    have value := small a i (by omega)
    replace test := test ⟨a, i, by omega⟩
    simp only [show i < n a by omega, decide_true] at test
    exact .again (n := 0) (test.mono (Nat.mul_le_mul (by omega) (by omega)))
      ((step ⟨a, i, by omega⟩).mono (Nat.mul_le_mul (by omega) (by dsimp only; omega))) (ih (i + 1) (by omega))

end Context

end RamSpace
