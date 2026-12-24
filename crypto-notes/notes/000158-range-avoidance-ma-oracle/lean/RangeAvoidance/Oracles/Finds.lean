import RangeAvoidance.Strings

/-!
# Reasoning about algorithms that ask questions

The answer to a borderline question is not determined, and so neither is the result of a procedure that asks one. We
therefore describe a procedure by what is true of its result whatever the answers: `Finds e K R` says that in
polynomial time, with questions of the kind `K`, one finds a value with the property `R`. The rules of this file put such
procedures in sequence and in loops, in the manner of Hoare logic.

A world `ω` holds whatever the algorithm can learn only by asking, such as an oracle or a black box.
-/

noncomputable section

namespace RangeAvoidance

open Complexity

/-- A kind of questions. `Askable e ok` says that, given the parameters `a`, one can put a question such that every answer
`b` that may be given in the world `ω` satisfies `ok a ω b`. -/
structure Questions (Ω : Type) : Type 1 where
  Askable : ∀ {α : Type}, (α → Tree) → (α → Ω → Bool → Prop) → Prop
  idle : ∀ {α : Type} {e : α → Tree}, Askable e fun _ _ _ => True
  pull : ∀ {α α' : Type} {e : α → Tree} {e' : α' → Tree} {ok ok'}, Askable e ok → ∀ φ : α' → α,
    (PTree e' fun a => e (φ a)) → (∀ a ω b, ok (φ a) ω b → ok' a ω b) → Askable e' ok'
  branch : ∀ {α : Type} {e : α → Tree} {c : α → Prop} {ok : α → Ω → Bool → Prop}, PDec e c →
    Askable (sub e c) (fun p => ok p.1) → Askable (sub e fun a => ¬c a) (fun p => ok p.1) → Askable e ok

/-- Each answer in the list is acceptable after the answers before it. -/
def Dialogue (ok : List Bool → Bool → Prop) (l : List Bool) : Prop := ∀ k (hk : k < l.length), ok (l.take k) l[k]

theorem Dialogue.take {ok ok' : List Bool → Bool → Prop} {l : List Bool} (h : Dialogue ok l) (n : ℕ)
    (imp : ∀ u b, u.length < n → ok u b → ok' u b) : Dialogue ok' (l.take n) := fun k hk => by
  rw [List.length_take] at hk
  rw [List.getElem_take, List.take_take, Nat.min_eq_left (by omega)]
  exact imp _ _ (by rw [List.length_take]; omega) (h k (by omega))

theorem Dialogue.drop {ok : List Bool → Bool → Prop} {l : List Bool} (h : Dialogue ok l) (n : ℕ) :
    Dialogue (fun u => ok (l.take n ++ u)) (l.drop n) := fun k hk => by
  rw [List.length_drop] at hk
  simpa only [List.getElem_drop, List.take_add] using h (n + k) (by omega)

variable {α α' Ω : Type} {β γ : α → Type} [∀ a, Coded (β a)] [∀ a, Coded (γ a)]

/-- An algorithm asks polynomially many questions of the kind `K`, each depending on the answers so far, and computes from
the answers a value `y` with `R a ω y`. -/
def Finds (e : α → Tree) (K : Questions Ω) (R : ∀ a, Ω → β a → Prop) : Prop :=
  ∃ (rounds : α → ℕ) (ok : α → List Bool → Ω → Bool → Prop) (out : ∀ a, List Bool → β a), PTime e rounds ∧
    K.Askable (ext e fun _ => List Bool) (fun p => ok p.1 p.2) ∧ PTime (ext e fun _ => List Bool) (fun p => out p.1 p.2) ∧
    ∀ a ω l, rounds a ≤ l.length → Dialogue (fun u => ok a u ω) l → R a ω (out a l)

/-- The same, with exactly `rounds a` questions. -/
def FindsIn (e : α → Tree) (K : Questions Ω) (rounds : α → ℕ) (R : ∀ a, Ω → β a → Prop) : Prop :=
  ∃ (ok : α → List Bool → Ω → Bool → Prop) (out : ∀ a, List Bool → β a), PTime e rounds ∧
    K.Askable (ext e fun _ => List Bool) (fun p => ok p.1 p.2) ∧ PTime (ext e fun _ => List Bool) (fun p => out p.1 p.2) ∧
    ∀ a ω l, rounds a ≤ l.length → Dialogue (fun u => ok a u ω) l → R a ω (out a l)

/-- The result is `f a ω`, whatever the answers. -/
abbrev Computes (e : α → Tree) (K : Questions Ω) (f : ∀ a, Ω → β a) : Prop := Finds e K fun a ω y => y = f a ω

variable {e : α → Tree} {e' : α' → Tree} {K : Questions Ω} {R R' : ∀ a, Ω → β a → Prop} {S : ∀ a, Ω → γ a → Prop}

theorem Questions.ite {c : α → Prop} [∀ a, Decidable (c a)] {ok ok' : α → Ω → Bool → Prop} (hc : PDec e c)
    (h : K.Askable e ok) (h' : K.Askable e ok') : K.Askable e fun a => if c a then ok a else ok' a :=
  K.branch hc (K.pull h Subtype.val .self fun p _ _ h => by simpa [p.2] using h)
    (K.pull h' Subtype.val .self fun p _ _ h => by simpa [p.2] using h)

/-- A number that is computed from a value of bounded size has a computed bound that does not depend on the value. -/
theorem exists_bound {m : (Σ a, β a) → ℕ} (hm : PTime (ext e β) m) (hβ : Bounded e β) :
    ∃ b : α → ℕ, PTime e b ∧ ∀ a x, m ⟨a, x⟩ ≤ b a :=
  let ⟨_, hb, le⟩ := hm.pbound.exists_forall_le hβ
  let ⟨b, hb, le'⟩ := hb.exists_ptime
  ⟨b, hb, fun a x => (le ⟨a, x⟩).trans (le' a)⟩

/-! ## Rules that count the questions -/

namespace FindsIn

variable {r b n : α → ℕ}

theorem finds (h : FindsIn e K r R) : Finds e K R := ⟨r, h⟩

theorem mono (h : FindsIn e K r R) (imp : ∀ a ω y, R a ω y → R' a ω y) : FindsIn e K r R' :=
  let ⟨ok, out, hr, hok, hout, right⟩ := h
  ⟨ok, out, hr, hok, hout, fun a ω l le d => imp _ _ _ (right a ω l le d)⟩

/-- A procedure followed by a computation. -/
theorem map (h : FindsIn e K r R) (f : ∀ a, β a → γ a) (hf : PTime (ext e β) fun p => f p.1 p.2)
    (imp : ∀ a ω y, R a ω y → S a ω (f a y)) : FindsIn e K r S :=
  let ⟨ok, out, hr, hok, hout, right⟩ := h
  ⟨ok, fun a l => f a (out a l), hr, hok, hf.substAlong Sigma.fst ptree_ext hout, fun a ω l le d => imp _ _ _ (right a ω l le d)⟩

/-- One question is asked. -/
theorem ask {ok : α → Ω → Bool → Prop} (h : K.Askable e ok) : FindsIn e K (fun _ => 1) ok :=
  ⟨fun a _ => ok a, fun _ l => l.getD 0 false, .const 1, K.pull h Sigma.fst ptree_ext fun _ _ _ h => h, by ptime,
    fun | _, _, _ :: _, le, d => d 0 le⟩

/-- One procedure after another. The second may assume that the first has done its job. -/
theorem bind (h : FindsIn e K r R) (hb : PTime e b)
    (next : FindsIn (ext e β) K (fun p => b p.1) fun p ω z => R p.1 ω p.2 → S p.1 ω z) :
    FindsIn e K (fun a => r a + b a) S := by
  obtain ⟨ok, out, hr, hok, hout, right⟩ := h
  obtain ⟨ok', out', -, hok', hout', right'⟩ := next
  let resume (p : Σ _ : α, List Bool) : Σ _ : Σ a, β a, List Bool := ⟨⟨p.1, out p.1 (p.2.take (r p.1))⟩, p.2.drop (r p.1)⟩
  have hresume : PTree (ext e fun _ => List Bool) fun p => ext (ext e β) (fun _ => List Bool) (resume p) := by
    unfold resume; ptree
  refine ⟨fun a l => if l.length < r a then ok a l else ok' ⟨a, out a (l.take (r a))⟩ (l.drop (r a)),
    fun a l => out' ⟨a, out a (l.take (r a))⟩ (l.drop (r a)), by ptime,
    K.ite (by ptime) hok (K.pull hok' resume hresume fun _ _ _ h => h), hout'.pull resume hresume, fun a ω l long d => ?_⟩
  have len : (l.take (r a)).length = r a := List.length_take_of_le (le_trans (Nat.le_add_right _ _) long)
  refine right' ⟨a, _⟩ ω _ (by rw [List.length_drop]; exact Nat.le_sub_of_add_le' long)
    (fun k hk => ?_) (right a ω _ len.ge (d.take _ fun u b lt h => by simpa only [ite_eq_left lt] using h))
  have := d.drop (r a) k hk
  dsimp only at this
  rwa [ite_eq_right (by rw [List.length_append]; omega), List.take_left' len, List.drop_left' len] at this

/-- A loop with the invariant `I`, whose state has bounded size. -/
theorem loop {x : ∀ a, β a} (I : ∀ a, Ω → ℕ → β a → Prop) (hβ : Bounded e β) (hn : PTime e n) (hb : PTime e b)
    (hx : PTime e x) (step : FindsIn (ext (ext e fun _ => ℕ) fun p => β p.1) K (fun p => b p.1.1) fun p ω y =>
      p.1.2 < n p.1.1 → I p.1.1 ω p.1.2 p.2 → I p.1.1 ω (p.1.2 + 1) y) :
    FindsIn e K (fun a => b a * n a) fun a ω y => I a ω 0 (x a) → I a ω (n a) y := by
  obtain ⟨ok, out, -, hok, hout, right⟩ := step
  -- The pass number `i` gets the answers from `b a * i` on.
  let state (a : α) (l : List Bool) (i : ℕ) : β a :=
    Nat.rec (x a) (fun i y => out ⟨⟨a, i⟩, y⟩ ((l.drop (b a * i)).take (b a))) i
  have hstate {i : (Σ _ : α, List Bool) → ℕ} (hi : PTime (ext e fun _ => List Bool) i) :
      PTime (ext e fun _ => List Bool) fun p => state p.1 p.2 (i p) :=
    PTime.recurrence (σ := fun p => state p.1 p.2)
      (f := fun p i y => out ⟨⟨p.1, i⟩, y⟩ ((p.2.drop (b p.1 * i)).take (b p.1))) (hβ.pull Sigma.fst ptree_ext)
      (fun _ _ _ => rfl) hi hx.weaken (by ptime)
  let resume (p : Σ _ : α, List Bool) : Σ _ : Σ q : Σ _ : α, ℕ, β q.1, List Bool :=
    ⟨⟨⟨p.1, p.2.length / b p.1⟩, state p.1 p.2 (p.2.length / b p.1)⟩, p.2.drop (b p.1 * (p.2.length / b p.1))⟩
  have pass : PTime (ext e fun _ => List Bool) fun p => p.2.length / b p.1 := by ptime
  refine ⟨fun a l => ok (resume ⟨a, l⟩).1 (resume ⟨a, l⟩).2, fun a l => state a l (n a), by ptime,
    K.pull hok resume (((ptree_ext.node pass).node (hstate pass)).node
      (show PTime (ext e fun _ => List Bool) fun p => p.2.drop (b p.1 * (p.2.length / b p.1)) by ptime)) fun _ _ _ h => h,
    hstate hn.weaken, fun a ω l long d start => ?_⟩
  suffices ∀ i ≤ n a, I a ω i (state a l i) from this _ le_rfl
  intro i hi
  induction i with
  | zero => exact start
  | succ i ih =>
    have room : b a * i + b a ≤ l.length := (Nat.mul_le_mul_left _ hi).trans long
    have len : (l.take (b a * i)).length = b a * i := List.length_take_of_le (by omega)
    refine right ⟨⟨a, i⟩, state a l i⟩ ω _ (by simp; omega)
      ((d.drop _).take _ fun u c lt h => ?_) hi (ih (by omega))
    have div : (l.take (b a * i) ++ u).length / b a = i := by
      rw [List.length_append, len, Nat.mul_add_div (by omega), Nat.div_eq_of_lt lt]; rfl
    have same (j : ℕ) (le : j ≤ i) : state a (l.take (b a * i) ++ u) j = state a l j := by
      induction j with
      | zero => rfl
      | succ j ih =>
        have early : b a * j + b a ≤ b a * i := Nat.mul_le_mul_left _ le
        have next (l) : state a l (j + 1) = out ⟨⟨a, j⟩, state a l j⟩ ((l.drop (b a * j)).take (b a)) := rfl
        rw [next, next, ih (by omega), List.take_drop, List.take_drop, List.take_append_of_le_length (by omega),
          List.take_take, Nat.min_eq_left early]
    dsimp only [resume] at h
    rwa [div, List.drop_left' len, same i le_rfl] at h

end FindsIn

/-! ## Rules that do not -/

namespace Finds

theorem mono (h : Finds e K R) (imp : ∀ a ω y, R a ω y → R' a ω y) : Finds e K R' := Exists.imp (fun _ h => FindsIn.mono h imp) h

theorem map (h : Finds e K R) (f : ∀ a, β a → γ a) (hf : PTime (ext e β) fun p => f p.1 p.2)
    (right : ∀ a ω y, R a ω y → S a ω (f a y)) : Finds e K S := Exists.imp (fun _ h => FindsIn.map h f hf right) h

theorem ask {ok : α → Ω → Bool → Prop} (h : K.Askable e ok) : Finds e K ok := ⟨_, FindsIn.ask h⟩

/-- No question is asked. -/
theorem of_ptime {f : ∀ a, β a} (hf : PTime e f) (right : ∀ a ω, R a ω (f a)) : Finds e K R :=
  ⟨fun _ => 0, fun _ _ _ _ => True, fun a _ => f a, .const 0, K.idle, hf.weaken, fun a ω _ _ _ => right a ω⟩

/-- Calling a procedure on computed parameters. -/
theorem pull (h : Finds e K R) (φ : α' → α) (hφ : PTree e' fun a => e (φ a)) : Finds e' K fun a => R (φ a) :=
  let ⟨r, ok, out, hr, hok, hout, right⟩ := h
  ⟨fun a => r (φ a), fun a => ok (φ a), fun a => out (φ a), hr.pull φ hφ,
    K.pull hok (fun p => ⟨φ p.1, p.2⟩) (hφ.ext_map fun _ => List Bool) fun _ _ _ h => h, hout.pull _ (hφ.ext_map _),
    fun _ => right _⟩

/-- If the last parameter is short, the number of questions need not depend on it. -/
theorem uniformly {γ : (Σ a, β a) → Type} [∀ p, Coded (γ p)] {S : ∀ p, Ω → γ p → Prop} {k : α → ℕ}
    (h : Finds (ext e β) K S) (hk : PBound e k) :
    ∃ b : α → ℕ, PTime e b ∧ FindsIn (ext e β) K (fun p => b p.1) fun p ω z => (enc p.2).size ≤ k p.1 → S p ω z :=
  let ⟨r, ok, out, hr, hok, hout, right⟩ := h
  let ⟨_, hb, le⟩ := PBound.uniform (m := fun a y => r ⟨a, y⟩) hr.pbound hk
  let ⟨b, hb, le'⟩ := hb.exists_ptime
  ⟨b, hb, ok, out, hb.weaken, hok, hout, fun p ω l long d short => right p ω l (((le _ _ short).trans (le' _)).trans long) d⟩

/-- What is found is short. -/
theorem short (h : Finds e K R) : ∃ k, PBound e k ∧ Finds e K fun a ω y => (enc y).size ≤ k a ∧ R a ω y := by
  obtain ⟨r, ok, out, hr, hok, hout, right⟩ := h
  obtain ⟨k, hk, le⟩ := (hout.pull (e' := ext e fun a => {l : List Bool // l.length ≤ r a}) (fun p => ⟨p.1, p.2.1⟩)
    .self).size.exists_forall_le ((Bounded.const Bool).list hr.pbound)
  exact ⟨k, hk, r, ok, fun a l => out a (l.take (r a)), hr, hok, by ptime, fun a ω l long d =>
    ⟨le ⟨a, _, List.length_take_le _ l⟩, right a ω _ (List.length_take_of_le long).ge (d.take _ fun _ _ _ h => h)⟩⟩

/-- One procedure after another. -/
theorem bind (h : Finds e K R) (next : Finds (ext e β) K fun p ω z => R p.1 ω p.2 → S p.1 ω z) : Finds e K S :=
  let ⟨k, hk, r, h⟩ := h.short
  let ⟨_, hb, next⟩ := next.uniformly hk
  (FindsIn.bind (r := r) (R := fun a ω y => (enc y).size ≤ k a ∧ R a ω y) h hb
    (next.mono fun _ _ _ h found => h found.1 found.2)).finds

/-- A loop with the invariant `I`, whose state has bounded size. -/
theorem loop {n : α → ℕ} {x : ∀ a, β a} (I : ∀ a, Ω → ℕ → β a → Prop) (hβ : Bounded e β) (hn : PTime e n)
    (hx : PTime e x) (step : Finds (ext (ext e fun _ => ℕ) fun p => β p.1) K fun p ω y =>
      p.1.2 < n p.1.1 → I p.1.1 ω p.1.2 p.2 → I p.1.1 ω (p.1.2 + 1) y) :
    Finds e K fun a ω y => I a ω 0 (x a) → I a ω (n a) y := by
  obtain ⟨r, ok, out, hr, hok, hout, right⟩ := step
  obtain ⟨b, hb, le⟩ := exists_bound (e := e) (β := fun a => Fin (n a) × β a) (m := fun p => r ⟨⟨p.1, p.2.1.1⟩, p.2.2⟩)
    (hr.pull (fun p : Σ a, Fin (n a) × β a => ⟨⟨p.1, p.2.1.1⟩, p.2.2⟩) (by ptree)) (by ptime)
  exact ⟨_, FindsIn.loop I hβ hn hb hx ⟨ok, out, hb.weaken.weaken, hok, hout, fun p ω l long d lt =>
    right p ω l ((le p.1.1 (⟨p.1.2, lt⟩, p.2)).trans long) d lt⟩⟩

/-- A distinction of cases. -/
theorem branch {c : α → Prop} (hc : PDec e c) (yes : Finds (sub e c) K fun p => R p.1)
    (no : Finds (sub e fun a => ¬c a) K fun p => R p.1) : Finds e K R := by
  classical
  obtain ⟨r, ok, out, hr, hok, hout, right⟩ := yes
  obtain ⟨r', ok', out', hr', hok', hout', right'⟩ := no
  refine ⟨fun a => if h : c a then r ⟨a, h⟩ else r' ⟨a, h⟩, fun a => if h : c a then ok ⟨a, h⟩ else ok' ⟨a, h⟩,
    fun a l => if h : c a then out ⟨a, h⟩ l else out' ⟨a, h⟩ l, .dite hc hr hr',
    K.branch hc.weaken (K.pull hok _ ptree_sub_ext fun p _ _ h => by simpa [p.2] using h)
      (K.pull hok' _ (ptree_sub_ext (c := fun a => ¬c a)) fun p _ _ h => by simpa [p.2] using h),
    .dite hc.weaken (hout.pull _ (ptree_sub_ext (β := fun _ => List Bool)) :)
      (hout'.pull _ (ptree_sub_ext (β := fun _ => List Bool) (c := fun a => ¬c a)) :), fun a ω l => ?_⟩
  by_cases h : c a
  · simpa only [dite_eq_left h] using right ⟨a, h⟩ ω l
  · simpa only [dite_eq_right h] using right' ⟨a, h⟩ ω l

/-- A table, entry by entry. -/
theorem table {ι : α → Type} [∀ a, Coded (ι a)] [∀ a, Finite (ι a)] {R : ∀ a, Ω → ι a → β a → Prop} {x : ∀ a, β a}
    (hι : Listed e ι) (hβ : Bounded e β) (hx : PTime e x) (h : Finds (ext e ι) K fun p ω => R p.1 ω p.2) :
    Finds e K fun a ω (t : ι a → β a) => ∀ i, R a ω i (t i) := by
  classical
  refine (loop (n := fun a => (allOf (ι a)).length) (x := fun a (_ : ι a) => x a)
    (fun a ω k t => ∀ i ∈ (allOf (ι a)).take k, R a ω i (t i)) (by ptime) (by ptime) (by ptime) ?_).mono
    fun a ω t h i => h (by simp) i (by rw [List.take_length]; exact mem_allOf i)
  refine branch (c := fun p => p.1.2 < (allOf (ι p.1.1)).length) (by ptime) ?_
    (.of_ptime (f := fun p => p.1.2) (by ptime) fun p _ lt => absurd lt p.2)
  refine (h.pull (fun p => ⟨p.1.1.1, (allOf (ι p.1.1.1))[p.1.1.2]'p.2⟩) (by ptree)).map
    (fun p y i => if i = (allOf (ι p.1.1.1))[p.1.1.2]'p.2 then y else p.1.2 i) (by ptime) fun p ω y hy lt old i mem => ?_
  dsimp only
  split
  · next eq => exact eq ▸ hy
  · next ne =>
    rw [List.take_succ_eq_append_getElem lt, List.mem_append, List.mem_singleton] at mem
    exact old i (mem.resolve_right ne)

end Finds

theorem Computes.of_ptime {f : ∀ a, β a} (hf : PTime e f) : Computes e K fun a _ => f a := Finds.of_ptime hf fun _ _ => rfl

/-- Using a computed value in a further computation. -/
theorem Computes.comp {f : ∀ a, Ω → β a} (hf : Computes e K f) (g : ∀ a, Ω → β a → γ a)
    (hg : Computes (ext e β) K fun p ω => g p.1 ω p.2) : Computes e K fun a ω => g a ω (f a ω) :=
  hf.bind (hg.mono fun _ _ _ h eq => h.trans (congrArg _ eq))

/-- Using a computed value in a computation that asks no questions. -/
theorem Computes.apply {f : ∀ a, Ω → β a} (hf : Computes e K f) (g : ∀ a, β a → γ a)
    (hg : PTime (ext e β) fun p => g p.1 p.2) : Computes e K fun a ω => g a (f a ω) :=
  hf.comp (fun a _ => g a) (.of_ptime hg)

theorem Computes.pair {f : ∀ a, Ω → β a} {g : ∀ a, Ω → γ a} (hf : Computes e K f) (hg : Computes e K g) :
    Computes e K fun a ω => (f a ω, g a ω) :=
  hf.comp (fun a ω x => (x, g a ω)) (Computes.apply (hg.pull Sigma.fst ptree_ext) (fun p y => (p.2, y)) (by ptime))

theorem Computes.ite {c : α → Prop} [∀ a, Decidable (c a)] {f g : ∀ a, Ω → β a} (hc : PDec e c) (hf : Computes e K f)
    (hg : Computes e K g) : Computes e K fun a ω => if c a then f a ω else g a ω :=
  (hf.pair hg).apply (fun a x => if c a then x.1 else x.2) (by ptime)

/-- A table of strings. -/
theorem Computes.table {ι : α → Type} [∀ a, Coded (ι a)] [∀ a, Finite (ι a)] {n : α → ℕ} {f : ∀ a, Ω → ι a → Str (n a)}
    (hι : Listed e ι) (hn : PTime e n) (h : Computes (ext e ι) K fun p ω => f p.1 ω p.2) : Computes e K f :=
  (Finds.table (R := fun a ω i y => y = f a ω i) (x := fun _ _ => 0) hι (by ptime) (by ptime) h).mono fun _ _ _ => funext

end RangeAvoidance
