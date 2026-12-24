import RigidMatrices.Checking.Basic

/-!
# What a system of equations can express

The paper builds each system from gadgets, and a circuit computes its equations. Here the prover supplies the system,
and the verifier checks only that it *contains* certain equations. More equations do no harm, and neither does using one
unknown for two purposes. So the honest prover just collects the true equations that it needs, and names each unknown
after its value. No unknown is ever numbered by hand.

We shall meet three kinds of systems, so this file does not say what an equation is.
-/

noncomputable section

namespace RigidMatrices

/-- A kind of system. The systems are the elements of `S`, and their unknowns take values in `V`. -/
structure Language (S V : Type) : Type 1 where
  Solves : S → (ℕ → V) → Prop
  /-- The true equations between values. -/
  Fact : Type
  /-- Some equations are counted separately, because they prescribe a dense matrix. -/
  dense : Fact → Bool
  /-- The system contains the equation, when each value `x` is replaced by the unknown `name x`. -/
  Contains : S → (name : V → ℕ) → Fact → Prop
  /-- What the verifier may spend on an equation, and on a dense one. -/
  (cost denseCost : ℕ)
  /-- In the size of a system, factors that are polynomial in this number are ignored. -/
  slack : ℕ

namespace Language

variable {S V ι : Type} (L : Language S V) {N w v w' v' : ℕ} {Q Q' : S → (V → ℕ) → Prop}

/-- The system has a solution. -/
def Satisfiable (s : S) : Prop := ∃ X, L.Solves s X

/-- What the verifier may spend on `w` equations of which `v` are dense. -/
def budget (w v : ℕ) : ℕ := w * (L.cost + 1) + v * L.denseCost

/-- There are `w` true equations, of which `v` are dense, such that every system that contains them satisfies `Q`. -/
def Ensures (N w v : ℕ) (Q : S → (V → ℕ) → Prop) : Prop :=
  ∃ facts : List L.Fact, facts.length ≤ w ∧ facts.countP L.dense ≤ v ∧
    ∀ s name, (∀ x, name x < N) → (∀ f ∈ facts, L.Contains s name f) → Q s name

/-- So many true equations fit into one satisfiable system. -/
def HasRoom (N w v : ℕ) : Prop :=
  ∀ facts : List L.Fact, facts.length ≤ w → facts.countP L.dense ≤ v →
    ∃ s name, (∀ x, name x < N) ∧ (∀ f ∈ facts, L.Contains s name f) ∧ L.Satisfiable s

variable {L}

theorem Ensures.of_forall (h : ∀ s name, Q s name) : L.Ensures N w v Q :=
  ⟨[], by simp, by simp, fun s name _ _ => h s name⟩

theorem Ensures.imp (h : L.Ensures N w v Q) (follows : ∀ s name, (∀ x, name x < N) → Q s name → Q' s name) :
    L.Ensures N w v Q' :=
  Exists.imp (fun _ h => ⟨h.1, h.2.1, fun s name small has => follows s name small (h.2.2 s name small has)⟩) h

theorem Ensures.mono (h : L.Ensures N w v Q) (hw : w ≤ w') (hv : v ≤ v') : L.Ensures N w' v' Q :=
  Exists.imp (fun _ h => ⟨h.1.trans hw, h.2.1.trans hv, h.2.2⟩) h

theorem Ensures.and (h : L.Ensures N w v Q) (h' : L.Ensures N w' v' Q') :
    L.Ensures N (w + w') (v + v') fun s name => Q s name ∧ Q' s name := by
  obtain ⟨facts, length, dense, h⟩ := h
  obtain ⟨facts', length', dense', h'⟩ := h'
  exact ⟨facts ++ facts', by rw [List.length_append]; omega, by rw [List.countP_append]; omega,
    fun s name small contains => ⟨h s name small fun f hf => contains f (by simp [hf]),
      h' s name small fun f hf => contains f (by simp [hf])⟩⟩

theorem Ensures.all {n : ℕ} {Q : Fin n → S → (V → ℕ) → Prop} (h : ∀ i, L.Ensures N w v (Q i)) :
    L.Ensures N (n * w) (n * v) fun s name => ∀ i, Q i s name := by
  induction n with
  | zero => exact .of_forall fun _ _ i => i.elim0
  | succ n ih =>
    rw [Nat.succ_mul, Nat.succ_mul]
    exact ((ih fun i => h i.succ).and (h 0)).imp fun _ _ _ h => Fin.cases h.2 h.1

end Language

variable {Γ : Type} [Context Γ] {S V : Γ → Type} [∀ γ, Data (S γ)] (L : ∀ γ, Language (S γ) (V γ)) (w v : Γ → ℕ)

/-- The check `R` makes a system express the condition `P` on some of its unknowns, whose names `R` is given. -/
structure Expresses (P : ∀ γ, (ℕ → V γ) → Prop) (R : ∀ γ, S γ → (ℕ → ℕ) → Prop) : Prop where
  checks : Checks .polylog (fun x : Σ γ, S γ × (ℕ → Fin (2 ^ logOrder γ)) => (L x.1).budget (w x.1) (v x.1))
    fun x => R x.1 x.2.1 fun k => x.2.2 k
  sound : ∀ {γ s names X}, R γ s names → (L γ).Solves s X → P γ fun k => X (names k)
  complete : ∀ {γ y}, P γ y → (L γ).Ensures (2 ^ logOrder γ) (w γ) (v γ) fun s name => R γ s fun k => name (y k)

/-- The condition `P γ y`, on data `γ` that the verifier knows and on unknowns `y`, can be expressed by `w γ` equations
of which `v γ` are dense. -/
def ExpressibleBy (P : ∀ γ, (ℕ → V γ) → Prop) : Prop := ∃ R, Expresses L w v P R

/-- The same, with `O(w + 1)` equations of which `O(v)` are dense. -/
def Expressible (P : ∀ γ, (ℕ → V γ) → Prop) : Prop :=
  ∃ c : ℕ, ExpressibleBy L (fun γ => ((L γ).slack + 2) ^ c * (w γ + 1)) (fun γ => ((L γ).slack + 2) ^ c * v γ) P

/-- `n` is one of the ignored factors. -/
def Ignorable (n : Γ → ℕ) : Prop := ∃ c : ℕ, ∀ γ, n γ ≤ ((L γ).slack + 2) ^ c

/-- The verifier can compute the address `a γ k` from `k`. -/
abbrev Addresses (a : Γ → ℕ → ℕ) : Prop := Accessible fun x : Σ _ : Γ, ℕ => a x.1 x.2

/-- When new unknowns are introduced, the previous ones move to the even addresses. -/
def previous (k : ℕ) : ℕ := 2 * k

/-- The address of the new unknown with the index `i`. -/
def fresh {ι : Type} [Data ι] (i : ι) : ℕ := 2 * Data.key i + 1

/-- `O(1)` equations make a new unknown equal to `t`. -/
def IsTerm (t : ∀ γ, (ℕ → V γ) → V γ) : Prop :=
  Expressible L (fun _ => 0) (fun _ => 0) fun γ y => y 1 = t γ fun k => y (previous k)

end RigidMatrices
