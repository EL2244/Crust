import MALowerBound.World

/-!
# Downward self-reducible families of polynomials (Definition 9.1)

Each value of a polynomial of the family is the sum or the product of two values of the one before. In the families
that we need, the two points are projections of the given point, so we build this into the definition.
-/

noncomputable section

namespace MALowerBound

open Complexity Filter

variable {F : Type} [Field F] {M m : ℕ}

/-- A projection replaces each of `M` variables by one of `m` variables or by the constant 0 or 1. -/
abbrev Projection (M m : ℕ) : Type := Fin M → Fin m ⊕ Bool

def Projection.apply (σ : Projection M m) (p : Fin m → F) : Fin M → F :=
  fun i => (σ i).elim p fun b => if b then 1 else 0

/-- A step from one polynomial to the next: two points, and whether the values there are multiplied or added. -/
structure Step (M : ℕ) where
  (left right : Projection M M)
  multiply : Bool

instance : Coded (Step M) :=
  .comap (fun s => (s.left, s.right, s.multiply)) fun ⟨_, _, _⟩ ⟨_, _, _⟩ h => by cases h; rfl

def Step.combine (s : Step M) (u v : F) : F := if s.multiply then u * v else u + v

def Step.apply (s : Step M) (f : (Fin M → F) → F) (p : Fin M → F) : F :=
  s.combine (f (s.left.apply p)) (f (s.right.apply p))

/-- For each input length `m` and each field `𝔽 κ`, polynomials `f m κ 0, …, f m κ (I m)` of degree at most `D m` in
`M m` variables. The first is easy to evaluate, and each of the others comes from the one before by an easy step. -/
structure Family (W : World) where
  (M I D : ℕ → ℕ)
  f : ∀ m κ, ℕ → (Fin (M m) → W.𝔽 κ) → W.𝔽 κ
  step : ∀ m, ℕ → Step (M m)
  f_succ : ∀ m κ, ∀ i < I m, f m κ (i + 1) = (step m i).apply (f m κ i)
  degree : ∀ m κ, ∀ i ≤ I m, HasDegreeLE (f m κ i) (D m)
  fast_M : PolyTime M
  fast_I : PolyTime I
  fast_D : PolyTime D
  fast_step : PolyTime fun p : ℕ × ℕ => step p.1 p.2
  /-- The first polynomial is evaluated in time polynomial in `m` and in the size of the field. -/
  fast_first : PTimeWith W.O (paddedBy fun q : Σ m κ, Fin (M m) → W.𝔽 κ => 2 ^ q.2.1) fun q => f q.1 q.2.1 0 q.2.2

/-- A function on `(𝔽 κ) ^ M`, as a map from bits to bits. -/
def onBits {𝔽 : BinaryFields} {κ : ℕ} (f : (Fin M → 𝔽 κ) → 𝔽 κ) (x : Fin M × Fin (κ + 1) → Bool) : Fin (κ + 1) → Bool :=
  𝔽.bits (f fun i => 𝔽.bits.symm fun b => x (i, b))

/-- A circuit of size at most `s`, which may have `A`-gates, computes `f`. -/
def HasCircuit (A : Lang) {𝔽 : BinaryFields} {κ : ℕ} (f : (Fin M → 𝔽 κ) → 𝔽 κ) (s : ℕ) : Prop :=
  MapInSize (gatesWith A s) (onBits f) s

namespace Family

variable {W : World} (𝓕 : Family W)

/-- At each length, the language `H` is a projection of the last polynomial. -/
def Decides (H : Lang) : Prop := ∃ input : ∀ m, Projection (𝓕.M m) m, PolyTime input ∧
  ∀ m κ x, 𝓕.f m κ (𝓕.I m) ((input m).apply (cubePoint x)) = if atLength H m x then 1 else 0

/-- For all large `m`, all the polynomials have circuits of size `s m`, over a field that has polynomial size and is
large enough for Arthur's tests. -/
def HasCircuits (s : ℕ → ℕ) : Prop := ∃ c, ∀ᶠ m in atTop, ∃ κ, 3 * 𝓕.I m * 𝓕.D m ≤ 2 ^ (κ + 1) ∧ 2 ^ κ ≤ m ^ c ∧
  ∀ i ≤ 𝓕.I m, HasCircuit W.A (𝓕.f m κ i) (s m)

/-! The running times, as rules for the tactic `ptime`. -/

variable {𝓕} {α : Type} {e : α → Tree} {m κ i : α → ℕ}

@[ptime] theorem ptime_M (hm : PTime e m) : PTime e fun a => 𝓕.M (m a) := 𝓕.fast_M.call hm
@[ptime] theorem ptime_I (hm : PTime e m) : PTime e fun a => 𝓕.I (m a) := 𝓕.fast_I.call hm
@[ptime] theorem ptime_D (hm : PTime e m) : PTime e fun a => 𝓕.D (m a) := 𝓕.fast_D.call hm

@[ptime] theorem ptime_step (hm : PTime e m) (hi : PTime e i) : PTime e fun a => 𝓕.step (m a) (i a) :=
  𝓕.fast_step.call (hm.pair hi)

theorem ptimeWith_first {p : ∀ a, Fin (𝓕.M (m a)) → W.𝔽 (κ a)} (hm : PTime e m) (hκ : PTime e κ)
    (small : PBound e fun a => 2 ^ κ a) (hp : PTime e p) : PTimeWith W.O e fun a => 𝓕.f (m a) (κ a) 0 (p a) :=
  OTime.pull 𝓕.fast_first (fun a => ⟨m a, κ a, p a⟩)
    (show PTime e fun a => ((⟨m a, κ a, p a⟩ : Σ m κ, Fin (𝓕.M m) → W.𝔽 κ), 2 ^ κ a) by polytime)

end Family

end MALowerBound
