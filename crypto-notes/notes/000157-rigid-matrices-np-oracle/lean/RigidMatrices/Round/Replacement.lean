import RigidMatrices.Round.Constants
import RigidMatrices.Round.Simulation
import Shared.LinearAlgebra.GrowthTactic

/-!
# What the verifier accepts in place of a system

The verifier checks that the new system contains the equations of all the gadgets. This file puts in the sizes that
`Constants.lean` chose, and checks that for large orders they meet the provisos collected along the way.
-/

noncomputable section

set_option synthInstance.maxSize 2000

namespace RigidMatrices.Round

open Filter

variable {K : Type} [Field K] [Fintype K] {claims : FewClaims K} {C D g e κ κ₀ c ν n j W V W' V' : ℕ}

/-- A check under which a satisfiable new system stands for a satisfiable old one. -/
structure Replacement (claims : FewClaims K) (g C e κ₀ : ℕ) where
  Accepts : ∀ x : Σ ν : ℕ, Task K claims.φ g (logOrder ν), x.2.NewSystem → Prop
  checks : Checks .polylog (fun x : Σ x : Σ ν : ℕ, Task K claims.φ g (logOrder ν), x.2.NewSystem =>
    x.1.2.stage.language.budget (x.1.2.equations C e) (x.1.2.denseEquations e)) fun x => Accepts x.1 x.2
  sound : ∀ {x s'}, Accepts x s' → s'.Satisfiable x.2.stage.tables → x.2.stage.Valid claims → κ₀ ≤ x.2.stage.κ →
    x.2.system.Satisfiable x.2.stage.tables
  complete : ∀ {F : Type} [Data F] {Hard : ℕ → ∀ n, Square n F → Prop} {c : ℕ}, Decomposes K Hard c →
    OrAborts Hard fun x : Σ ν : ℕ, Task K claims.φ g (logOrder ν) =>
      x.2.stage.Ready → κ₀ ≤ x.2.stage.κ → 4 ^ x.2.stage.κ ≤ c →
      (claims.φ.length + 3) * x.2.equations C e < x.2.stage.W → x.2.stage.W ≤ 2 ^ x.1 →
      x.2.denseEquations e ≤ x.2.stage.V → x.2.stage.Valid claims → x.2.system.Satisfiable x.2.stage.tables →
      ∃ s', Accepts x s' ∧ s'.Satisfiable x.2.stage.tables

variable (claims) in
/-- For batches of any size `g`, the new system needs only `C k` equations for each batch, and polylog(`k`) for each
step of a program. -/
theorem exists_replacement : ∃ C, ∀ g, 0 < g → ∃ e κ₀, Nonempty (Replacement claims g C e κ₀) := by
  refine Exists.imp (fun C batched g pos => ?_) (batched_equations claims)
  obtain ⟨κ₀, Gadgets, enforces⟩ := batched g pos
  obtain ⟨e, expressible⟩ :=
    Task.Passes.cost (Γ := Σ ν : ℕ, Task K claims.φ g (logOrder ν)) enforces (·.2) (by checkable)
  obtain ⟨κ₁, attains⟩ :=
    Task.Passes.complete (Γ := Σ ν : ℕ, Task K claims.φ g (logOrder ν)) enforces (·.2) (by checkable)
  obtain ⟨Accepts, checks, sound, complete⟩ := expressible.reduction
  refine ⟨e, κ₀ + κ₁, Accepts, checks, fun accepts h valid large => ?_, fun decomposes => (attains decomposes).mono ?_⟩
  · exact (sound accepts ((System.language_satisfiable _).2 h)).sound enforces valid (by omega)
  · intro x passes ready large rank room small dense valid satisfiable
    obtain ⟨s', accepts, h⟩ := complete (fun _ length few => System.hasRoom _ room small _ length (few.trans dense))
      (passes ⟨ready, (Nat.le_add_left ..).trans large, rank⟩ satisfiable valid)
    exact ⟨s', accepts, (System.language_satisfiable _).1 h⟩

/-- The sizes are those of a round, and are small compared with the order. The verifier checks this first. -/
structure Suitable (κ c ν n j W V W' V' : ℕ) : Prop where
  sizes : RoundSizes κ c ν W V W' V'
  n_le : n ≤ (ν + 2) ^ 2
  j_le : j ≤ ν
  κ_le : 10000 * κ ≤ ν
  W_le : W' ≤ 2 ^ ν

variable (claims) in
/-- The tables are valid, have `O(log N)` places, and their fixed matrices are sparse. -/
structure ValidTables (T : Tables K claims.φ (2 ^ ν) n) : Prop where
  few : n ≤ claims.c * (ν + 1)
  valid : claims.Valid T
  sparse : ∀ i, Sparse (2 ^ (ν / 33)) (T.const i)

/-- The fixed matrices of the tables, given as lists. -/
def ListsConstants {φ : Format} (T : Tables K φ (2 ^ ν) n) (const : Fin φ.constants → KnownMatrix ν (Fin n → K)) :
    Prop := ∀ i, (const i).toMatrix = T.const i

theorem ValidTables.exists_lists {T : Tables K claims.φ (2 ^ ν) n} (valid : ValidTables claims T) :
    ∃ const, ListsConstants T const :=
  Classical.skolem.1 fun i => KnownMatrix.exists_eq ((valid.sparse i).mono (Nat.pow_le_pow_right two_pos (by omega)))

variable (R : Replacement claims g C e κ₀)
  (room : ∀ {ν W V W' V'}, RoundSizes κ c ν W V W' V' → Room (claims.φ.length + 3) C D g e κ ν W V W' V')

/-- The task of halving the system `s`. -/
abbrev task (h : Suitable κ c ν n j W V W' V') (T : Tables K claims.φ (2 ^ ν) n)
    (const : Fin claims.φ.constants → KnownMatrix ν (Fin n → K)) (s : System K claims.φ ν n (j + κ) W V) :
    Task K claims.φ g ν :=
  have few : W ≤ (2 * D + 2) * W := Nat.le_mul_of_pos_left W (Nat.succ_pos _)
  have room := room h.sizes
  { stage :=
      { n, j, κ, W := W', V := V', batches := W / g + 1, inputs := D * ν + 1, steps := (2 * D + 2) * W,
        check := T.check, const, n_le := h.n_le, j_le := h.j_le, κ_le := h.κ_le, batches_le := room.batches.trans few,
        inputs_pos := Nat.succ_pos _, inputs_le := room.inputs.trans few, steps_le := room.steps.trans h.W_le },
    W, V, system := s, pos := room.pos, enough := room.enough, few, few_dense := room.boundary.trans few }

section
variable (h : Suitable κ c ν n j W V W' V') {T : Tables K claims.φ (2 ^ ν) n}
  {const : Fin claims.φ.constants → KnownMatrix ν (Fin n → K)} (s : System K claims.φ ν n (j + κ) W V)

theorem task_tables (same : ListsConstants T const) : (task room h T const s).stage.tables = T :=
  congrArg (Tables.mk T.check) (funext same)

theorem task_satisfiable (same : ListsConstants T const) {j W V : ℕ} (s' : System K claims.φ ν n j W V) :
    s'.Satisfiable (task room h T const s).stage.tables ↔ s'.Satisfiable T := by rw [task_tables room h s same]

theorem task_valid (same : ListsConstants T const) (valid : ValidTables claims T) :
    (task room h T const s).stage.Valid claims :=
  ⟨valid.few, by rw [task_tables room h s same]; exact valid.valid⟩

end

namespace Replacement

/-- The prover gives the fixed matrices as lists, and the verifier accepts `s'` in place of `s`. -/
def Reduces (T : Tables K claims.φ (2 ^ ν) n) (s : System K claims.φ ν n (j + κ) W V)
    (s' : System K claims.φ ν n j W' V') : Prop :=
  ∃ (h : Suitable κ c ν n j W V W' V') (const : _), ListsConstants T const ∧ R.Accepts ⟨ν, task room h T const s⟩ s'

variable {R room} in
theorem Reduces.sound {T} {s : System K claims.φ ν n (j + κ) W V} {s' : System K claims.φ ν n j W' V'}
    (h : R.Reduces room T s s') (large : κ₀ ≤ κ) (valid : ValidTables claims T) (satisfiable : s'.Satisfiable T) :
    s.Satisfiable T := by
  obtain ⟨h, const, same, accepts⟩ := h
  exact (task_satisfiable room h s same s).1 <|
    R.sound accepts ((task_satisfiable room h s same s').2 satisfiable) (task_valid room h s same valid) large

/-- For systems of size `2 ^ O(√ν)` and large orders, the stage is ready. -/
theorem eventually_ready (plans : PlansWithin K claims.φ D) (B : ℕ) : ∀ᶠ ν : ℕ in atTop,
    ∀ {n j W V W' V' T} (s : System K claims.φ ν n (j + κ) W V), ValidTables claims T → RoundSizes κ c ν W V W' V' →
      W' * 2 ^ j ≤ 2 ^ (B * (ν.sqrt + 1)) →
      ∃ h : Suitable κ c ν n j W V W' V', ∀ const, ListsConstants T const → (task room h T const s).stage.Ready := by
  have square : ∀ᶠ ν : ℕ in atTop, claims.c * (ν + 1) ≤ (ν + 2) ^ 2 := by generalize claims.c = a; growth
  have power : ∀ᶠ ν : ℕ in atTop, claims.c * (ν + 1) ≤ 2 ^ (ν / 10000) := by generalize claims.c = a; growth
  have root : ∀ᶠ ν : ℕ in atTop, (κ + B) * (ν.sqrt + 1) ≤ ν / 1000 := by generalize κ + B = a; growth
  filter_upwards [plans (κ + B), square, power, root, eventually_ge_atTop (10000 * (κ + 1))]
    with ν plans square power root large n j W V W' V' T s valid sizes small
  obtain ⟨pos, -, -, batches, -, -, quadratic, steps, -, -⟩ := room sizes
  have split : (2 * D + 2) * W = D * (W + W) + 2 * W := by ring
  have few : W' ≤ 2 ^ (B * (ν.sqrt + 1)) := (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos j)).trans small
  have short : j ≤ B * (ν.sqrt + 1) :=
    (Nat.pow_le_pow_iff_right one_lt_two).1 ((Nat.le_mul_of_pos_left _ (by omega)).trans small)
  have packing : κ ≤ κ * (ν.sqrt + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have expand := Nat.add_mul κ B (ν.sqrt + 1)
  have suitable : Suitable κ c ν n j W V W' V' :=
    ⟨sizes, valid.few.trans square, by omega, by omega, few.trans (Nat.pow_le_pow_right two_pos (by omega))⟩
  refine ⟨suitable, fun const same => {
    large := by omega
    few_places := valid.few.trans power
    plans := plans _ ?_ (show κ + j ≤ _ by omega) root (Nat.lt_succ_self _) ?_
    lifts := claims.lifts (task_valid room suitable s same valid).2
    sparse := fun i => (congrArg _ (same i)).mpr (valid.sparse i) }⟩
  · exact le_trans (show W / g + 1 ≤ W' by omega) (few.trans (Nat.pow_le_pow_right two_pos (by omega)))
  · exact (Nat.mul_le_mul_left D (Nat.add_le_add batches quadratic)).trans_lt (show _ < (2 * D + 2) * W by omega)

variable {Γ : Type} [Context Γ] {n j W V W' V' : Γ → ℕ} {T : ∀ γ, Tables K claims.φ (2 ^ logOrder γ) (n γ)}
  {s : ∀ γ, System K claims.φ (logOrder γ) (n γ) (j γ + κ) (W γ) (V γ)}

set_option quotPrecheck false

/-- The inputs whose sizes are suitable. -/
local notation "Γ₁" => {γ // Suitable κ c (logOrder γ) (n γ) (j γ) (W γ) (V γ) (W' γ) (V' γ)}

/-- The same, together with lists for the fixed matrices. -/
local notation "Γ₂" => Σ x : Γ₁, Fin claims.φ.constants → KnownMatrix (logOrder x.1) (Fin (n x.1) → K)

theorem polylog_places : Polylog fun x : Γ₁ => n x.1 := ⟨2, fun x => by simpa [Slack.base] using x.2.n_le⟩

/-- The verifier spends `N ^ 1.9` on each matrix of the new system, and `N²` on each that is prescribed in full. -/
theorem checks_reduces {s' : ∀ γ, System K claims.φ (logOrder γ) (n γ) (j γ) (W' γ) (V' γ)} (hn : Accessible n)
    (hj : Accessible j) (hW : Accessible W) (hV : Accessible V) (hW' : Accessible W') (hV' : Accessible V')
    (hT : Accessible T) (hs : Accessible s) (hs' : Accessible s') :
    Checks .polylog (fun γ => W' γ * 2 ^ (j γ + 19 * logOrder γ / 10) + V' γ * 2 ^ (j γ + 2 * logOrder γ))
      fun γ => R.Reduces room (T γ) (s γ) (s' γ) := by
  have few : Polylog fun x : Γ₁ => n x.1 := polylog_places
  have double {w W a L : ℕ} (lt : (L + 3) * w < W) : w * (2 ^ a + 1) ≤ W * 2 ^ a :=
    calc _ ≤ w * (2 * 2 ^ a) := Nat.mul_le_mul_left w (by have := Nat.two_pow_pos a; omega)
      _ ≤ _ := by rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ (by rw [Nat.add_mul] at lt; omega)
  refine .andThen (by checkable) (.exists (by checkable) (.and ?_ ?_))
  · exact Checks.of_le (T' := fun x : Γ₂ => 2 ^ (j x.1.1 + 2 * logOrder x.1.1)) (by checkable) fun x =>
      (Nat.le_mul_of_pos_left _ (room x.1.2.sizes).dense_pos).trans (Nat.le_add_left ..)
  · refine (R.checks.comp (fun x : Γ₂ => ⟨⟨logOrder x.1.1, task room x.1.2 (T x.1.1) x.2 (s x.1.1)⟩, s' x.1.1⟩)
      (by checkable)).of_le fun x => ?_
    exact Nat.add_le_add (double (room x.1.2.sizes).equations) (Nat.mul_le_mul_right _ (room x.1.2.sizes).dense)

/-- The prover finds a new system or aborts, if the stage is ready. -/
theorem orAborts_reduces {F : Type} [Data F] {Hard : ℕ → ∀ n, Square n F → Prop} (decomposes : Decomposes K Hard c)
    (large : κ₀ ≤ κ) (rank : 4 ^ κ ≤ c) (hn : PolyAccessible n) (hj : PolyAccessible j) (hW : PolyAccessible W)
    (hV : PolyAccessible V) (hW' : PolyAccessible W') (hV' : PolyAccessible V') (hT : PolyAccessible T)
    (hs : PolyAccessible s) :
    OrAborts Hard fun γ => ∀ h : Suitable κ c (logOrder γ) (n γ) (j γ) (W γ) (V γ) (W' γ) (V' γ),
      (∃ const, ListsConstants (T γ) const) →
      (∀ const, ListsConstants (T γ) const → (task room h (T γ) const (s γ)).stage.Ready) →
      ValidTables claims (T γ) → (s γ).Satisfiable (T γ) →
      ∃ s' : System K claims.φ (logOrder γ) (n γ) (j γ) (W' γ) (V' γ),
        R.Reduces room (T γ) (s γ) s' ∧ s'.Satisfiable (T γ) := by
  have few : Polylog fun x : Γ₁ => n x.1 := polylog_places
  refine .assume (by checkable) (.search (by checkable) (by checkable) ?_)
  refine ((R.complete decomposes).comp (fun x : Γ₂ => ⟨logOrder x.1.1, task room x.1.2 (T x.1.1) x.2 (s x.1.1)⟩)
    (by checkable) fun _ => rfl).mono fun ⟨⟨γ, h⟩, const⟩ found same ready valid satisfiable => ?_
  obtain ⟨s', accepts, solved⟩ := found (ready const same) large rank (room h.sizes).equations h.W_le
    (room h.sizes).dense (task_valid room h (s γ) same valid) ((task_satisfiable room h (s γ) same _).2 satisfiable)
  exact ⟨s', ⟨h, const, same, accepts⟩, (task_satisfiable room h (s γ) same s').1 solved⟩

end Replacement

end RigidMatrices.Round
