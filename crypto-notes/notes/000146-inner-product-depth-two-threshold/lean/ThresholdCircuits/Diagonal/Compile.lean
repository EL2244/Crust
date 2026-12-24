import ThresholdCircuits.Diagonal.Machine
import ThresholdCircuits.Diagonal.Program

/-!
# A program is a pointer machine

Each variant of each routine becomes a branching program. Each call gets a block of its own for the cells over which the
formula sums.
-/

noncomputable section

namespace ThresholdCircuits.Program

open Finset

variable {V Own Common Src A : Type} [Fintype A] [Nonempty A] (P : Program V Own Common) {S M : ℕ}

/-- The machines that come from a program. -/
abbrev Compiled (Src A : Type) (S : ℕ) : Type :=
  Machine Src (Own ⊕ Common) A (P.Name ⊕ Option P.Name) (Option (P.Block ⊕ P.Call)) (P.Offset ⊕ Fin S)
    (Calls.Nodes P.Branch (Fintype.card P.Call)) (Calls.States P.Branch (Σ r, P.Variant r) (Fin S × Fin S) S)
    (Calls.Moves P.Branch P.Routine)

/-- The work memory of the machine holds the work memory of the program and independent cells for each call. -/
theorem ex_work (bit : A → Bool) (fair : law bit = unif Bool)
    (F : P.Call → (P.Block × P.Offset → Bool) → (Fin S → A) → ℝ) :
    ((unif (Option (P.Block ⊕ P.Call) × (P.Offset ⊕ Fin S) → A)).ex fun z =>
      ∏ c, F c (fun p => bit (z (some (.inl p.1), .inl p.2))) fun j => z (some (.inr c), .inr j)) =
    (unif (P.Block × P.Offset → Bool)).ex fun z => ∏ c, (unif (Fin S → A)).ex (F c z) := by
  have inj : Function.Injective (Sum.elim (fun p => (some (.inl p.1), .inl p.2)) fun p => (some (.inr p.1), .inr p.2) :
      P.Block × P.Offset ⊕ P.Call × Fin S → Option (P.Block ⊕ P.Call) × (P.Offset ⊕ Fin S)) := by
    rintro (⟨_, _⟩ | ⟨_, _⟩) (⟨_, _⟩ | ⟨_, _⟩) <;> simp
  refine (ex_unif_comp (law_restrict inj) fun z =>
    ∏ c, F c (fun p => bit (z (.inl p))) fun j => z (.inr (c, j))).trans ?_
  rw [ex_unif_sum, ← ex_unif_comp (law_pi_unif (K := fun _ : P.Block × P.Offset => A) fun _ => fair)]
  refine Law.ex_congr _ fun z => ?_
  rw [← ex_unif_prod, ← ex_unif_equiv (Equiv.curry P.Call (Fin S) A)]
  rfl

/-- A branching program with `degree` steps and the weights `0, ±1`, whose mean over `S` random cells is `body`. -/
structure Unrolled {ι : Type} (num : A ≃ Fin S) (degree : ℕ) (body : (ι → Bool) → ℤ) where
  /-- The value from a state, with a given number of steps to go. -/
  value : ℕ → Fin S × Fin S → (ι ⊕ Fin S → ℕ) → ℤ
  first : Fin S × Fin S
  cell : ℕ → Fin S × Fin S → Fin S × Fin S → ι ⊕ Fin S
  weight : ℕ → Fin S × Fin S → Fin S × Fin S → ℕ → ℤ
  abs_weight : ∀ t q q' a, |weight t q q' a| ≤ 1
  zero : ∀ q z, value 0 q z = 1
  step : ∀ t < degree, ∀ q z, value (t + 1) q z = ∑ q', weight t q q' (z (cell t q q')) * value t q' z
  body_eq : ∀ x, (body x : ℝ) =
    (unif (Fin S → A)).ex fun u => value degree first (Sum.elim (fun i => (x i).toNat) fun j => num (u j))

theorem nonempty_unrolled {ι : Type} {degree : ℕ} {body : (ι → Bool) → ℤ} (num : A ≃ Fin S)
    (cheap : Cheap (fun x i => Bool.toNat (x i)) S degree body) : Nonempty (Unrolled num degree body) := by
  have : Inhabited (Fin S) := ⟨num (Classical.arbitrary A)⟩
  obtain ⟨g, hg, e⟩ := cheap
  obtain ⟨F, hF, eF⟩ := hg.averaged num le_rfl (Fin S) (Fin S) (by simp) (by simp)
  obtain ⟨φ, zero, step, first, rfl⟩ := hF.unit_weights (Fin.pos default)
  have total (t q) : ∃ (cell : _ → _) (w : _ → ℕ → ℤ), (∀ q a, |w q a| ≤ 1) ∧
      (t < degree → ∀ z, φ (t + 1) q z = ∑ q', w q' (z (cell q')) * φ t q' z) := by
    by_cases ht : t < degree
    · obtain ⟨cell, w, hw, h⟩ := step t ht q
      exact ⟨cell, w, hw, fun _ => h⟩
    · exact ⟨fun _ => .inr default, 0, by simp, fun h => absurd h ht⟩
  choose cell w hw step using total
  exact ⟨φ, first, cell, w, hw, zero, fun t ht q => step t q ht, fun x => by rw [e, eF]⟩

/-- Where the machine finds the inputs of a program. -/
structure Sources (V Own Src A : Type) where
  /-- The bit that a cell holds. -/
  bit : A → Bool
  /-- The source with the input of a vertex. -/
  vertex : V → Src
  /-- The constant `b` is the bit `flag` of the source `holds b`. The common input is at `holds true`. -/
  holds : Bool → Src
  flag : Own

/-- The input `y` of the machine supplies the input `ξ, X` of the program, and the two constants. -/
structure Sources.Supply (σ : Sources V Own Src A) (y : Src → Own ⊕ Common → A) (ξ : V → Own → Bool)
    (X : Common → Bool) : Prop where
  own : ∀ v i, σ.bit (y (σ.vertex v) (.inl i)) = ξ v i
  common : ∀ j, σ.bit (y (σ.holds true) (.inr j)) = X j
  constant : ∀ b, σ.bit (y (σ.holds b) (.inl σ.flag)) = b

/-- The name under which a call finds an argument or one of its own cells, and the place within that source or block. -/
def address (flag : Own) :
    Argument P.Name Own Common P.Offset ⊕ Fin S → (P.Name ⊕ Option P.Name) × ((Own ⊕ Common) ⊕ P.Offset ⊕ Fin S)
  | .inl (.inl (name, i)) => (.inl name, .inl (.inl i))
  | .inl (.inr (.inl j)) => (.inr none, .inl (.inr j))
  | .inl (.inr (.inr (.inl name))) => (.inr (some name), .inl (.inl flag))
  | .inl (.inr (.inr (.inr (name, offset)))) => (.inl name, .inr (.inl offset))
  | .inr j => (.inr none, .inr (.inr j))

/-- The calls, in some order. -/
def call : Fin (Fintype.card P.Call) ≃ P.Call := (Fintype.equivFin P.Call).symm

/-- A sum over any variant in each call, whose terms vanish if a variant belongs to the wrong routine. -/
theorem sum_variants (b : P.Branch) (F : (Fin (Fintype.card P.Call) → Σ r, P.Variant r) → ℝ)
    (wrong : ∀ p i, (p i).1 ≠ P.routine b (P.call i) → F p = 0) :
    ∑ p, F p = ∑ variant : ∀ c, P.Variant (P.routine b c), F fun i => ⟨_, variant (P.call i)⟩ := by
  refine (Fintype.sum_of_injective (fun (variant : ∀ c, P.Variant (P.routine b c)) i => ⟨_, variant (P.call i)⟩)
    (fun v v' e => funext (P.call.surjective.forall.2 fun i => by simpa using congrFun e i)) _ F
    (fun p hp => by_contra fun ne => hp ?_) fun _ => rfl).symm
  have (c : P.Call) : ∃ v : P.Variant (P.routine b c), ⟨_, v⟩ = p (P.call.symm c) := by
    have e : (p (P.call.symm c)).1 = P.routine b c := by simpa using mt (wrong p (P.call.symm c)) ne
    rw [← e]; exact ⟨_, rfl⟩
  choose v hv using this
  exact ⟨v, funext fun i => by simpa using hv (P.call i)⟩

variable {num : A ≃ Fin S} (σ : Sources V Own Src A)

/-- The program as a sequence of calls to the branching programs `U`. -/
def calls (U : ∀ p : Σ r, P.Variant r, Unrolled num (P.degree p.1 p.2) (P.body p.1 p.2)) (small : P.Small S) :
    Calls Src (Own ⊕ Common) A (P.Name ⊕ Option P.Name) (Option (P.Block ⊕ P.Call)) (P.Offset ⊕ Fin S) P.Branch
      P.Routine (Σ r, P.Variant r) (Fin S × Fin S) (Fintype.card P.Call) S where
  wanted b i := P.routine b (P.call i)
  source b i := Sum.elim (fun name => σ.vertex (P.vertex b (P.call i) name))
    fun name => σ.holds (name.elim true (P.constant b (P.call i)))
  block b i := Sum.elim (fun name => some (.inl (P.block b (P.call i) name))) fun _ => some (.inr (P.call i))
  kind := Sigma.fst
  steps p := ⟨P.degree p.1 p.2, Nat.lt_succ_of_le (small.degree _ _)⟩
  first p := (U p).first
  cell p t q q' := P.address σ.flag ((U p).cell t q q')
  weight p t q q' a := (U p).weight t q q' (((U p).cell t q q').elim (fun _ => (σ.bit a).toNat) fun _ => num a)
  abs_weight p _ _ _ _ := (U p).abs_weight _ _ _ _

/-- **A program is a pointer machine,** which needs two further steps for each call. -/
theorem exists_machine (small : P.Small S) (fast : P.RunsIn M) (num : A ≃ Fin S) (fair : law σ.bit = unif Bool) :
    ∃ m : P.Compiled Src A S, ∀ ξ X y, σ.Supply y ξ X → ∀ time ≥ M + 2 * Fintype.card P.Call + 2,
      ((unif _).ex fun z => m.run y z time m.start.1 m.start.2) = P.value ξ X := by
  classical
  let _ : Inhabited Src := ⟨σ.holds true⟩
  let _ : Inhabited (P.Name ⊕ Option P.Name) := ⟨.inr none⟩
  let _ : Inhabited (P.Offset ⊕ Fin S) := ⟨.inr (num (Classical.arbitrary A))⟩
  have U (p : Σ r, P.Variant r) := (nonempty_unrolled num (small.cheap p.1 p.2)).some
  refine ⟨(P.calls σ U small).machine, fun ξ X y supply time enough => ?_⟩
  obtain ⟨time, rfl⟩ : ∃ t, time = t + 2 := ⟨time - 2, by omega⟩
  -- Each call runs its branching program on its arguments and its own cells.
  let cells (z : P.Block × P.Offset → Bool) (u : Fin S → A) (b : P.Branch) (c : P.Call) :=
    Sum.elim (fun i => (P.arguments ξ X z b c i).toNat) fun j => (num (u j) : ℕ)
  have run (z) := (P.calls σ U small).run_machine y z
    (fun b i p t q => (U p).value t q <|
      cells (fun p => σ.bit (z (some (.inl p.1), .inl p.2))) (fun j => z (some (.inr (P.call i)), .inr j)) b (P.call i))
    (fun _ _ p _ => (U p).zero _ _) (fun b i p t ht q => ((U p).step t ht q _).trans (sum_congr rfl fun q' _ => by
      dsimp only [calls]
      congr 2
      rcases (U p).cell t q q' with (⟨_, _⟩ | _ | _ | ⟨_, _⟩) | _ <;>
        simp [cells, arguments, resolve, address, supply.own, supply.common, supply.constant])) time
  simp only [run, Int.cast_sum, Law.ex_sum]
  refine sum_congr rfl fun b _ => (P.sum_variants b _ fun p i wrong => ?_).trans (sum_congr rfl fun variant _ => ?_)
  · refine (Law.ex_congr _ fun z => ?_).trans (Law.ex_const _ 0)
    rw [prod_eq_zero (mem_univ i) (by exact ite_eq_right wrong), ite_self, Int.cast_zero]
  -- The terms that do not fit into the time are zero anyway.
  symm
  by_cases fits : ∑ i, (((P.calls σ U small).steps ⟨_, variant (P.call i)⟩).1 + 2) ≤ time
  · have body (c : P.Call) (x) : (P.body _ (variant c) x : ℝ) = _ := (U ⟨_, variant c⟩).body_eq x
    simp only [term, body, ite_eq_left fits]
    rw [← P.ex_work σ.bit fair fun c z u =>
      (U ⟨_, variant c⟩).value (P.degree _ (variant c)) (U ⟨_, variant c⟩).first (cells z u b c)]
    refine Law.ex_congr _ fun z => ?_
    rw [Int.cast_prod, ← P.call.prod_comp]
    exact prod_congr rfl fun i _ => congrArg _ (ite_eq_left rfl).symm
  · simp only [ite_eq_right fits, Int.cast_zero, Law.ex_const]
    refine fast _ _ _ _ ?_
    rw [← P.call.sum_comp]
    simp only [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, calls] at fits
    omega

end ThresholdCircuits.Program
