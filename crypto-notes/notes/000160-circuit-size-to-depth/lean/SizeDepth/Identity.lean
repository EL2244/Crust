import SizeDepth.Identity.Step
import SizeDepth.Identity.TensorPower

/-!
# The identity

Taking the step of `Identity/Step.lean` for every block, from the last to the first, leaves a polynomial in the first
contents of the registers alone. Read forwards, that polynomial is a procedure which runs in the tensor power of the field
and uses the errors of each phase as the guesses of the next. The result is `Blocks.value_eq_sum`, the paper's equation (out).
-/

noncomputable section

namespace SizeDepth.Blocks

open Complexity Finset MvPolynomial
open scoped TensorProduct

variable {W u m K h : ℕ} [NeZero u] (B : Blocks W u m) {P : Packing u}

/-- **The procedure** (equation (7.1)) with the scalars `c` and the first contents `τ` of the `K` registers. Here `r v` is the
content that block `v` finds in its register, and `y v` is the guess that it reads from it. The update divides the error by
the scalar and leaves it for block `v + K`. So no block waits for another block of its own phase. -/
structure IsRun (c : Fin h → P.Fˣ) (τ : Fin K → Fin W → P.F) (r : ℕ → Fin W → Fin (2 * u) → ⨂[F2]^h P.F)
    (y : ℕ × Fin W × Fin u → ⨂[F2]^h P.F) : Prop where
  start : ∀ (v : Fin K) j q, r v j q = algebraMap F2 _ (P.bit q (τ v j))
  read : ∀ (v : Fin h) j i, y (v, j, i) = ∑ q, P.factor v (P.unpack i (P.β q)) * r v j q
  update : ∀ (v : Fin h) j p,
    r (v + K) j p = ∑ q, P.bit p (P.β q / c v) • (r v j q + ∑ i, P.bit q (P.e i) • aeval y (B.poly v j i))

variable (K h) in
/-- `Ψ_h`: the output, times the test that all registers are zero after the last block. -/
def final (out : ℕ × Fin W × Fin u) : MvPolynomial (Var W u) F2 :=
  X (.block out) * ∏ κ : Fin K, ∏ j, ∏ q, (1 + X (.register (h + κ) j q))

variable (K) in
/-- Removing the blocks `v - 1, …, 0`, in this order. -/
def eliminateAll : (v : ℕ) → (Fin v → P.Fˣ) → MvPolynomial (Var W u) F2 → MvPolynomial (Var W u) F2
  | 0, _, Ψ => Ψ
  | v + 1, c, Ψ => eliminateAll v (Fin.init c) (B.eliminate P K v (c (.last v)) Ψ)

variable [NeZero K] {out : ℕ × Fin W × Fin u}

/-- Before any block is removed, the test leaves only the term in which the registers are zero. -/
theorem sum_final : ∑ τ : Fin K → Fin W → P.F, eval (B.point τ) (final K h out) = B.value out := by
  have onto : (fun κ : Fin K => Fin.ofNat K (h + κ)).Surjective := Finite.injective_iff_surjective.1 fun κ κ' eq =>
    le_antisymm (not_lt.1 fun lt => register_ne (by omega) (by omega) eq)
      (not_lt.1 fun lt => register_ne (by omega) (by omega) eq.symm)
  simp only [final, map_mul, map_prod, map_add, map_one, eval_X, point]
  refine (Fintype.sum_eq_single 0 fun τ ne => ?_).trans (by simp)
  obtain ⟨κ, j, q, bit⟩ : ∃ κ j q, P.bit q (τ κ j) ≠ 0 := by simpa [_root_.funext_iff, P.eq_zero_iff] using ne
  obtain ⟨κ, rfl⟩ := onto κ
  refine mul_eq_zero_of_right _ (prod_eq_zero (mem_univ κ) (prod_eq_zero (mem_univ j) (prod_eq_zero (mem_univ q) ?_)))
  rw [F2.eq_one_of_ne_zero bit]
  rfl

variable [NeZero m]

omit [NeZero u] in
/-- Lemma 6.8: the degree is multiplied by `m` only once for each of the `H` phases. -/
theorem degree_final {H : ℕ} (lt : out.1 < H * K) :
    DegreeLE (Var.known K (H * K)) (Var.weight m K) ((1 + K * W * (2 * u)) * m ^ H) (final K (H * K) out) := by
  have light {v} (lt : v < H * K + K) : m ^ (v / K) ≤ m ^ H :=
    Nat.pow_le_pow_right (NeZero.pos m) (Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul (by grind)))
  have var {V : Var W u} (known : V ∈ Var.known K (H * K)) (le : V.weight m K ≤ m ^ H) :
      DegreeLE (Var.known K (H * K)) (Var.weight m K) (m ^ H) (X V : MvPolynomial _ F2) := .var known le
  refine ((var (V := .block out) lt (light (lt.trans_le (Nat.le_add_right ..)))).mul <|
    .prod fun κ : Fin K => .prod fun j => .prod fun q =>
      .add .one (var (V := .register (H * K + κ) j q) (by simp) (light (Nat.add_lt_add_left κ.2 _)))).mono (le_of_eq ?_)
  simp only [Fintype.card_fin]
  ring

/-- Lemma 6.9: each block that is removed costs a sum over one scalar. -/
theorem sum_eliminateAll {v : ℕ} {Ψ : MvPolynomial (Var W u) F2} (deg : DegreeLE (Var.known K v) (Var.weight m K) (2 ^ u) Ψ) :
    ∑ τ : Fin K → Fin W → P.F, eval (B.point τ) Ψ =
      ∑ c : Fin v → P.Fˣ, ∑ τ : Fin K → Fin W → P.F, eval (B.point τ) (B.eliminateAll K v c Ψ) := by
  induction v generalizing Ψ with
  | zero => simp [eliminateAll]
  | succ v ih =>
    rw [B.sum_eliminate deg, ← (Fin.snocEquiv fun _ => P.Fˣ).sum_comp, Fintype.sum_prod_type]
    refine sum_congr rfl fun c _ => ?_
    simpa [eliminateAll, Fin.snocEquiv] using ih (B.degree_eliminate c deg)

namespace IsRun

variable {B} {c : Fin h → P.Fˣ} {τ : Fin K → Fin W → P.F} {r : ℕ → Fin W → Fin (2 * u) → ⨂[F2]^h P.F}
  {y : ℕ × Fin W × Fin u → ⨂[F2]^h P.F} (run : B.IsRun c τ r y)

include run

omit [NeZero m] in
/-- What is known when block `v` begins involves only the tensor factors of earlier blocks. -/
theorem mem_avoiding {v : ℕ} {w : Fin h} (le : v ≤ w) : ∀ V ∈ Var.known K v, V.casesOn y r ∈ P.avoiding w := by
  induction v with
  | zero =>
    rintro (n | ⟨v, j, q⟩) known
    · exact nomatch known
    · show r v j q ∈ _
      rw [run.start ⟨v, by simpa using known⟩]
      exact Subalgebra.algebraMap_mem _ _
  | succ v ih =>
    replace ih := ih (by omega)
    have own (j q) : r v j q ∈ P.avoiding w := ih (.register v j q) (by simpa using NeZero.pos K)
    have poly (j i) : aeval y (B.poly v j i) ∈ P.avoiding w := (B.degree v j i).aeval_mem fun n lt => ih (.block n) lt
    intro V known
    by_cases old : V ∈ Var.known K v
    · exact ih V old
    rcases V with ⟨v', j, i⟩ | ⟨v', j, p⟩
    · obtain rfl : v' = v := by simp at known old; omega
      show y _ ∈ _
      rw [run.read ⟨v', by omega⟩]
      exact sum_mem fun q _ => mul_mem (P.factor_mem_avoiding (Fin.ne_of_gt le) _) (own j q)
    · obtain rfl : v' = v + K := by simp at known old; omega
      show r _ _ _ ∈ _
      rw [run.update ⟨v, by omega⟩]
      exact sum_mem fun q _ => Subalgebra.smul_mem _ (add_mem (own j q) (sum_mem fun i _ => Subalgebra.smul_mem _ (poly j i) _)) _

/-- Lemma 7.2: the procedure evaluates the polynomial forwards, with all the projections put off to the end. -/
theorem eval_eliminateAll {v D : ℕ} (le : v ≤ h) {Ψ : MvPolynomial (Var W u) F2}
    (deg : DegreeLE (Var.known K v) (Var.weight m K) D Ψ) :
    eval (B.point τ) (B.eliminateAll K v (c ∘ Fin.castLE le) Ψ) = P.coord 0 (aeval (fun V => V.casesOn y r) Ψ : ⨂[F2]^h P.F) := by
  induction v generalizing Ψ with
  | zero =>
    rw [deg.aeval_congr (a' := fun V => Algebra.ofId F2 _ (B.point τ V)), ← comp_aeval_apply]
    · exact (P.coord_algebraMap _).symm
    · rintro (n | ⟨v, j, q⟩) known
      · exact nomatch known
      · have first : v < K := by simpa using known
        exact (run.start ⟨v, first⟩ j q).trans (by simp [point, Fin.ofNat, Nat.mod_eq_of_lt first])
  | succ v ih =>
    exact (ih (by omega) (B.degree_eliminate (c ⟨v, le⟩) deg)).trans <|
      B.apply_aeval_eliminate _ deg (P.factor ⟨v, le⟩) (P.coord 0) (P.avoiding ⟨v, le⟩).toSubmonoid
        (fun z _ => P.coord_factor_mul z) (run.mem_avoiding le_rfl) (run.read ⟨v, le⟩) (run.update ⟨v, le⟩) fun _ _ _ => rfl

end IsRun

/-- **The identity** (equation (out) of Lemma 7.3). Run the procedure through `H` phases, and multiply the guess for the output
by the test that the registers end at zero. Summed over all scalars and all first contents of the registers, the errors
cancel and the true output remains. The field has to be large enough for a degree that grows once in each phase. -/
theorem value_eq_sum {H : ℕ} (lt : out.1 < H * K) (large : (1 + K * W * (2 * u)) * m ^ H ≤ 2 ^ u)
    {r : (Fin (H * K) → P.Fˣ) → (Fin K → Fin W → P.F) → ℕ → Fin W → Fin (2 * u) → ⨂[F2]^(H * K) P.F}
    {y : (Fin (H * K) → P.Fˣ) → (Fin K → Fin W → P.F) → ℕ × Fin W × Fin u → ⨂[F2]^(H * K) P.F}
    (run : ∀ c τ, B.IsRun c τ (r c τ) (y c τ)) :
    B.value out = ∑ c, ∑ τ, P.coord 0 (y c τ out * ∏ κ : Fin K, ∏ j, ∏ q, (1 + r c τ (H * K + κ) j q)) := by
  have deg := (degree_final lt).mono large
  rw [← B.sum_final (P := P) (K := K) (h := H * K), B.sum_eliminateAll deg]
  refine sum_congr rfl fun c _ => sum_congr rfl fun τ _ => ((run c τ).eval_eliminateAll le_rfl deg).trans ?_
  simp only [final, map_mul, map_prod, map_add, map_one, aeval_X]

end SizeDepth.Blocks
