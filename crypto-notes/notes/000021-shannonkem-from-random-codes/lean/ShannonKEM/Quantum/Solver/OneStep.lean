import ShannonKEM.Quantum.Solver.Budget
import ShannonKEM.Quantum.Solver.OneScale
import ShannonKEM.Quantum.Solver.SolverCircuit
import ShannonKEM.Quantum.Solver.TrialCircuit
/-!
# One hybrid step, from a longer code

Suppose that a syndrome in place of a uniform vector often moved the test by well over `τ`. Then the
solver would find the errors after about `0.35 K / π` runs, where `K ≈ 1 / τ²` runs show such a change and
`π` is the probability of a good selection. The solver is a circuit. So if `N` runs do not suffice, the
changes beyond `τ` must be small on average.
-/
noncomputable section
namespace ShannonKEM.KEM.Solver
open Sum

/-- The problem `p` suits a test that reads `k + ℓ` rows and at most `columns` columns, and families of
at most `most` error vectors. It has `c` spare rows. -/
structure Fits (p : SD) (k ℓ c columns most : ℕ) : Prop where
  rows : k + (ℓ + c) = p.r
  sizes : c ≤ 400 ∧ p.r < 2 ^ 18 ∧ 2 ^ 17 ≤ p.n ∧ p.n + 1 < 2 ^ 19 ∧
    k + columns ≤ p.n ∧ 0 < k ∧ p.t ≤ p.n
  /-- A selection seldom contains all the errors. -/
  rare : (k + columns).choose p.t * 2 ^ 8 ≤ p.n.choose p.t
  /-- A good one is so rare that testing every column adds little to the cost. -/
  rarer : p.n * most * 2 ^ 12 ≤ p.n.choose p.t

/-- The squared size of a step, times the number of error vectors in the family. The first term comes from
the limit of `N` runs, and the second from the limited accuracy of `c` spare rows. -/
def stepSize (p : SD) (k ℓ c columns most batch : ℕ) (N : ℝ) : ℝ :=
  let complete : ℝ := (k + columns).choose p.t
  (353 / 1000 * p.n.choose p.t + 7 / 2 * complete + 280 * (p.n * most)) *
      (513 / 512 + 1 / (64 * batch)) / N +
    (2 ^ 22 * p.n.choose p.t + 2 ^ 44 * complete) * (1 / 2 ^ c + k / 2 ^ (ℓ + c))

variable {α β B Λ : Type} [Fintype α] [Fintype β] [Fintype Λ] {p : SD} {c columns most batch : ℕ}
  {test : Bits B → ℝ} {N : ℝ} {place : B → Λ × (α ⊕ β)}

/-- The test reads the entries `place b` of a matrix with the columns `Λ`. The problem stays hard
given `N` runs that recombine the rows, in blocks that leave room for `c` spare rows. -/
def StaysHard (p : SD) (test : Bits B → ℝ) (place : B → Λ × (α ⊕ β)) (c batch : ℕ) (N : ℝ) : Prop :=
  ∃ (w width : ℕ) (_ : NeZero width) (position : α ⊕ β → ℕ), Function.Injective position ∧
    (∀ i, position i / width < min w 256) ∧ (0 < w ∧ c ≤ w ∧ w ≤ 2 ^ 10) ∧
    p.IsHardInBatches (mixed (fun b => cellOf width (place b).1 (position (place b).2)) w test) batch N

variable (mem : ∀ x, 0 ≤ test x ∧ test x ≤ 1) (hard : StaysHard p test place c batch N)
  (fits : Fits p (Fintype.card α) (Fintype.card β) c columns most) (outputs : Fintype.card Λ ≤ 2 ^ 19)
  {J : Type} [Fintype J] (narrow : Fintype.card J ≤ columns)
  {V : (Option J → Bits (α ⊕ β)) → Λ → Bits (α ⊕ β)} (affine : ∀ l, Affine (V · l))
  {ψ : (Option J → Bits (α ⊕ β)) → ℝ} (negate : Bool)
  (hψ : ∀ M, ψ M = if negate then 1 - test (fun b => V M (place b).1 (place b).2)
    else test fun b => V M (place b).1 (place b).2)
include mem hard fits outputs narrow affine hψ

/-- A plan that stays within `N` runs fails for some errors. -/
theorem solver_fails (T : Plan) (μ : Law (α ⊕ J ↪ Fin p.n)) (σ : α ⊕ J ↪ Fin p.n)
    (size : T.batch = batch) (batch0 : 0 < batch) (below : T.Below (2 ^ 400))
    (cheap : T.runs p.n * (513 / 512 + 1 / (64 * batch) : ℝ) ≤ N) :
    ∃ mixer : Mixer (Fin c) (α ⊕ β), ¬ ∀ e : Sparse (Fin p.n) p.t,
      1 / 2 ≤ (unif ((Fin p.n → Bits (α ⊕ β ⊕ Fin c)) × Bits (α ⊕ β ⊕ Fin c))).ex fun ω =>
        T.outputs μ σ (fun σ => rate (gauss α _) mixer ψ σ ω.1 (combine e.1 ω.1))
          (fun σ j => rate (gauss α _) mixer ψ σ (Function.update ω.1 j ω.2) (combine e.1 ω.1))
          (e.1 · = 1) := by
  subst size
  obtain ⟨w, width, _, position, distinct, blocks, spare, hard⟩ := hard
  have sizes := fits.sizes
  have rows := fits.rows
  have count : Fintype.card (α ⊕ β ⊕ Fin c) = p.r := by simpa using rows
  obtain ⟨row⟩ : Nonempty (α ⊕ β ⊕ Fin c ≃ Fin p.r) :=
    ⟨Fintype.equivOfCardEq (by rw [count, Fintype.card_fin])⟩
  obtain ⟨mixer, input, computes, recombines⟩ := exists_mixed_input (γ := Fin c) place distinct blocks
    (by rwa [Fintype.card_fin]) affine (by rw [Fintype.card_option]; omega)
    (by rw [Fintype.card_sum]; omega) outputs
  refine ⟨mixer, fun succeeds => ?_⟩
  replace recombines := recombines test
  obtain ⟨run, range, same⟩ : ∃ run : Bits _ → ℝ, (∀ x, 0 ≤ run x ∧ run x ≤ 1) ∧
      mixed (fun b => cellOf width (place b).1 (position (place b).2)) w test = run :=
    ⟨mixed _ w test, fun _ => ex_mem _ fun _ => mem _, rfl⟩
  rw [same] at hard recombines
  -- The trials are circuits in the machine's wires, so the whole solver is a circuit.
  obtain ⟨L, short, room⟩ : ∃ L ≤ 1000, 2 ^ 400 + 2 ^ 400 * 2 ^ 400 + 2 ^ 400 < 2 ^ L :=
    ⟨801, by decide +kernel⟩
  let X := Machine (α ⊕ β ⊕ Fin c) (Fin p.n) (α ⊕ J) T.walk.up L
  have tosses {H : X → Fin p.n → Bits (α ⊕ β ⊕ Fin c)}
      (hH : ∀ j i, Has (vec Machine.wires) fun x : X => H x j i) :
      Tosses run Machine.wires fun x : X => rate (gauss α _) mixer ψ x.selection (H x) x.s := by
    refine ⟨_, negate, Cost.le ((computes_reduced (σ := fun x : X => x.selection) (s := Machine.s)
      (fun b j => wire Machine.wires (inr (inr (inl (b, j))))) hH
      (fun i => wire Machine.wires (inr (inl i))) (by rw [Fintype.card_fin]; omega)
      (by rw [Fintype.card_sum, Fintype.card_option]; omega) (by omega)).trans (computes _ _))
      (by omega), fun x => ?_⟩
    cases negate <;> simp [recombines, rate, hψ, Law.ex_sub, Law.ex_const] <;> rfl
  have solver := Achieves.coins (unif (Bits (α ⊕ β ⊕ Fin c))) fun fresh =>
    achieves_solver (T := T) (L := L) (rate := fun σ : α ⊕ J ↪ Fin p.n => rate (gauss α _) mixer ψ σ)
      (resampled := fun σ H s j => rate (gauss α _) mixer ψ σ (Function.update H j fresh) s)
      (a := (id : Bits p.Instance → _)) (H := fun x j i => x (inl (row i, j)))
      (s := fun x i => x (inr (row i))) range short
      (by
        have := Nat.mul_le_mul (show p.n ≤ 2 ^ 19 by omega) (show p.r ≤ 2 ^ 18 by omega)
        have := Nat.mul_le_mul (show Fintype.card α + Fintype.card J ≤ 2 ^ 19 by omega)
          (show p.n ≤ 2 ^ 19 by omega)
        simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit, rows]
        omega) below room
      (tosses (H := Machine.H) fun j i => wire Machine.wires (inl (j, i)))
      (fun j => tosses (H := fun x => Function.update x.H j fresh) fun j' i => by
        by_cases h : j' = j
        · simpa only [h, Function.update_self] using Has.const (fresh i)
        · simp only [Function.update_of_ne h]
          exact wire Machine.wires (inl (j', i)))
      (fun j i => wire id (inl (row i, j))) (fun i => wire id (inr (row i))) μ σ
  obtain ⟨e⟩ : Nonempty (Sparse (Fin p.n) p.t) :=
    Fintype.card_pos_iff.1 (by rw [card_sparse, Fintype.card_fin]; exact Nat.choose_pos (by omega))
  have nonempty : p.errors.Nonempty := ⟨e.1, by simpa [SD.errors, hammingNorm_eq_card_ones] using e.2⟩
  obtain ⟨C, cost, good⟩ := solver.circuit (inr ⟨0, by omega⟩)
    ((unifOn p.errors nonempty).prod (unif (Table (Fin p.r) (Fin p.n))))
    (fun ω => (fun (i, j) => ω.2 i j) ⧺ fun i => ω.2 i ⬝ᵥ ω.1) Prod.fst
  rw [Fintype.card_fin] at cost
  refine (hard C (((Nat.cast_le.2 cost).trans (T.cost_le batch0 p.n)).trans (by gcongr))).not_ge ?_
  rw [Law.ex_prod, Law.ex_prod] at good
  refine le_trans (Law.const_le_ex_support _ fun e he => ?_) (good.trans_eq (ex_unifOn ..))
  rw [support_unifOn] at he
  refine (succeeds ⟨e, by simpa [SD.errors, hammingNorm_eq_card_ones] using he⟩).trans_eq <| (ex_unif_pair _).trans <|
    (ex_of_inverse (fun (H : Table (Fin p.r) (Fin p.n)) j i => H (row i) j)
      (fun H i j => H j (row.symm i)) (by simp) (by simp) _).trans ((unif _).ex_congr fun H => ?_)
  dsimp only
  rw [funext (combine_apply e fun j i => H (row i) j)]
  rfl

/-- **The bound for one step, from one size of batch.** The syndromes of the family `Φ` raise the rate `a`
only a little. A fall is a rise of the negated test. -/
theorem rises_little {Φ : Type} [Fintype Φ] [Nonempty Φ] {f : Φ → Sparse (α ⊕ J) p.t}
    (hf : Function.Injective f) (few : Fintype.card Φ ≤ most) (N0 : 0 < N) (batch0 : 0 < batch)
    {a u : ℝ} (ha : (unif _).ex ψ = a)
    (size : stepSize p (Fintype.card α) (Fintype.card β) c columns most batch N ≤ Fintype.card Φ * u) :
    RisesLittle u batch a (unif Φ) fun φ => syndromeRate ψ (f φ).1 := by
  intro τ x η waste τ0 visible η0 waste0 trade
  have sizes := fits.sizes
  have ψmem M : 0 ≤ ψ M ∧ ψ M ≤ 1 := by
    have := mem fun b => V M (place b).1 (place b).2
    rw [hψ]; split_ifs <;> constructor <;> linarith [this.1, this.2]
  obtain ⟨a0, a1⟩ : 0 ≤ a ∧ a ≤ 1 := ha ▸ ex_mem _ ψmem
  have all : (0 : ℝ) < p.n.choose p.t := Nat.cast_pos.2 (Nat.choose_pos (by omega))
  have selected : Fintype.card (α ⊕ J) ≤ Fintype.card (Fin p.n) := by
    rw [Fintype.card_sum, Fintype.card_fin]; omega
  have good : (p.n * (Fintype.card Φ / p.n.choose p.t) : ℝ) ≤ p.n * most / p.n.choose p.t := by
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (Nat.cast_le.2 few) all.le)
      p.n.cast_nonneg
  obtain ⟨overhead, overhead0, h⟩ : ∃ o : ℝ, 0 < o ∧ 513 / 512 + 1 / (64 * batch : ℝ) = o :=
    ⟨_, by positivity, rfl⟩
  refine not_lt.1 fun reacts => ?_
  obtain ⟨T, μ, size, below, cheap, succeeds⟩ := exists_solver (ν := Fin p.n) (ideal := syndromeRate ψ)
    (π := Fintype.card Φ / p.n.choose p.t) (πc := (Fintype.card α + columns).choose p.t / p.n.choose p.t)
    (ε := 1 / 2 ^ c) (fail := Fintype.card α / 2 ^ (Fintype.card β + c)) (N := N / overhead)
    hf (fun _ => ex_mem _ fun _ => ψmem _) a0 a1 selected (by rw [Fintype.card_fin]; omega)
    (by rw [Fintype.card_fin])
    (by
      rw [Fintype.card_fin]
      refine good.trans ((div_le_div_iff₀ all (by positivity)).2 ?_)
      rw [one_mul]
      exact_mod_cast fits.rarer)
    (by
      rw [Fintype.card_fin, Fintype.card_sum]
      exact div_le_div_of_nonneg_right (Nat.cast_le.2 (Nat.choose_le_choose p.t (by omega))) all.le)
    (by rw [div_le_div_iff₀ all (by positivity), one_mul]; exact_mod_cast fits.rare)
    ((pow_le_pow_of_le_one (by norm_num) (by norm_num) sizes.1).trans_eq (one_div_pow ..))
    (div_nonneg (Nat.cast_nonneg _) (by positivity)) (by positivity)
    (by
      rw [Fintype.card_fin, div_mul_eq_mul_div _ _ u]
      refine le_trans (add_le_add (div_le_div_of_nonneg_right
        (add_le_add le_rfl (mul_le_mul_of_nonneg_left good (by norm_num))) (by positivity)) le_rfl)
        (le_of_eq_of_le ?_ (div_le_div_of_nonneg_right size all.le))
      simp only [stepSize, h]
      field_simp)
    τ0 visible batch0 η0 waste0 trade reacts
  obtain ⟨σ⟩ := Function.Embedding.nonempty_of_card_le selected
  rw [Fintype.card_fin, le_div_iff₀ overhead0, ← h] at cheap
  obtain ⟨mixer, fails⟩ :=
    solver_fails mem hard fits outputs narrow affine negate hψ T μ σ size batch0 below cheap
  refine fails fun e => ?_
  have accurate := accurate_rates (gauss α (β ⊕ Fin c)) mixer ψmem e.1
  rw [ha, show (gauss α (β ⊕ Fin c)).fail = Fintype.card α / 2 ^ Fintype.card (β ⊕ Fin c) from rfl,
    Fintype.card_sum, Fintype.card_fin] at accurate
  exact succeeds e accurate σ

end ShannonKEM.KEM.Solver
