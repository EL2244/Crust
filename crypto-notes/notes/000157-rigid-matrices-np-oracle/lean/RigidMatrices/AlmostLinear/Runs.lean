import RigidMatrices.AlmostLinear.Links
import RigidMatrices.AlmostLinear.Steps

/-!
# Verifying the run of a program

The prover links the results of `K` steps. The verifier unpacks the first two liftings to see that their remainders are
small, and works forward through the others with trace queries. Finally it unpacks the result.

The paper's verifier learns the norms of all the results. Ours needs only one result, and checks that a given number
divides its entries.
-/

noncomputable section

namespace RigidMatrices.AlmostLinear

open Finset Matrix

attribute [checkable] small_iff

variable {p : ℕ} [Fact p.Prime]

section

variable {ν : ℕ}

/-- The number `m` divides all entries. -/
def Divides (m : ℕ) (X : IntMatrix ν) : Prop := ∀ u v, X u v % m = 0

/-- After `K` steps, `m` divides the content of register 0. -/
def Succeeds (m : ℕ) (program : Program p ν) (E : Register → IntMatrix ν) : Prop :=
  Divides m (run program E (2 ^ logRatio ν) 0)

/-- During `K` steps, all numbers have `b` bits. -/
def StaysSmall (b : ℕ) (program : Program p ν) (E : Register → IntMatrix ν) : Prop :=
  ∀ t ≤ 2 ^ logRatio ν, ∀ r, Small b (run program E t r)

/-- The liftings `F` pass the tests, and `m` divides the result that they stand for. -/
def Certifies (a b m : ℕ) (program : Program p ν) (F : ℕ → Register → Lifting p ν) : Prop :=
  PassesTests (p ^ a) (fun t r => lifted a (F t r)) b (2 ^ logRatio ν) program ∧
    Divides m (decoded (p ^ a) (fun t r => lifted a (F t r)) (2 ^ logRatio ν) 0)

/-- A described matrix is known exactly once it is known modulo `p ^ O(ν)`. -/
theorem Agrees.eq_value {C : Square (2 ^ ν) (Fin (p ^ (ν + 2 * p + 1)))} {F : Description p ν} (h : Agrees C F.value) :
    naturals C = F.value :=
  Matrix.ext fun u v => (h u v).trans <|
    Nat.mod_eq_of_lt ((F.value_lt u v).trans_le (Nat.pow_le_pow_left (Nat.Prime.two_le Fact.out) _))

end

variable {Γ : Type} [Context Γ] {a b m : Γ → ℕ} {program : ∀ γ : Γ, Program p (logOrder γ)}
  {F : ∀ γ : Γ, ℕ → Register → Lifting p (logOrder γ)}

/-- The verifier can find each step of the program from its number. -/
abbrev Known (program : ∀ γ : Γ, Program p (logOrder γ)) : Prop := Accessible fun z : Σ _ : Γ, ℕ => program z.1 z.2

/-! ## The verifier -/

/-- The verifier can unpack two liftings, and then check anything about them that costs no more than `N²`. -/
theorem verifiable_unpacked (a : Γ → ℕ) (F : ∀ γ : Γ, Fin 2 → Lifting p (logOrder γ))
    (Q : ∀ γ : Γ, (Fin 2 → IntMatrix (logOrder γ)) → Prop)
    (hQ : Checkable (fun z : Σ γ : Γ, Fin 2 → IntMatrix (logOrder γ) => 2 * logOrder z.1) fun z => Q z.1 z.2 :=
      by checkable)
    (hF : Accessible F := by checkable) (ha : Accessible a := by checkable) (few : Polylog a := by checkable) :
    Verifiable p fun γ => Q γ fun d => lifted (a γ) (F γ d) := by
  refine .by_way_of
    (fun γ (C : Fin 2 → ℕ → Square (2 ^ logOrder γ) (Fin (p ^ (logOrder γ + 2 * p + 1)))) =>
      ∀ d (i : Fin (a γ)), Agrees (C d i) (F γ d i).value)
    (fun γ C => Q γ fun d => integers (expansion p (a γ) fun i => naturals (C d i)))
    (.all (.all verifiable_value)) (.of_checkable (by checkable))
    (fun γ => ⟨fun d i => reduced _ (F γ d i).value, fun _ _ => agrees_reduced _⟩) fun γ C unpacked => ?_
  have same d : (expansion p (a γ) fun i => naturals (C d i)) = expansion p (a γ) fun i => (F γ d i).value :=
    sum_congr rfl fun i lt => congrArg _ (unpacked d ⟨i, mem_range.1 lt⟩).eq_value
  simp only [same, lifted]

section

variable (wide : ∀ γ, logOrder γ + 2 * p + 1 ≤ b γ) (large : ∀ γ, 2 ^ (4 * (logOrder γ + b γ) + 2) ≤ p ^ a γ)
include wide large

/-- The verifier unpacks the first remainders, and tests all steps of each register in one batch. -/
theorem verifiable_passesTests (known : Known program) (hF : Accessible F) (ha : Accessible a) (few : Polylog a)
    (hb : Accessible b) (short : Polylog b) : Verifiable p fun γ =>
      PassesTests (p ^ a γ) (fun t r => lifted (a γ) (F γ t r)) (b γ) (2 ^ logRatio (logOrder γ)) (program γ) := by
  have start := verifiable_unpacked (fun z : Σ _ : Γ, Register => a z.1) (fun z d => F z.1 (0 + d) z.2)
    fun z X => ∀ d, Small (b z.1) (remainder (p ^ a z.1) (X d))
  obtain ⟨Test, tests, test_iff⟩ := exists_step_test (Γ := Σ _ : Γ, Register) (a := fun z => a z.1)
    (b := fun z => b z.1) (fun z => F z.1) (fun z t => program z.1 t z.2) (fun z => z.2) (wide ·.1) (large ·.1)
  have both : Verifiable p fun γ =>
      (∀ r (d : Fin 2), Small (b γ) (lowPart (a γ) (F γ (0 + d) r))) ∧ ∀ r t, Test ⟨γ, r⟩ t :=
    .and (.all start) (.all tests)
  refine both.congr fun γ => passesTests_iff ?_ fun r => test_iff ⟨γ, r⟩
  exact le_trans (Nat.pow_le_pow_right Nat.two_pos (by omega)) (large γ)

theorem verifiable_certifies (known : Known program := by checkable) (hF : Accessible F := by checkable)
    (ha : Accessible a := by checkable) (few : Polylog a := by checkable) (hb : Accessible b := by checkable)
    (short : Polylog b := by checkable) (hm : Accessible m := by checkable) :
    Verifiable p fun γ => Certifies (a γ) (b γ) (m γ) (program γ) (F γ) :=
  (verifiable_passesTests wide large known hF ha few hb short).and <|
    verifiable_unpacked a (fun γ d => F γ (2 ^ logRatio (logOrder γ) + d) 0)
      fun γ X => Divides (m γ) (remainder (p ^ a γ) (X 0) - carry (p ^ a γ) (X 1))

end

/-! ## The prover -/

variable (known : Known program) (wide : ∀ γ, logOrder γ + 2 * p + 1 ≤ b γ)
include known wide

/-- The oracle finds a successful run with short numbers, and the prover links the contents of each register. -/
theorem finds_certificate (large : ∀ γ, 2 ^ (b γ + 1 + 2) ≤ p ^ a γ) (ha : Accessible a) (few : Polylog a)
    (hb : Accessible b) (short : Polylog b) (hm : Accessible m) :
    OrAborts (Hard p) fun γ => (∃ E, StaysSmall (b γ) (program γ) E ∧ Succeeds (m γ) (program γ) E) →
      ∃ F, Certifies (a γ) (logOrder γ + (b γ + 1)) (m γ) (program γ) F := by
  refine .mono (.search (D := fun γ => ℕ → Register → Square (2 ^ logOrder γ) (Fin (2 * 2 ^ b γ + 1)))
    (R := fun γ S => Divides (m γ) (signed (S (2 ^ logRatio (logOrder γ)) 0)) ∧
      ∀ t < 2 ^ logRatio (logOrder γ), ∀ r, signed (S (t + 1) r) = (program γ t r).eval fun r => signed (S t r))
    (by checkable) (by checkable) ?_) fun γ proves ⟨E, small, succeeds⟩ => proves ?_
  · have finds (r : Register) := links (p := p)
      (fun z : Σ γ, ℕ → Register → Square (2 ^ logOrder γ) (Fin (2 * 2 ^ b γ + 1)) => a z.1)
      (fun z => 2 ^ logRatio (logOrder z.1) + 2) fun z t => signed (z.2 t r)
    refine (OrAborts.forall_finite finds).mono fun ⟨γ, S⟩ found ⟨result, steps⟩ => ?_
    choose F linked using found
    have decode r t (lt : t < 2 ^ logRatio (logOrder γ) + 2) :=
      (linked r ⟨t, lt⟩).decode (small_signed (S t r)) (wide γ) (large γ)
    exact ⟨fun t r => F r t, passesTests_of_run (E := fun t r => signed (S t r)) steps decode,
      (congrArg (Divides _) (decode 0 (2 ^ logRatio (logOrder γ)) (by omega)).2).mpr result⟩
  · choose S same using fun t r => (small (min t (2 ^ logRatio (logOrder γ))) (min_le_right ..) r).exists_signed
    refine ⟨S, by simpa only [same, min_self, Succeeds] using succeeds, fun t lt r => ?_⟩
    simp only [same, min_eq_left lt.le, min_eq_left (Nat.succ_le_of_lt lt), run]

/-- **Programs of `K` steps are verifiable.** Suppose that a known program can succeed only if `P` holds, and that if
`P` holds it can succeed with numbers of polylog(N) bits. Then `P` is verifiable. -/
theorem verifiable_of_program {P : Γ → Prop} (sound : ∀ γ E, Succeeds (m γ) (program γ) E → P γ)
    (complete : ∀ γ, P γ → ∃ E, StaysSmall (b γ) (program γ) E ∧ Succeeds (m γ) (program γ) E)
    (hb : Accessible b := by checkable) (short : Polylog b := by checkable) (hm : Accessible m := by checkable)
    (inNP : InNP P := by checkable) : Verifiable p P := by
  obtain ⟨a, ha, few, large⟩ : ∃ a : Γ → ℕ, Accessible a ∧ Polylog a ∧
      ∀ γ, ∀ e ≤ 4 * (logOrder γ + (logOrder γ + (b γ + 1))) + 2, 2 ^ e ≤ p ^ a γ :=
    ⟨fun γ => 4 * (logOrder γ + (logOrder γ + (b γ + 1))) + 2, by checkable, by checkable, fun _ _ le =>
      (Nat.pow_le_pow_right Nat.two_pos le).trans (Nat.pow_le_pow_left (Nat.Prime.two_le Fact.out) _)⟩
  have finds := finds_certificate known wide (fun γ => large γ _ (by omega)) ha few hb short hm
  refine .of_stronger (fun γ => ∃ F, Certifies (a γ) (logOrder γ + (b γ + 1)) (m γ) (program γ) F)
    (.guess (verifiable_certifies (fun z => (wide z.1).trans (by omega)) fun z => large z.1 _ le_rfl)) ?_
    (finds.mono fun γ finds => finds ∘ complete γ) inNP
  intro γ ⟨F, passes, result⟩
  rw [← passes.run_eq (large γ _ (by omega))] at result
  exact sound γ _ result

end RigidMatrices.AlmostLinear
