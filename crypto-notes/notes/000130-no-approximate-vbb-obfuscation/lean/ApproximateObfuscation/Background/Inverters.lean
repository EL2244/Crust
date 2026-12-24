import ApproximateObfuscation.Background.Attackers

/-!
# One-wayness, with and without advice

The assumption speaks of machines in its uniform version, and of circuits in the other. Here both are put in one form, which
speaks of a machine that starts from the code `e n`.
-/

noncomputable section

namespace ApproximateObfuscation

open Complexity Cryptography Shared Filter

section OneLength
variable {X Y : Type} [Finite X] [Nonempty X] (f : X → Y)

/-- The probability that `A` inverts `f`. -/
def inversionRate (A : Y → Law X) : ℝ := (unif X).ex fun x => (A (f x)).pr (f · = f x)

theorem inversionRate_nonneg (A : Y → Law X) : 0 ≤ inversionRate f A := Law.ex_nonneg _ _ fun _ => Law.pr_nonneg _ _

theorem inversionRate_bind {Z : Type} (ζ : Law Z) (A : Z → Y → Law X) :
    (inversionRate f fun y => ζ.bind fun z => A z y) = ζ.ex fun z => inversionRate f (A z) := (unif X).ex_comm ζ _

end OneLength

variable {𝒜 : Attackers} {e : ℕ → Tree} {X Y : ℕ → Type} [∀ n, Coded (X n)] [∀ n, Finite (X n)] [∀ n, Nonempty (X n)]
  [∀ n, Coded (Y n)]

/-- No attacker finds a preimage of `f n x`. -/
def Attackers.CannotInvert (𝒜 : Attackers) (f : ∀ n, X n → Y n) : Prop :=
  ∀ e, 𝒜.Knows e → ∀ A : ∀ n, Y n → Law (X n), (PSample (ext e Y) fun p => A p.1 p.2) →
    Negligible fun n => inversionRate (f n) (A n)

/-- Polynomially many inverters, all run by one machine, together have negligible success. -/
theorem Attackers.CannotInvert.sum {f : ∀ n, X n → Y n} (hard : 𝒜.CannotInvert f) (he : 𝒜.Knows e) {ι : ℕ → Type}
    [∀ n, Coded (ι n)] [∀ n, Fintype (ι n)] (hι : Listed e ι) [∀ n, Zero (X n)] (zero : PTime e fun n => (0 : X n))
    (A : ∀ n, ι n → Y n → Law (X n)) (hA : PSample (ext (ext e ι) fun p => Y p.1) fun p => A p.1.1 p.1.2 p.2) :
    Negligible fun n => ∑ j, inversionRate (f n) (A n j) := by
  obtain ⟨pick, N, hpick, hN, eq⟩ := exists_picker hι
  have one := hard e he (fun n y => (pick n).bind fun o => (Law.pi fun j => A n j y).map fun x => o.elim 0 x) (by ptime)
  refine (one.poly_mul (he.polyBounded hN)).of_le (.of_forall fun n => ?_)
  rw [abs_of_nonneg (Finset.sum_nonneg fun _ _ => inversionRate_nonneg _ _), eq, inversionRate_bind]
  refine mul_le_mul_of_nonneg_left (Law.ex_mono _ ?_) (Nat.cast_nonneg _)
  rintro (_ | j)
  · exact inversionRate_nonneg _ _
  · exact Law.ex_mono _ fun x => (Law.pr_pi_apply (fun j => A n j (f n x)) j (f n · = f n x)).ge

/-- A circuit can do what a machine with advice does, with the best coins wired in. -/
theorem cannotInvert_of_circuits {m : ℕ → ℕ} {f : ∀ n, Str n → Str (m n)} (hm : PTime enc m)
    (h : Polynomially fun n => OneWay (f n)) : 𝒜.CannotInvert f := fun e he A hA => by
  have hn := he.parameter
  have hm := he.ptime hm
  obtain ⟨r, g, hr, hg, eq⟩ := hA.common (Z := fun n _ => Str n) (by ptime)
  obtain ⟨s, hs, circ⟩ := PTime.hasCirc (e := e) (f := fun n (p : Str (m n) × Str (r n)) => g n p.1 p.2)
    (by ptime) (by ptime) (by ptime)
  refine negligible_iff.2 (h.of_reduces (.linear (by monotonic) (monotonic_le _) (.const 0) (he.polyBounded hs) (.const 1)
    (.of_forall fun n S ε _ secure => ?_)))
  rw [abs_of_nonneg (inversionRate_nonneg _ _), Nat.cast_one, one_mul]
  simp only [inversionRate, eq]
  refine le_trans (Law.ex_comm (unif (Str n)) (unif (Str (r n))) _).le (Law.ex_le_const _ fun ρ => ?_)
  exact secure (fun y => g n y ρ)
    (((circ n).comp_proj (f := fun y => (y, ρ)) (by fun_prop)).mono (Nat.le_add_left ..))

/-- The assumption, in the one form for both kinds of attacker. -/
theorem OneWayFunctionsExist.cannotInvert (h : OneWayFunctionsExist 𝒜) :
    ∃ (m : ℕ → ℕ) (f : ∀ n, Str n → Str (m n)), PTime enc m ∧ Efficient f ∧ 𝒜.CannotInvert f := by
  obtain ⟨m, f, hf, hard⟩ := h
  have hm : PTime enc m := hf.length (x := fun _ _ => 0) (by ptime)
  refine ⟨m, f, hm, hf, ?_⟩
  cases 𝒜
  · exact fun e he A hA => hard A (ppt_iff.2 (hA.pull (fun p : Σ n, Str (m n) => p)
      (PTree.ext_map (φ := fun n => n) (he.noAdvice rfl) fun n => Str (m n))))
  · exact cannotInvert_of_circuits hm hard

end ApproximateObfuscation
