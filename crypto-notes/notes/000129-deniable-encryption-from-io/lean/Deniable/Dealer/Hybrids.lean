import Shared.Probability.LeftoverHash
import Shared.Probability.RandomLinear
import Deniable.Dealer.Programs

/-!
# Real randomness looks like an explanation (Appendix A)

The proof looks at real randomness `ρ` and an explanation `η` of its output together. Five steps lead from there to an experiment
in which `ρ` and `η` play the same part.
-/

set_option synthInstance.maxSize 2000

noncomputable section
namespace Deniable.Explain
open Complexity Cryptography Filter
open scoped Matrix

/-- A uniform value stays uniform when a constant is added. -/
theorem unif_bind_add {Ω α : Type} [Finite Ω] [AddCommGroup Ω] (c : Ω) (f : Ω → Law α) :
    (unif Ω >>= fun y => f (y + c)) = unif Ω >>= f := congrArg (·.bind f) (law_add_right c)

/-- The leftover hash lemma, for any function plus a random linear map. -/
theorem close_hash {a M n : ℕ} (long : a + 2 * n ≤ M) (g : Str M → Str a) :
    Close (1 / 2 ^ n) ((unif (Matrix (Fin a) (Fin M) F2)).bind fun U => law fun ρ => (U, g ρ + U *ᵥ ρ))
      ((unif _).prod (unif _)) := by
  have universal : (law fun (U : Matrix (Fin a) (Fin M) F2) ρ => g ρ + U *ᵥ ρ).IsUniversalHash :=
    isUniversalHash_of_law_sub fun x y ne => by
      refine .trans (law_congr fun U => ?_) ((law_comp (law_mulVec (sub_ne_zero.2 ne)) _).trans (law_add_left (g x - g y)))
      rw [Matrix.mulVec_sub, add_sub_add_comm]
  refine (leftover_hash universal (Law.collision_le _ fun ρ => (mass_unif ρ).le)).mono
    ((half_le_self (Real.sqrt_nonneg _)).trans ((Real.sqrt_le_sqrt ?_).trans (Real.sqrt_sq (by positivity)).le))
  have : (2 : ℝ) ^ a * (2 ^ n) ^ 2 ≤ 2 ^ M := by
    rw [← pow_mul', ← pow_add]
    exact pow_le_pow_right₀ one_le_two long
  rw [div_pow, one_pow, mul_one_div, div_le_div_iff₀ (Nat.cast_pos.2 Fintype.card_pos) (by positivity)]
  simpa using this

namespace Programs
variable (P : Programs) (v : ∀ n, Str (P.input n))

abbrev CRS (n : ℕ) : Type := Str (P.sizeX n) × Str (P.sizeZ n)

/-- The two programs, real randomness `ρ`, an explanation `η`, and the output `o` for both. -/
def view {n : ℕ} (U : P.Hash n) (κ₁ : P.K₁.Key n) (κ₂ : P.K₂.Key n) (κ₃ : P.K₃.Key n)
    (wired : Option (P.Payload n × P.Randomness n × P.Randomness n)) (ρ η : P.Randomness n) (o : Str (P.output n)) :
    Law (P.CRS n × P.Randomness n × P.Randomness n × Str (P.output n)) := do
  let X ← P.X.obfuscate (κ₂, κ₃)
  let Z ← P.Z.obfuscate (U, κ₁, κ₂, κ₃, wired)
  pure ((X, Z), ρ, η, o)

@[ptime] theorem view_time {α : Type} {e : α → Tree} {n : α → ℕ} {U : ∀ a, P.Hash (n a)} {κ₁ : ∀ a, P.K₁.Key (n a)}
    {κ₂ : ∀ a, P.K₂.Key (n a)} {κ₃ : ∀ a, P.K₃.Key (n a)} {ρ η : ∀ a, P.Randomness (n a)} {o : ∀ a, Str (P.output (n a))}
    {w : ∀ a, Option (P.Payload (n a) × P.Randomness (n a) × P.Randomness (n a))} (_ : PTime e n) (_ : PTime e U) (_ : PTime e κ₁)
    (_ : PTime e κ₂) (_ : PTime e κ₃) (_ : PTime e w) (_ : PTime e ρ) (_ : PTime e η) (_ : PTime e o) :
    PSample e fun a => P.view (U a) (κ₁ a) (κ₂ a) (κ₃ a) (w a) (ρ a) (η a) (o a) := by
  polytime

/-- Obfuscation hides any change to the two programs that keeps their functions. -/
theorem view_congr {U : ∀ n, P.Hash n} {κ₁ κ₁' : ∀ n, P.K₁.Key n} {κ₂ κ₂' : ∀ n, P.K₂.Key n} {κ₃ κ₃' : ∀ n, P.K₃.Key n}
    {w w' : ∀ n, Option (P.Payload n × P.Randomness n × P.Randomness n)} {ρ η : ∀ n, P.Randomness n} {o : ∀ n, Str (P.output n)}
    (same : ∀ᶠ n in atTop, ∀ x, P.explainer (κ₂ n, κ₃ n) x = P.explainer (κ₂' n, κ₃' n) x)
    (same' : ∀ᶠ n in atTop, ∀ x, P.dealer (U n, κ₁ n, κ₂ n, κ₃ n, w n) x = P.dealer (U n, κ₁' n, κ₂' n, κ₃' n, w' n) x) :
    (fun n => P.view (U n) (κ₁ n) (κ₂ n) (κ₃ n) (w n) (ρ n) (η n) (o n)) ≋
      fun n => P.view (U n) (κ₁' n) (κ₂' n) (κ₃' n) (w' n) (ρ n) (η n) (o n) :=
  (P.X.hides _ _ same).both (P.Z.hides _ _ same') (fun n X Z => ((X, Z), ρ n, η n, o n)) (by advice [ρ, η, o])

/-- Real randomness beside an explanation of the output that it gives. -/
def joint (n : ℕ) := do
  let ω ← unif (Seed n); let U ← unif (P.Hash n); let ρ ← unif (P.Randomness n)
  let κ₁ ← P.K₁.gen n; let κ₃ ← P.K₃.gen n; let κ₂ ← P.K₂.gen n
  P.view U κ₁ κ₂ κ₃ none ρ (P.explainer (κ₂, κ₃) (v n, P.fresh U κ₁ (v n) ρ, ω)) (P.fresh U κ₁ (v n) ρ)

/-- Two uniform strings, on both of which the dealer has been told to output a true sample. -/
def symmetric (n : ℕ) := do
  let t ← unif (Tag n); let U ← unif (P.Hash n); let κ₂ ← P.K₂.gen n
  let ρ ← unif (P.Randomness n); let η ← unif (P.Randomness n)
  let κ₃ ← P.K₃.gen n; let κ₁ ← P.K₁.gen n; let r ← unif (Str (P.coins n))
  P.view U κ₁ κ₂ κ₃ (some ((v n, P.S (v n, r), t), ρ, η)) ρ η (P.S (v n, r))

/-- A uniform string is almost never the first part of an explanation. -/
theorem sparse (κ₂ : ∀ n, P.K₂.Key n) :
    Negligible fun n => (unif (Str (P.long n))).pr fun ρ₁ => ∃ π, ρ₁ = P.F₂.eval (κ₂ n, π) :=
  rare_image (fun n π => P.F₂.eval (κ₂ n, π)) fun n => by
    simp only [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fun, ZMod.card, Fintype.card_fin, ← pow_add]
    exact Nat.pow_le_pow_right two_pos (by have := P.long_eq n; omega)

theorem sparse' (κ₂ : ∀ n, P.K₂.Key n) :
    Negligible fun n => (unif (P.Randomness n)).pr fun ρ => ∃ π, ρ.1 = P.F₂.eval (κ₂ n, π) := by
  simpa only [pr_unif_fst fun ρ₁ => ∃ π, ρ₁ = P.F₂.eval (κ₂ _, π)] using P.sparse κ₂

/-- The explanation of `π` begins with `η₁`, and is wired into the dealer. -/
def halfway {n : ℕ} (U : P.Hash n) (κ₁ : P.K₁.Key n) (κ₂ : P.K₂.Key n) (κ₃ : P.K₃.Key n) (ρ : P.Randomness n) (π : P.Payload n)
    (η₁ : Str (P.long n)) :=
  P.view U κ₁ κ₂ κ₃ (some (π, P.hide κ₃ π η₁, P.hide κ₃ π η₁)) ρ (P.hide κ₃ π η₁) π.2.1

/-- Steps 2 and 3. Once the payload has a tag that `X` never uses, its explanation is wired in, and the first part of that
becomes uniform. -/
theorem middle_steps (U : ∀ n, P.Hash n) (κ₁ : ∀ n, P.K₁.Key n) (κ₃ : ∀ n, P.K₃.Key n) (ρ : ∀ n, P.Randomness n)
    (π : ∀ n, P.Payload n) (outside : ∀ᶠ n in atTop, ¬∃ ω, (π n).2.2 = P.G ω) :
    (fun n => do
      let κ₂ ← P.K₂.gen n
      P.view (U n) (κ₁ n) κ₂ (κ₃ n) none (ρ n) (P.hide (κ₃ n) (π n) (P.F₂.eval (κ₂, π n))) (π n).2.1) ≋
    (fun n => do
      let κ₂ ← P.K₂.gen n; let η₁ ← unif (Str (P.long n))
      P.halfway (U n) (κ₁ n) κ₂ (κ₃ n) (ρ n) (π n) η₁) :=
  calc _
    _ ≋ (fun n => do let κ₂ ← P.K₂.gen n; P.halfway (U n) (κ₁ n) κ₂ (κ₃ n) (ρ n) (π n) (P.F₂.eval (κ₂, π n))) :=
      .fix fun κ₂ _ => P.view_congr (.of_forall fun _ _ => rfl) (.of_forall fun n => P.dealer_wire_explanation _ _ _ _ _)
    _ ≋ _ := by
      refine P.F₂.replace π (by advice [U, κ₁, κ₃, ρ, π]) fun κ₂ κ₂' η₁ agree =>
        P.view_congr (outside.mono fun n outside x => ?_) (.of_forall fun n x => ?_)
      · simp only [Parts.explainer, agree n (x.1, x.2.1, P.G x.2.2) fun eq => outside ⟨_, (congrArg (·.2.2) eq).symm⟩]
      · simp only [Parts.dealer, Option.elim]
        exact if_congr .rfl rfl (if_congr (and_congr_right fun ne => by rw [agree n _ ne]) rfl rfl)

/-- Steps 4 and 5. Once `ρ` and `η` begin with strings that `X` never outputs, both are wired in, and the rest of `η` and the coins
of `S` become uniform. -/
theorem last_steps (t : ∀ n, Tag n) (U : ∀ n, P.Hash n) (κ₂ : ∀ n, P.K₂.Key n) (ρ : ∀ n, P.Randomness n)
    (hρ : ∀ᶠ n in atTop, ¬∃ π, (ρ n).1 = P.F₂.eval (κ₂ n, π)) :
    (fun n => do
      let η₁ ← unif (Str (P.long n)); let κ₁ ← P.K₁.gen n; let κ₃ ← P.K₃.gen n
      P.halfway (U n) κ₁ (κ₂ n) κ₃ (ρ n) (v n, P.fresh (U n) κ₁ (v n) (ρ n), t n) η₁) ≋
    (fun n => do
      let η₁ ← unif (Str (P.long n)); let η₂ ← unif (P.Payload n)
      let κ₃ ← P.K₃.gen n; let κ₁ ← P.K₁.gen n; let r ← unif (Str (P.coins n))
      let o := P.S (v n, r)
      P.view (U n) κ₁ (κ₂ n) κ₃ (some ((v n, o, t n), ρ n, η₁, η₂)) (ρ n) (η₁, η₂) o) := by
  refine .fix_unless (P.sparse κ₂) fun η₁ _ hη => ?_
  let game (n κ₁ κ₃ o η₂) := P.view (U n) κ₁ (κ₂ n) κ₃ (some ((v n, o, t n), ρ n, η₁ n, η₂)) (ρ n) (η₁ n, η₂) o
  calc _
    _ ≋ (fun n => do
        let κ₁ ← P.K₁.gen n; let κ₃ ← P.K₃.gen n; let η₂ ← unif (P.Payload n)
        game n κ₁ κ₃ (P.fresh (U n) κ₁ (v n) (ρ n)) η₂) := .fix fun κ₁ _ => ?four
    _ ≋ (fun n => do
        let η₂ ← unif (P.Payload n); let κ₃ ← P.K₃.gen n; let κ₁ ← P.K₁.gen n
        game n κ₁ κ₃ (P.fresh (U n) κ₁ (v n) (ρ n)) η₂) := .of_eq (by reorder)
    _ ≋ _ := .fix fun η₂ _ => .fix fun κ₃ _ => ?five
  case four =>
    let o (n) := P.fresh (U n) (κ₁ n) (v n) (ρ n)
    let H (n κ₃) (y : P.Payload n) := game n (κ₁ n) κ₃ (o n) (y + (v n, o n, t n))
    -- Wiring in `ρ` changes nothing.
    refine .trans (ν := fun n => P.K₃.gen n >>= fun κ₃ => H n κ₃ (P.F₃.eval (κ₃, η₁ n))) (.fix fun κ₃ _ =>
      P.view_congr (.of_forall fun _ _ => rfl) (hρ.mono fun n => P.dealer_wire_ordinary (U n) (κ₁ n) _ _ (v n) _ _)) ?_
    -- The third function does not matter at `η₁`: `X` never evaluates it there, and the test in `Z` fails whatever it is.
    refine (P.F₃.replace η₁ (H := H) (by advice [v, t, U, κ₁, κ₂, ρ, η₁]) fun κ₃ κ₃' y agree => ?_).trans
      (.fix fun κ₃ _ => .of_eq fun n => unif_bind_add _ (game n (κ₁ n) (κ₃ n) (o n)))
    refine P.view_congr (hη.mono fun n outside x => ?_) (hη.mono fun n outside x => ?_)
    · simp only [Parts.explainer, Parts.hide, agree n _ fun eq => outside ⟨_, eq.symm⟩]
    · by_cases h : x.2.1 = η₁ n
      · simp [Parts.dealer, h, not_exists.1 outside]
      · simp only [Parts.dealer, agree n _ h]
  case five =>
    -- The first function does not matter at `(v, ρ)`, where the output is wired in.
    refine (P.F₁.replace (fun n => (v n, ρ n)) (H := fun n κ₁ y => game n κ₁ (κ₃ n) (P.S (v n, y + U n *ᵥ (ρ n).1)) (η₂ n))
      (by advice [v, t, U, κ₂, κ₃, ρ, η₁, η₂]) fun κ₁ κ₁' y agree => ?_).trans
      (.fix fun κ₁ _ => .of_eq fun n => unif_bind_add _ fun r => game n (κ₁ n) (κ₃ n) (P.S (v n, r)) (η₂ n))
    refine P.view_congr (.of_forall fun _ _ => rfl) (.of_forall fun n x => ?_)
    by_cases h : x = (v n, ρ n)
    · simp [Parts.dealer, h]
    · simp only [Parts.dealer, Parts.fresh, agree n (x.1, x.2) h]

theorem joint_symmetric : P.joint v ≋ P.symmetric v :=
  calc P.joint v
    -- Step 1. The tag becomes uniform.
    _ ≋ (fun n => do
        let t ← unif (Tag n); let U ← unif (P.Hash n); let ρ ← unif (P.Randomness n)
        let κ₁ ← P.K₁.gen n; let κ₃ ← P.K₃.gen n; let κ₂ ← P.K₂.gen n
        let o := P.fresh U κ₁ (v n) ρ
        P.view U κ₁ κ₂ κ₃ none ρ (P.hide κ₃ (v n, o, t) (P.F₂.eval (κ₂, v n, o, t))) o) :=
      P.G.secure.replace (by advice [v])
    _ ≋ (fun n => do
        let t ← unif (Tag n); let U ← unif (P.Hash n); let ρ ← unif (P.Randomness n)
        let κ₁ ← P.K₁.gen n; let κ₃ ← P.K₃.gen n; let κ₂ ← P.K₂.gen n; let η₁ ← unif (Str (P.long n))
        P.halfway U κ₁ κ₂ κ₃ ρ (v n, P.fresh U κ₁ (v n) ρ, t) η₁) :=
      .fix_unless P.G.sparse fun t _ outside => .fix fun U _ => .fix fun ρ _ => .fix fun κ₁ _ => .fix fun κ₃ _ =>
        P.middle_steps U κ₁ κ₃ ρ (fun n => (v n, P.fresh (U n) (κ₁ n) (v n) (ρ n), t n)) outside
    _ ≋ (fun n => do
        let t ← unif (Tag n); let U ← unif (P.Hash n); let κ₂ ← P.K₂.gen n; let ρ ← unif (P.Randomness n)
        let η₁ ← unif (Str (P.long n)); let κ₁ ← P.K₁.gen n; let κ₃ ← P.K₃.gen n
        P.halfway U κ₁ κ₂ κ₃ ρ (v n, P.fresh U κ₁ (v n) ρ, t) η₁) := .of_eq (by reorder)
    _ ≋ P.symmetric v := .fix fun t _ => .fix fun U _ => .fix fun κ₂ _ => .fix_unless (P.sparse' κ₂) fun ρ _ outside =>
      (P.last_steps v t U κ₂ ρ outside).trans (.of_eq fun n => by rw [unif_prod (Ξ := Str (P.long n))]; rfl)

/-- In the last hybrid the two strings play the same part, so in the first they cannot be told apart. -/
theorem joint_swap : (fun n => (P.joint v n).map fun (crs, ρ, _, o) => (crs, ρ, o)) ≋
    fun n => (P.joint v n).map fun (crs, _, η, o) => (crs, η, o) :=
  calc _
    _ ≋ fun n => P.symmetric v n >>= fun p => pure (p.1, p.2.1, p.2.2.2) := (P.joint_symmetric v).replace (by advice)
    _ ≋ fun n => (do
        let t ← unif (Tag n); let U ← unif (P.Hash n); let κ₂ ← P.K₂.gen n
        let ρ ← unif (P.Randomness n); let η ← unif (P.Randomness n)
        let κ₃ ← P.K₃.gen n; let κ₁ ← P.K₁.gen n; let r ← unif (Str (P.coins n))
        P.view U κ₁ κ₂ κ₃ (some ((v n, P.S (v n, r), t), η, ρ)) ρ η (P.S (v n, r))) >>= fun p => pure (p.1, p.2.1, p.2.2.2) := by
      refine Alike.replace (μ := P.symmetric v) ?_ (by advice)
      iterate 8 refine .fix fun _ _ => ?_
      exact P.view_congr (.of_forall fun _ _ => rfl) (.of_forall fun n x => by simp only [Parts.dealer, Option.elim, or_comm])
    _ ≋ fun n => P.symmetric v n >>= fun p => pure (p.1, p.2.2) := .of_eq (by reorder [symmetric, view])
    _ ≋ fun n => P.joint v n >>= fun p => pure (p.1, p.2.2) := (P.joint_symmetric v).symm.replace (by advice)

/-- The reference string. -/
def setup (n : ℕ) : Law (P.CRS n) := do
  let U ← unif (P.Hash n); let κ₁ ← P.K₁.gen n; let κ₂ ← P.K₂.gen n; let κ₃ ← P.K₃.gen n
  let X ← P.X.obfuscate (κ₂, κ₃)
  let Z ← P.Z.obfuscate (U, κ₁, κ₂, κ₃, none)
  pure (X, Z)

/-- The programs in the reference string compute what they should. -/
theorem setup_bind {α : Type} {n : ℕ} (f : P.CRS n → (Str (P.input n) × Str (P.output n) × Seed n → P.Randomness n) →
    (Str (P.input n) × P.Randomness n → Str (P.output n)) → Law α) :
    (P.setup n >>= fun crs => f crs (fun x => P.X.run (crs.1, x)) fun x => P.Z.run (crs.2, x)) = (do
      let U ← unif (P.Hash n); let κ₁ ← P.K₁.gen n; let κ₂ ← P.K₂.gen n; let κ₃ ← P.K₃.gen n
      let X ← P.X.obfuscate (κ₂, κ₃)
      let Z ← P.Z.obfuscate (U, κ₁, κ₂, κ₃, none)
      f (X, Z) (P.explainer (κ₂, κ₃)) (P.dealer (U, κ₁, κ₂, κ₃, none))) := by
  simp only [setup, Law.bind_eq, Law.pure_eq, Law.bind_bind, Law.pure_bind]
  iterate 4 refine Law.bind_congr _ fun _ => ?_
  exact Law.bind_congr_support _ fun X hX => Law.bind_congr_support _ fun Z hZ => by simp only [P.X.correct hX, P.Z.correct hZ]

/-- Each side of Lemma 5.3 is close to the joint experiment with one of its two strings left out. -/
theorem explainable :
    (fun n => do
      let crs ← P.setup n; let ρ ← unif (P.Randomness n)
      pure (crs, ρ, P.Z.run (crs.2, v n, ρ))) ≋
    (fun n => do
      let crs ← P.setup n; let r ← unif (Str (P.coins n)); let ω ← unif (Seed n)
      pure (crs, P.X.run (crs.1, v n, P.S (v n, r), ω), P.S (v n, r))) := by
  let real (n κ₂ ρ) (output : P.Hash n → P.K₁.Key n → P.K₃.Key n → Str (P.output n)) : Law _ := do
    let U ← unif (P.Hash n); let κ₁ ← P.K₁.gen n; let κ₃ ← P.K₃.gen n
    let X ← P.X.obfuscate (κ₂, κ₃); let Z ← P.Z.obfuscate (U, κ₁, κ₂, κ₃, none)
    pure ((X, Z), (ρ : P.Randomness n), output U κ₁ κ₃)
  let explained (n κ₁) (p : P.Hash n × Str (P.coins n)) : Law _ := do
    let κ₂ ← P.K₂.gen n; let κ₃ ← P.K₃.gen n; let ω ← unif (Seed n)
    let X ← P.X.obfuscate (κ₂, κ₃); let Z ← P.Z.obfuscate (p.1, κ₁, κ₂, κ₃, none)
    pure ((X, Z), P.explainer (κ₂, κ₃) (v n, P.S (v n, p.2), ω), P.S (v n, p.2))
  calc _
    _ ≋ (fun n => do
        let κ₂ ← P.K₂.gen n; let ρ ← unif (P.Randomness n)
        real n κ₂ ρ fun U κ₁ κ₃ => P.dealer (U, κ₁, κ₂, κ₃, none) (v n, ρ)) :=
      .of_eq fun n => (P.setup_bind fun crs _ Z => law fun ρ => (crs, ρ, Z (v n, ρ))).trans (by reorder [real])
    -- Uniform randomness is not an explanation of anything.
    _ ≋ (fun n => do
        let κ₂ ← P.K₂.gen n; let ρ ← unif (P.Randomness n)
        real n κ₂ ρ fun U κ₁ _ => P.fresh U κ₁ (v n) ρ) :=
      .fix fun κ₂ _ => .fix_unless (P.sparse' κ₂) fun ρ _ outside =>
        .of_eventuallyEq (outside.mono fun n outside => by simp [Parts.dealer, not_exists.1 outside])
    _ ≋ _ := .trans (.of_eq (by reorder [real, joint, view])) (P.joint_swap v)
    _ ≋ (fun n => do
        let κ₁ ← P.K₁.gen n; let ρ₂ ← unif (P.Payload n); let U ← unif (P.Hash n); let ρ₁ ← unif (Str (P.long n))
        explained n κ₁ (U, P.F₁.eval (κ₁, v n, ρ₁, ρ₂) + U *ᵥ ρ₁)) := .of_eq fun n => by
      rw [joint, unif_prod (Ξ := Str (P.long n))]
      reorder [explained, view, Parts.fresh]
    -- Without `ρ`, the dealer's coins are close to uniform.
    _ ≋ (fun n => do
        let κ₁ ← P.K₁.gen n; let _ ← unif (P.Payload n); let U ← unif (P.Hash n); let r ← unif (Str (P.coins n))
        explained n κ₁ (U, r)) :=
      .fix fun κ₁ _ => .fix fun ρ₂ _ => .of_close .inv_two_pow <| .of_forall fun n =>
        (close_hash (by have := P.long_eq n; omega) fun ρ₁ => P.F₁.eval (κ₁ n, v n, ρ₁, ρ₂ n)).bind_left (explained n (κ₁ n))
    _ ≋ _ := .of_eq fun n => .symm <| (P.setup_bind fun crs X _ => (unif (Str (P.coins n))).bind fun r =>
      law fun ω => (crs, X (v n, P.S (v n, r), ω), P.S (v n, r))).trans (by reorder [explained])

end Programs

/-- Lemma 5.3, for an algorithm on strings. -/
theorem exists_explainable (h : Assumptions) (P : Shape) :
    ∃ (x z : Length) (setup : Sampler fun n => Str (x n) × Str (z n))
      (X : Algorithm (fun n => Str (x n) × Str (P.input n) × Str (P.output n) × Seed n) P.Randomness)
      (Z : Algorithm (fun n => Str (z n) × Str (P.input n) × P.Randomness n) fun n => Str (P.output n)),
      ∀ v : ∀ n, Str (P.input n),
        (fun n => do
          let crs ← setup n; let ρ ← unif (P.Randomness n)
          pure (crs, ρ, Z (crs.2, v n, ρ))) ≋
        (fun n => do
          let crs ← setup n; let r ← unif (Str (P.coins n)); let ω ← unif (Seed n)
          pure (crs, X (crs.1, v n, P.S (v n, r), ω), P.S (v n, r))) := by
  obtain ⟨P, rfl⟩ := exists_programs h P
  exact ⟨P.sizeX, P.sizeZ, ⟨P.setup, by polytime⟩, P.X.run, P.Z.run, P.explainable⟩

end Deniable.Explain
