import OilAndVinegar.Background.FieldCoins
import OilAndVinegar.Corollary.Inversion

/-!
# The two reductions of Section 8 have small circuits

The dimension `⌊n / r⌋` need not be computable, since `r` is any real number. So it is advice.
-/

noncomputable section
namespace OilAndVinegar.Corollary
open Complexity Cryptography Filter Shared

variable {F : Type} [Field F] [Fintype F]

/-! ## Polynomial time -/

section Time
variable [Coded F] {α : Type} {e : α → Tree} {o n : α → ℕ} {P : ∀ a, PublicKey F (o a) (n a)} {x : ∀ a, Fin (n a) → F}

@[local ptime] theorem ptime_form {p : ∀ a, Quadratic F (n a)} (hn : PTime e n) (hp : PTime e p) (hx : PTime e x) :
    PTime e fun a => (p a).form (x a) := by
  simp only [Quadratic.form_apply]
  polytime

@[local ptime] theorem ptime_polar {p : ∀ a, Quadratic F (n a)} (hn : PTime e n) (hp : PTime e p) :
    PTime e fun a => (p a).polar := by
  simp only [Quadratic.polar_eq, Quadratic.form_apply, Pi.add_apply, Pi.single_apply]
  polytime

theorem ptime_polarForms (ho : PTime e o) (hn : PTime e n) (hP : PTime e P) : PTime e fun a => polarForms (P a) := by
  polytime

theorem ptime_preimage {B : ∀ a, Fin (o a) → Fin (n a) → F} {target : ∀ a, Fin (o a) → F} (ho : PTime e o)
    (hn : PTime e n) (hx : PTime e x) (hP : PTime e P) (hB : PTime e B) (ht : PTime e target) :
    PTime e fun a => preimage (x a) (P a) (B a) (target a) := by
  polytime

end Time

/-! ## Circuits -/

variable [Bits F] [Faithful F] {o : ℕ → ℕ}

/-- A number that is at most `n` is short enough to be advice. -/
theorem short_of_le (le : ∀ n, o n ≤ n) : PSize enc o :=
  PBound.size.of_le fun n => by simpa only [size_enc_nat] using Nat.succ_le_succ (Nat.mul_le_mul_left 2 (le n))

theorem polySize_polarForms (le : ∀ n, o n ≤ n) : PolySize fun n (P : PublicKey F (o n) n) => polarForms P :=
  letI := Coded.ofFinite F
  .of_advice o (short_of_le le) fun _ _ _ => ⟨by polytime [ptime_polarForms], by polytime, by polytime⟩

/-- The input is a point of the coset, a public key, a basis and a target. -/
theorem polySize_preimage (le : ∀ n, o n ≤ n) :
    PolySize fun n (input : (Fin n → F) × PublicKey F (o n) n × (Fin (o n) → Fin n → F) × (Fin (o n) → F)) =>
      preimage input.1 input.2.1 input.2.2.1 input.2.2.2 :=
  letI := Coded.ofFinite F
  .of_advice o (short_of_le le) fun _ _ _ => ⟨by polytime [ptime_preimage], by polytime, by polytime⟩

/-- A solver of polynomial size gives a finder of polynomial size. -/
theorem finder_is_small (le : ∀ n, o n ≤ n) (C : ℕ) : ∃ C' : ℕ, ∀ᶠ n in atTop,
    ∀ solver : (Fin (o n) → Matrix (Fin n) (Fin n) F) → Fin (o n) → Fin n → F, HasCirc solver (n ^ C) →
      HasCirc (fun P => solver (polarForms P)) (n ^ C') := by
  obtain ⟨size, small, circuit⟩ := polySize_polarForms (F := F) le
  obtain ⟨C', bound⟩ := polyBounded_iff_eventually.1 ((PolyBounded.id.pow C).add small)
  exact ⟨C', bound.mono fun n bound solver h => (h.comp (circuit n)).mono bound⟩

/-- A finder of polynomial size gives an inverter of polynomial size. -/
theorem inverter_is_small (le : ∀ n, o n ≤ n) (C : ℕ) : ∃ C' : ℕ, ∀ᶠ n in atTop,
    ∀ (x : Fin n → F) (finder : PublicKey F (o n) n → Fin (o n) → Fin n → F), HasCirc finder (n ^ C) →
      HasCirc (inverter x finder) (n ^ C') := by
  obtain ⟨size, small, circuit⟩ := polySize_preimage (F := F) le
  obtain ⟨C', bound⟩ := polyBounded_iff_eventually.1 ((PolyBounded.id.pow C).add small)
  refine ⟨C', bound.mono fun n bound x finder h => ?_⟩
  have solve := (circuit n).comp_proj
    (f := fun input : (PublicKey F (o n) n × (Fin (o n) → F)) × _ => (x, input.1.1, input.2, input.1.2)) (by fun_prop)
  exact ((h.comp_proj IsProj.id.fst).share solve).mono bound

end OilAndVinegar.Corollary
