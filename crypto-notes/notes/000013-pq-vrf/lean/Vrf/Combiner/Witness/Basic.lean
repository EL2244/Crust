import Vrf.Combiner.Main
/-! # The premises hold together, the bounds have content, and a broken half breaks uniqueness -/
noncomputable section
namespace Vrf.Combiner.Witness
open Classical Vrf.Core Vrf.Core.Proof Vrf.Qrom
open Common hiding right
variable {Q : Type} {R : Q → Type}

/-- For each prime ℓ the field is a group of that order. -/
def field (ℓ C : ℕ) [Fact ℓ.Prime] [NeZero C] (h : C ≤ ℓ) : Curve :=
  { ℓ, G := ZMod ℓ, B := 1, line := Module.finrank_self _, base := one_ne_zero, C, short := h }
/-- A hash to the points other than the identity. -/
def point (κ : Curve) (M : Type) (m : M) : Prog M (fun _ => (ZMod κ.ℓ)ˣ) κ.G := (·.val • κ.B) <$> call m
/-- There is a group with 128-bit challenges, on which two copies of ECVRF on separate inputs meet the premises of all claims. -/
theorem premises (X : Type) : ∃ κ : Curve, κ.C = 2 ^ 128 ∧ let M := Bool × (κ.G × κ.G) × X; let S := κ.ecvrf (point κ M)
    (∀ m, NoDraw (point κ M m) ∧ Leaves (· ≠ 0) (point κ M m)) ∧ Plain S.toVerifier ∧ Total S ∧ Finite (ZMod κ.ℓ)ˣ ∧
    Quantum.Tabled (κ.oracles (.random fun _ : M => unif (ZMod κ.ℓ)ˣ) M) all ∧
    ∃ N : Naming S.toVerifier S.toVerifier X, Function.Injective N.id ∧ ∀ u v, N.a u ≠ N.b v := by
  obtain ⟨ℓ, h, p⟩ := Nat.exists_infinite_primes (2 ^ 128)
  have := Fact.mk p
  refine ⟨field ℓ _ h, rfl, ?_⟩
  generalize field ℓ _ h = κ
  intro M S
  have a : ∀ m, NoDraw (point κ M m) ∧ Leaves (· ≠ 0) (point κ M m) := fun m => ⟨fun _ => trivial, fun u => smul_ne_zero u.ne_zero κ.base⟩
  have t := Normal.tabled_beside (Quantum.Lifting.tabled_random (fun _ : M => unif (ZMod κ.ℓ)ˣ) all) fun _ : M × (Fin 5 → κ.G) => unif (Fin κ.C)
  exact ⟨a, κ.plain fun m => (a m).1, fun k s m => (ecvrfCorrect _ _ _ κ _ _ m t a).2.2 k s m, inferInstance, t,
    ⟨_, id, ⟨(false, ·), fun _ _ e => congrArg (·.2) e⟩, ⟨(true, ·), fun _ _ e => congrArg (·.2) e⟩⟩, fun _ _ => id, fun _ _ e => nomatch congrArg (·.1) e⟩
/-- The figure of the page: after q classical calls of the challenge hash, a false Γ passes with chance at most (q + 1)/2^128. -/
theorem classical (M : Type) (κ : Curve) (point : M → Prog Q R κ.G) (nd E) (q : ℕ) (A) (hC : κ.C = 2 ^ 128) (hE : Quantum.Tabled E all)
    (hs : Short 1 A) (hA : Law.Calls Sum.isRight (A ()) q) :
    (κ.ecvrf point).wrong (κ.oracles E M) (κ.truth point nd) A ≤ (q + 1) / 2 ^ 128 := by
  refine (ecvrfUnique Q M R κ point nd E 0 0 0 q 1 A hE hs ((closed _ _ _ _ _ _).1 q hA)).trans_eq ?_
  simp [work, hC, Real.sq_sqrt (show (0 : ℝ) ≤ q + 1 by positivity)]; norm_num
/-- On a table of challenges that are all 0, any Γ other than the identity passes. So the bound rests on the challenge hash. -/
theorem guessed (M : Type) (κ : Curve) (P Γ : κ.G) (m : M) (g) (h : ∀ z, g (.inr z) = (0 : Fin κ.C)) (n : Γ ≠ 0) :
    fixed g ((κ.ecvrf (R := R) fun _ : M => pure P).verify κ.B m (Γ, 0, 0)) = .pure (some Γ) := by
  simp [Curve.challenge, h, n, κ.base]
/-- A verifier that takes the value on trust, and one with a single value. -/
@[reducible] def lax : Verifier Q R := ⟨Unit, Unit × Unit, Bool, Bool, fun _ _ p => pure (some p)⟩
@[reducible] def firm : Verifier Q R := ⟨Unit, Unit × Unit, Unit, Unit, fun _ _ _ => pure (some ())⟩
/-- **Uniqueness is not hedged:** with one lax half the pair forks surely, though the other half never does. -/
theorem unhedged (E : Env Q R) : (checks (S := lax) (T := firm) ⟨Unit, fun _ => (), .refl _, .refl _⟩).forks E
      (fun _ => pure ((((), ()), (), false, ()), true, ())) = 1 ∧ ∀ c, firm.forks E (fun _ => pure c) = 0 := by
  refine ⟨(Math.pr_pure ..).trans (if_pos ?_), fun c => (Math.pr_pure ..).trans (if_neg ?_)⟩ <;> simp [twin]
/-- The cut run returns guess number i, and passes other calls on. -/
theorem cuts {S : System Q R} (g g' : S.Entry × S.Out) (x : Q) :
    let p : Prog _ (Two R S.guessing.Reply) Unit :=
      .ask (.inr (.act (.inr g))) fun _ => .ask (.inl x) fun _ => .ask (.inr (.act (.inr g'))) fun _ => .ret ()
    upTo 0 p = .ret [g] ∧ upTo 1 p = .ask (.inl x) (fun _ => .ret [g']) ∧ upTo 2 p = .ask (.inl x) fun _ => .ret [] := by
  simp [upTo]
end Vrf.Combiner.Witness
