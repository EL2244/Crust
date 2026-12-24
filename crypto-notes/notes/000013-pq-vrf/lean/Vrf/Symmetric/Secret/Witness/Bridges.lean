import Vrf.Symmetric.Statement.DeltaBridge
import Vrf.Symmetric.Proof.Drawn
import Vrf.Vole.Gadget.Main
/-! # Pins for the four bridges: the players at Ascon's permutation, their budgets and the size of the ideal bound -/
noncomputable section
namespace Vrf.Symmetric.AsconVrf
open Common hiding right
open Classical Vrf.Core Vole Fintype

/-- A claim on each expansion of the matrices and each proof. -/
def EachProof (C : ∀ {In Z Z' P : Type} {V : Z → Type} {V' : Z' → Type} (X : Keys.Expand T V') (e : (z : Z') → Prog Z V (V' z))
    (_ : ∀ z, NoDraw (e z)) (_ : ∀ d, NoDraw (X.x₁ d)) (_ : ∀ d, NoDraw (X.x₂ d)) {rel : St In → Bits Wit → Prop},
    Nizk.System rel V P (Bits (Fin 128)) → Prop) : Prop :=
  ∀ (In Z Z' P : Type) (V : Z → Type) (V' : Z' → Type) (X : Keys.Expand T V') e he h₁ h₂ (rel : St In → Bits Wit → Prop)
    (Γ : Nizk.System rel V P (Bits (Fin 128))), C X e he h₁ h₂ Γ
/-- A call of the permutation gets the answer of Ascon's, in either direction, and all else is passed on. -/
def Computes : Prop := EachProof fun X e he h₁ h₂ _ Γ => let S := (frame X _ e he h₁ h₂).user Γ Cipher.Dg; ∀ a k,
  (∀ f : Block → S.Tester, let A : Caller X e he h₁ h₂ Γ := fun k => right (call a) >>= fun y => left (f y k)
    (A.real k).Same (f (both Ascon.P a) k)) ∧
  ∀ f : Block → S.Player Prop, let A : Judge X e he h₁ h₂ Γ := fun k => right (call a) >>= fun y => left (f y k)
    (A.real k).Same (f (both Ascon.P a) k)
theorem computes : Computes := fun _ _ _ _ _ _ _ _ _ _ _ _ _ a k =>
  ⟨fun f => (Prog.Same.sample_pure (both Ascon.P a) fun y => drawn _ (left (f y k))).trans (drawn_left .. ▸ .refl _),
    fun f => (Prog.Same.sample_pure (both Ascon.P a) fun y => drawn _ (left (f y k))).trans (drawn_left .. ▸ .refl _)⟩

/-- One call meets a budget if and only if the budget allows the kind of the call. -/
def OneCall : Prop := EachProof fun X e he h₁ h₂ _ Γ => ∀ h v q n l g,
  (∀ c, Caller.Spends (X := X) (e := e) (he := he) (h₁ := h₁) (h₂ := h₂) (Γ' := Γ) (fun _ => (fun _ => True) <$> call c) h v q n l g ↔
    match c with
    | .inr _ => 1 ≤ h | .inl (.inl (.inl (.inl z))) => points z → 1 ≤ v | .inl (.inl (.inl (.inr _))) => 1 ≤ q
    | .inl (.inr (.inl _)) => 1 ≤ n | .inl (.inr (.inr _)) => 1 ≤ l | .inl (.inl (.inr _)) => 1 ≤ g) ∧
  (∀ c, Judge.Spends (X := X) (e := e) (he := he) (h₁ := h₁) (h₂ := h₂) (Γ' := Γ) (fun _ => (fun _ => True) <$> call c) h v q n g ↔
    match c with
    | .inr _ => 1 ≤ h | .inl (.inl (.inl (.inl z))) => points z → 1 ≤ v | .inl (.inl (.inl (.inr _))) => 1 ≤ q
    | .inl (.inr _) => 1 ≤ n | .inl (.inl (.inr _)) => 1 ≤ g)
theorem calls_one {Q : Type} {R : Q → Type} (o : Q → Bool) (c n) :
    (∀ _ : Fin 1 → PK, Law.Calls o ((fun _ => True) <$> call (R := R) c) n) ↔ (o c).toNat ≤ n :=
  ⟨fun h => (h 0).1, fun h _ => ⟨h, fun _ => trivial⟩⟩
theorem oneCall : OneCall := fun _ _ _ _ _ _ _ _ _ _ _ _ _ h v q n l g => by
  refine ⟨fun c => .trans ⟨fun s => And.intro s.1 (And.intro s.2 (And.intro s.3 (And.intro s.4 (And.intro s.5 s.6)))),
      fun s => ⟨s.1, s.2.1, s.2.2.1, s.2.2.2.1, s.2.2.2.2.1, s.2.2.2.2.2⟩⟩ ?_,
    fun c => .trans ⟨fun s => And.intro s.1 (And.intro s.2 (And.intro s.3 (And.intro s.4 s.5))),
      fun s => ⟨s.1, s.2.1, s.2.2.1, s.2.2.2.1, s.2.2.2.2⟩⟩ ?_⟩ <;> simp only [calls_one]
  · rcases c with (((z | _) | _) | _ | _) | _
    · cases p : points z <;> simp [onOracle, below, onRequest, onChallenge, onOuter, p]
    all_goals simp [onOracle, below, onRequest, onChallenge, onOuter]
  · rcases c with (((z | _) | _) | _) | _
    · cases p : points z <;> simp [onOracle, below, onOuter, p]
    all_goals simp [onOracle, below, onOuter]
/-- A tester calls the permutation, asks for a proof at x, asks for a challenge at x', hashes a guess at its value, and compares.
It meets the budget of the bridge, and at Ascon's permutation that of the theorems on secrecy. -/
def Trial : Prop := EachProof fun X e he h₁ h₂ _ Γ => ∀ x x',
  let A : Caller X e he h₁ h₂ Γ := fun k => .ask (.inr (true, 0)) fun y : Block => .ask (.inl (.inr (.inl (.act (.prove 0 x ()))))) fun _ =>
    .ask (.inl (.inr (.inr (0, x')))) fun a => .ask (.inl (.inl (.inr ((k 0, x'), y)))) fun b : Cipher.Dg => .ret (a = some b)
  A.Spends 1 0 0 1 1 1 ∧ Spends A.real 0 1
theorem trial : Trial := fun _ _ _ _ _ _ X e he h₁ h₂ _ Γ x x' => by
  intro A
  have s : A.Spends 1 0 0 1 1 1 := by
    constructor <;> intro k <;> simp [A, Law.Calls, onOracle, below, onRequest, onChallenge, onOuter]
  exact ⟨s, fun k => calls_drawn _ (s.proof k), fun k => calls_drawn _ (s.request k)⟩

/-- With at most 2^64 calls and requests of each kind, the bounds for an ideal permutation are below 2^-36 for the crate at ν ≤ 4,
and below 2^-61 with hashed trees and one guess for a query. Each call of P and each listed offset costs 2^-128 at least. -/
def IdealFigure : Prop := (∀ h v q n l g : ℕ, (∀ x ∈ [h, v, q, n, l, g], x ≤ 2 ^ 64) →
  (∀ (In : Type) (u : Setting) (ν : ℕ), u.Crate → ν ≤ 4 → let g' := 2 * ν * (q + 640 + n * Cipher.nvHide (params In u))
    idealErr h (v + q + 2 * n + l + 4) (n + l) (g + q + 640) g' < 1 / 2 ^ 36 ∧ idealErr h (v + q + 3 * n + 4) (2 * n) (g + q + 640) g' < 1 / 2 ^ 36) ∧
  idealErr h (v + q + 2 * n + l + 4) (n + l) g (1 * q) < 1 / 2 ^ 61 ∧ idealErr h (v + q + 3 * n + 4) (2 * n) g (1 * q) < 1 / 2 ^ 61 ∧
  idealErr h (v + q + 2 * n + 3) n 0 0 < 1 / 2 ^ 61) ∧ ∀ h v m g g' : ℕ, (h + g' : ℝ) / 2 ^ 128 ≤ idealErr h v m g g'
theorem idealErr_le {h v m g g' : ℕ} {c : ℝ} (a₁ : h ≤ 2 ^ 64) (a₂ : v ≤ 2 ^ 67) (a₃ : m ≤ 2 ^ 65) (a₄ : g ≤ 2 ^ 66) (a₅ : (g' : ℝ) ≤ c) :
    idealErr h v m g g' ≤ 3.1 / 2 ^ 64 + c / 2 ^ 128 := by
  have b₁ : (h : ℝ) ≤ 2 ^ 64 := by exact_mod_cast a₁
  have b₂ : (v : ℝ) ≤ 2 ^ 67 := by exact_mod_cast a₂
  have b₃ : (m : ℝ) ≤ 2 ^ 65 := by exact_mod_cast a₃
  have b₄ : (g : ℝ) ≤ 2 ^ 66 := by exact_mod_cast a₄
  have b₅ : (m.choose 2 : ℝ) ≤ (2 ^ 65) ^ 2 / 2 := (Nat.choose_le_pow_div 2 m).trans (by simp only [Nat.factorial]; push_cast; gcongr)
  calc _ ≤ (1.008 * 2 ^ 64 + c) / 2 ^ 128 + (2 ^ 66 + (2 ^ 64 + 2 ^ 65 + 1) * (2 * (2 ^ 64 + 2 ^ 65) + 2 ^ 67)) / 2 ^ 320 +
        ((2 ^ 65) ^ 2 / 2 / 2 ^ 192 + (2 ^ 67) ^ 4 / 2 ^ 552 + (2 ^ 67) ^ 2 / 2 ^ 320) + (1 / 2 ^ 234 : ℝ) := by unfold idealErr rare; gcongr
    _ ≤ _ := by
      rw [add_div]
      set_option exponentiation.threshold 600 in linarith [show 1.008 * 2 ^ 64 / 2 ^ 128 +
        (2 ^ 66 + (2 ^ 64 + 2 ^ 65 + 1) * (2 * (2 ^ 64 + 2 ^ 65) + 2 ^ 67)) / 2 ^ 320 +
        ((2 ^ 65) ^ 2 / 2 / 2 ^ 192 + (2 ^ 67) ^ 4 / 2 ^ 552 + (2 ^ 67) ^ 2 / 2 ^ 320) + (1 / 2 ^ 234 : ℝ) ≤ 3.1 / 2 ^ 64 by norm_num]
theorem nvHide_le (In : Type) (u : Setting) (h : u.Crate) : Cipher.nvHide (params In u) ≤ 2 ^ 23 := by
  obtain ⟨G, b, c, _, _, _, _, _⟩ := u
  obtain ⟨⟨τ, b', c'⟩, hs, hG, hb, hc⟩ := h
  dsimp only at hG hb hc; subst hG hb hc
  have e : card (Crt.even τ b).E = 312 := Nat.card_eq_fintype_card.symm.trans Crt.card_products
  have f : ∀ x ∈ [(9, 112, 136), (14, 117, 152), (7, 109, 136)],
      ∑ i : Fin x.1, 2 ^ (Crt.depth x.1 x.2.1 i - 1 + 2) * ((x.2.2 + 712 + 12 * (Crt.depth x.1 x.2.1 i - 1 + 1) + 127) / 128 + 2) +
        ∑ i : Fin x.1, (Crt.depth x.1 x.2.1 i - 1 + (x.2.2 + 712 + 12 * (Crt.depth x.1 x.2.1 i - 1 + 1) + 127) / 128 + 1) + 2 ^ 14 ≤ 2 ^ 23 := by
    decide +kernel
  have g (a e k : ℕ) (he : e = 312) :
    a + 4 * e + 4 * (128 + 712 + 8 + 904) + 1280 + (k + 2 * e) + 16 ≤ a + k + 2 ^ 14 := by omega
  exact (g _ _ _ e).trans (f _ hs)
theorem idealFigure : IdealFigure := by
  refine ⟨fun h v q n l g a => ?_, fun h v m g g' => ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at a
    obtain ⟨a₁, a₂, a₃, a₄, a₅, a₆⟩ := a
    have c : ((1 * q : ℕ) : ℝ) ≤ 2 ^ 64 := by exact_mod_cast (one_mul q).trans_le a₃
    refine ⟨fun In u ν hu hν => ?_, (idealErr_le a₁ (by omega) (by omega) (by omega) c).trans_lt (by norm_num),
      (idealErr_le a₁ (by omega) (by omega) (by omega) c).trans_lt (by norm_num),
      (idealErr_le a₁ (by omega) (by omega) (by omega) (Nat.cast_zero.le)).trans_lt (by norm_num)⟩
    intro g'
    have : g' ≤ 2 * 4 * (2 ^ 64 + 640 + 2 ^ 64 * 2 ^ 23) := by have := nvHide_le In u hu; unfold g'; gcongr
    have : (g' : ℝ) ≤ 2 ^ 91 := by exact_mod_cast this.trans (by norm_num)
    exact ⟨(idealErr_le a₁ (by omega) (by omega) (by omega) this).trans_lt (by norm_num),
      (idealErr_le a₁ (by omega) (by omega) (by omega) this).trans_lt (by norm_num)⟩
  · have : (h + g' : ℝ) / 2 ^ 128 ≤ (1.008 * h + g') / 2 ^ 128 := by gcongr; linarith [Nat.cast_nonneg (α := ℝ) h]
    refine this.trans ?_
    rw [idealErr, add_assoc, add_assoc]; unfold rare; exact le_add_of_nonneg_right (by positivity)
end Vrf.Symmetric.AsconVrf
