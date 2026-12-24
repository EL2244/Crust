import EvaluationWithoutOT.OneOracle.Machines.PolyTime
import EvaluationWithoutOT.Background.Numbers

/-! # Simple facts about efficiency and concrete security -/

noncomputable section
namespace EvaluationWithoutOT
open Complexity Shared Filter

variable {α β γ Z : Type} [Coded α] [Coded β] [Coded γ] [Coded Z] {O : Oracle} {m : Model} {f : ℕ → α → β}

theorem superpolynomial_pow {e : ℕ → ℕ} (grows : Tendsto e atTop atTop) :
    Superpolynomial fun κ => κ ^ e κ := fun c => by
  filter_upwards [grows.eventually_ge_atTop c, eventually_ge_atTop 1] with κ le pos
  exact Nat.pow_le_pow_right pos le

/-! ## Efficient functions -/

theorem WithAdvice.comp [Readable β] {s : ℕ → ℕ} {φ : γ → α} (h : WithAdvice O s f) (hφ : PolyTime φ) :
    WithAdvice O s fun κ x => f κ (φ x) := by
  obtain ⟨g, advice, hg, h⟩ := h
  exact ⟨fun p => g (p.1, p.2.1, φ p.2.2), advice,
    polyTimeWith_precomp (φ := fun p : ℕ × BitString × γ => (p.1, p.2.1, φ p.2.2)) hg (by polytime),
    fun κ => ⟨(h κ).1, fun x => (h κ).2 _⟩⟩

namespace Efficient

theorem comp [Readable β] {φ : γ → α} (h : Efficient m O f) (hφ : PolyTime φ) : Efficient m O fun κ x => f κ (φ x) :=
  match m, h with
  | .uniform, h => WithAdvice.comp h hφ
  | .nonuniform, ⟨s, hs, h⟩ => ⟨s, hs, h.comp hφ⟩

theorem nonuniform (h : Efficient m O f) : Efficient .nonuniform O f :=
  match m, h with
  | .uniform, h => ⟨_, .const 0, h⟩
  | .nonuniform, h => h

theorem of_uniform (h : Efficient .uniform O f) : ∀ m, Efficient m O f
  | .uniform => h
  | .nonuniform => Efficient.nonuniform h

/-- One of the adversaries `A (0, ·), A (1, ·), …`. -/
theorem index [Readable β] {A : ℕ → ℕ × α → β} (h : Efficient m O A) (i : ℕ) : Efficient m O fun κ x => A κ (i, x) :=
  h.comp (φ := fun x => (i, x)) (by polytime)

/-- An adversary who looks only at the messages. -/
theorem messages [Readable β] {A : ℕ → View → β} (h : Efficient m O A) : Efficient m O fun κ t => A κ ⟨[], [], t⟩ :=
  h.comp (φ := fun t => ⟨[], [], t⟩) (by polytime)

/-- An adversary need not use its coins. -/
theorem adversary [Readable β] (h : Efficient m O f) : EfficientAdversary m O fun κ => .pure (f κ) :=
  ⟨0, fun κ x => f κ x.2, h.comp (φ := Prod.snd) PTime.self.snd.polyTime, fun _ => (Law.map_const _ _).symm⟩

/-- A number that is computed in unary is polynomially bounded. -/
theorem polyBounded {n : ℕ → ℕ} (h : Efficient m O fun κ (_ : Unit) => n κ) : PolyBounded n := by
  obtain ⟨s, hs, g, advice, ⟨M, hM, rfl, c, short⟩, h⟩ := h.nonuniform
  obtain ⟨b, hb, out⟩ := exists_output_bound hM.output
  let size (κ : ℕ) := 2 * κ + 4 * s κ + codeLength () + 4
  refine (hb.comp (g := fun κ => size κ + (size κ + 1) ^ c + 1) (by dsimp only [size]; fun_prop)).mono fun κ => ?_
  have input : codeLength (κ, advice κ, ()) ≤ size κ := by
    have := codeLength_bitString (h κ).1
    simp only [codeLength_mk, codeLength_unary, size]
    omega
  have answers := (short (κ, advice κ, ())).trans (Nat.pow_le_pow_left (Nat.add_le_add_right input 1) c)
  have := out ((κ, advice κ, ()), M.answers O (κ, advice κ, ()) (M.rounds (κ, advice κ, ())))
    (size κ + (size κ + 1) ^ c + 1) (by rw [codeLength_mk]; omega)
  have e : n κ = M.output _ _ := (h κ).2 ()
  rw [codeLength_unary] at this
  dsimp only at this
  omega

end Efficient

theorem EfficientAdversary.nonuniform {A : ℕ → Law (α → β)} (h : EfficientAdversary m O A) :
    EfficientAdversary .nonuniform O A :=
  let ⟨c, f, hf, e⟩ := h
  ⟨c, f, hf.nonuniform, e⟩

theorem Protocol.IsEfficient.of_uniform {P : ℕ → Protocol Z} (h : Protocol.IsEfficient .uniform O P) (m : Model) :
    Protocol.IsEfficient m O P :=
  ⟨.of_uniform h.rounds m, .of_uniform h.length m, .of_uniform h.say m, .of_uniform h.output m⟩

/-! ## Concrete security -/

namespace WithSecurity
variable {T : ℕ → ℕ} {P P' : ℕ → Law (α → β) → ℝ → Prop}

theorem mono (h : WithSecurity O T P) (imp : ∀ᶠ κ in atTop, ∀ A ε, 0 ≤ ε → P κ A ε → P' κ A ε) : WithSecurity O T P' :=
  fun g hg => (h g hg).imp fun c hc => (hc.and imp).mono fun κ hκ advice coins =>
    hκ.2 _ _ (by positivity) (hκ.1 advice coins)

/-- Finitely many claims hold together. -/
theorem all {J : Type} [Finite J] {P : J → ℕ → Law (α → β) → ℝ → Prop} (h : ∀ j, WithSecurity O T (P j))
    (mono : ∀ j κ A ε ε', ε ≤ ε' → P j κ A ε → P j κ A ε') : WithSecurity O T fun κ A ε => ∀ j, P j κ A ε := by
  intro g hg
  choose c hc using fun j => h j g hg
  obtain ⟨d, le⟩ := Finite.exists_le c
  refine ⟨d, ?_⟩
  filter_upwards [eventually_all.2 hc, eventually_ge_atTop 1] with κ all pos advice coins j
  have : (1 : ℝ) ≤ advice.length + coins + κ := mod_cast le_add_left pos
  exact mono _ _ _ _ _ (by gcongr; exact le j) (all j advice coins)

/-- If the security is superpolynomial, then an efficient adversary has negligible advantage. -/
theorem efficient (h : WithSecurity O T P) (hT : Superpolynomial T) (mono : ∀ κ A ε ε', ε ≤ ε' → P κ A ε → P κ A ε')
    {A : ℕ → Law (α → β)} (hA : EfficientAdversary m O A) (d : ℕ) : ∀ᶠ κ : ℕ in atTop, P κ (A κ) (1 / (κ : ℝ) ^ d) := by
  obtain ⟨n, f, ⟨s, hs, g, advice, hg, hf⟩, eA⟩ := hA.nonuniform
  obtain ⟨c, hc⟩ := h g hg
  have poly : PolyBounded fun κ => (s κ + (κ ^ n + n) + κ) ^ c * κ ^ d := by fun_prop
  filter_upwards [hc, hT.eventually_gt poly, eventually_gt_atTop 0] with κ hc large _
  have : 0 < T κ := large.pos
  have le : ((advice κ).length + (κ ^ n + n) + κ) ^ c * κ ^ d ≤ T κ := by grw [(hf κ).1, large]
  simp only [eA, (hf κ).2]
  refine mono _ _ _ _ ?_ (hc (advice κ) (κ ^ n + n))
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  exact_mod_cast le

end WithSecurity
end EvaluationWithoutOT
