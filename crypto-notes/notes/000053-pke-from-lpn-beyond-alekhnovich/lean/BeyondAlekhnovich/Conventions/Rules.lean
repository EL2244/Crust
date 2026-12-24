import BeyondAlekhnovich.Conventions.Pseudorandom

/-!
# Masking, substitution and one-time pads (Lemma 9.1)

Most steps of the proof say that there is a random element of a certain form that is pseudorandom given some public
string. We write this as `CanLookUniform P`, where `P n π Y` says that `Y` has the form in question when the public
string is `π`. Nothing is claimed about how the element is sampled, since it will only ever be advice to a reduction. To
apply a rule one therefore has only to do algebra at one value of `n`.
-/

noncomputable section
namespace BeyondAlekhnovich
open Complexity Cryptography Filter Shared

/-- There is a random pair `(π, Y)` that always satisfies `P`, such that `Y` is pseudorandom given `π`. -/
def CanLookUniform {X V : ℕ → Type} [∀ n, Bits (X n)] [∀ n, Bits (V n)] [∀ n, Finite (V n)] [∀ n, Nonempty (V n)]
    (P : ∀ n, X n → V n → Prop) : Prop :=
  ∃ μ : ∀ n, Law (X n × V n), LooksUniformGiven μ ∧ ∀ᶠ n in atTop, ∀ x ∈ (μ n).support, P n x.1 x.2

namespace CanLookUniform

section
variable {X V : ℕ → Type} [∀ n, Bits (X n)] [∀ n, Bits (V n)] [∀ n, Finite (V n)] [∀ n, Nonempty (V n)]
  {P Q : ∀ n, X n → V n → Prop}

theorem mono (h : CanLookUniform P) (imp : ∀ᶠ n in atTop, ∀ π T, P n π T → Q n π T) : CanLookUniform Q :=
  let ⟨μ, looks, form⟩ := h
  ⟨μ, looks, (form.and imp).mono fun _ h x hx => h.2 _ _ (h.1 x hx)⟩

/-- It is enough to have the form except with negligible probability. -/
theorem of_negligible {μ : ∀ n, Law (X n × V n)} (h : LooksUniformGiven μ) {ε : ℕ → ℝ} (hε : Negligible ε)
    (rare : ∀ᶠ n in atTop, ((μ n).pr fun x => ¬P n x.1 x.2) ≤ ε n) : CanLookUniform P :=
  let ⟨ν, close, form⟩ := exists_indist_of_negligible (P := fun n (x : X n × V n) => P n x.1 x.2) hε rare
  ⟨ν, h.congr close, form⟩

end

variable {X : ℕ → Type} [∀ n, AddCommGroup (X n)] [∀ n, Module F2 (X n)] [∀ n, Bits (X n)] [hX : PolySpace X]
  {Y : ℕ → Type} [∀ n, AddCommGroup (Y n)] [∀ n, Module F2 (Y n)] [∀ n, Bits (Y n)] [hY : PolySpace Y]
  {V : ℕ → Type} [∀ n, AddCommGroup (V n)] [∀ n, Module F2 (V n)] [∀ n, Bits (V n)] [∀ n, Finite (V n)] [hV : PolySpace V]
  {W : ℕ → Type} [∀ n, AddCommGroup (W n)] [∀ n, Module F2 (W n)] [∀ n, Bits (W n)] [∀ n, Finite (W n)] [hW : PolySpace W]
  {P : ∀ n, X n → V n → Prop} {Q : ∀ n, Y n → W n → Prop}

omit [∀ n, Module F2 (X n)] in
/-- **Masking.** Pass to a function `f` of the public string, apply a surjective linear map `Λ` to the element, and add
a function `g` of the public string to it. -/
theorem mask (h : CanLookUniform P) (d : ℕ)
    (step : ∀ᶠ n in atTop, ∃ (f : X n → Y n) (g : X n → W n) (Λ : V n →ₗ[F2] W n), DegLE f d ∧ DegLE g d ∧
      Function.Surjective Λ ∧ ∀ π T, P n π T → Q n (f π) (Λ T + g π)) : CanLookUniform Q := by
  obtain ⟨μ, looks, form⟩ := h
  have (n : ℕ) : Nonempty {f : X n → Y n // DegLE f d} := ⟨⟨_, .const 0⟩⟩
  have (n : ℕ) : Nonempty {g : X n → W n // DegLE g d} := ⟨⟨_, .const 0⟩⟩
  obtain ⟨a, ha⟩ := (Filter.skolem
    (P := fun n (a : {f : X n → Y n // DegLE f d} × {g : X n → W n // DegLE g d} × (V n →ₗ[F2] W n)) =>
      Function.Surjective a.2.2 ∧ ∀ π T, P n π T → Q n (a.1.1 π) (a.2.2 T + a.2.1.1 π))).1
    (step.mono fun _ ⟨f, g, Λ, hf, hg, h⟩ => ⟨(⟨f, hf⟩, ⟨g, hg⟩, Λ), h⟩)
  refine ⟨_, looks.transform _ _ (fun n => (a n).2.2) (fun n => (a n).1.2) (fun n => (a n).2.1.2)
    (ha.mono fun _ => And.left), ?_⟩
  filter_upwards [form, ha] with n form ha y hy
  obtain ⟨x, hx, rfl⟩ := Law.mem_support_map.1 hy
  exact ha.2 _ _ (form x hx)

omit [∀ n, Module F2 (X n)] in
/-- Masking with nothing added. This covers permuting digits and omitting members. -/
theorem map (h : CanLookUniform P) (d : ℕ)
    (step : ∀ᶠ n in atTop, ∃ (f : X n → Y n) (Λ : V n →ₗ[F2] W n), DegLE f d ∧ Function.Surjective Λ ∧
      ∀ π T, P n π T → Q n (f π) (Λ T)) : CanLookUniform Q :=
  h.mask d (step.mono fun _ ⟨f, Λ, hf, onto, imp⟩ => ⟨f, fun _ => 0, Λ, hf, .const 0, onto, by simpa using imp⟩)

/-- **One-time pad.** Any secret `m` may be published after a fresh pseudorandom pad has been added to it. -/
theorem encrypt {R : ∀ n, X n × Y n × W n → V n → Prop} (h : CanLookUniform P) (pad : CanLookUniform Q)
    (step : ∀ᶠ n in atTop, ∀ π T, P n π T → ∃ m, ∀ π' p, Q n π' p → R n (π, π', p + m) T) : CanLookUniform R := by
  obtain ⟨μ, looks, form⟩ := h
  obtain ⟨ν, looks', form'⟩ := pad
  have := hX.linear; have := hY.linear; have := hW.linear
  let m (n : ℕ) (x : X n × V n) := Classical.epsilon fun m => ∀ π' p, Q n π' p → R n (x.1, π', p + m) x.2
  have hidden := looks'.one_time_pad μ m (f := fun n x y => ((x.1, y), x.2))
    fun x => polySize_of_affine fun n => by fun_prop
  refine ⟨_, .congr (.bind _ fun y _ => ?_) hidden, ?_⟩
  · exact (looks.transform (fun n π => (π, y n)) (fun _ _ => 0) (fun _ => .id) (fun _ => degLE_of_affine (by fun_prop))
      (fun _ => .const 0) (.of_forall fun _ => Function.surjective_id)).of_eq fun n => by simp
  · filter_upwards [form, form', step] with n form form' step z hz
    obtain ⟨x, hx, hz⟩ := Law.mem_support_bind.1 hz
    obtain ⟨y, hy, rfl⟩ := Law.mem_support_map.1 hz
    exact Classical.epsilon_spec (step _ _ (form x hx)) _ _ (form' y hy)

/-- **Rerandomization and substitution.** An array `H` that enters through a public linear map may be replaced by any
fresh pseudorandom array. -/
theorem subst {R : ∀ n, X n × Y n → V n → Prop} (h : CanLookUniform P) (fresh : CanLookUniform Q) {d : ℕ}
    (Λ : ∀ n, X n → W n →ₗ[F2] V n) (hΛ : ∀ n H, DegLE (fun π => Λ n π H) d)
    (step : ∀ᶠ n in atTop, ∀ π T, P n π T → ∃ H E, T = Λ n π H + E ∧ ∀ π' H', Q n π' H' → R n (π, π') (Λ n π H' + E)) :
    CanLookUniform R := by
  obtain ⟨μ, looks, form⟩ := h
  obtain ⟨ν, looks', form'⟩ := fresh
  have := hX.linear; have := hY.linear; have := hV.linear; have := hW.linear
  let H (n : ℕ) (x : X n × V n) := Classical.epsilon fun H =>
    ∃ E, x.2 = Λ n x.1 H + E ∧ ∀ π' H', Q n π' H' → R n (x.1, π') (Λ n x.1 H' + E)
  have hidden := looks'.one_time_pad μ (fun n x => -H n x) (f := fun n x y => ((x.1, y.1), x.2 + Λ n x.1 y.2))
    fun x => polySize_of_affine fun n => .prodMk (by fun_prop) (.add (.const _) (.linearMap _ IsAffine.id.snd))
  refine ⟨_, .congr (.bind _ fun y _ => ?_) hidden, ?_⟩
  · exact looks.transform (d := d + 1) (fun n π => (π, (y n).1)) (fun n π => Λ n π (y n).2) (fun _ => .id)
      (fun _ => (degLE_of_affine (by fun_prop)).mono (by omega)) (fun n => (hΛ n _).mono (by omega))
      (.of_forall fun _ => Function.surjective_id)
  · filter_upwards [form, form', step] with n form form' step z hz
    obtain ⟨x, hx, hz⟩ := Law.mem_support_bind.1 hz
    obtain ⟨y, hy, rfl⟩ := Law.mem_support_map.1 hz
    obtain ⟨E, hT, hR⟩ : ∃ E, x.2 = Λ n x.1 (H n x) + E ∧ _ := Classical.epsilon_spec (step _ _ (form x hx))
    have same : x.2 + Λ n x.1 (y.2 + -H n x) = Λ n x.1 y.2 + E := by
      rw [hT, map_add, map_neg]
      abel
    exact same ▸ hR _ _ (form' y hy)

end CanLookUniform

end BeyondAlekhnovich
