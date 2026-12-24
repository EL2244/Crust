import PolynomialFactoring.Linear.Forms

/-!
# Counting the forms (Lemma 14.2)

As in Schur's lemma, any two nonzero invariant forms differ by an invariant map: `α x y = β x (φ y)`. We call `φ y` the
*twist* of `y`. It is unique only up to a definable vector, so it is treated as a relation.

The paper makes these maps into a field. Here the same two facts are proved without the field: there are few forms
(`card_forms_le`), and if a new one appears, their number at least squares (`card_forms_sq_le`). So new forms appear at
most `log log n` times.
-/

noncomputable section

namespace PolynomialFactoring.Coloring

open Classical Finset

variable {Ω V B C : Type} [Fintype Ω] [AddCommGroup V] [Coding Ω V] [Coding Ω B] [Coding Ω C] {ℓ : ℕ} [Fact ℓ.Prime]
  (M : Coloring Ω)

local notation "n" => size Ω
local notation "K" => slack Ω
local notation "N" => (Fintype.card V : ℝ)

/-- `z` is to the form `β` what `y` is to the form `α`. -/
def Twist (b : B) (α β : V →+ V →+ ZMod ℓ) (y z : V) : Prop :=
  y ∈ M.core V b ∧ z ∈ M.core V b ∧ ∀ x ∈ M.core V b, α x y = β x z

variable {M} {b : B} {c : C} {α β γ : V →+ V →+ ZMod ℓ} {x y y' z z' : V}

theorem Twist.symm (h : M.Twist b α β y z) : M.Twist b β α z y := ⟨h.2.1, h.1, fun x hx => (h.2.2 x hx).symm⟩

theorem Twist.sub (h : M.Twist b α β y z) (h' : M.Twist b α β y' z') : M.Twist b α β (y - y') (z - z') :=
  ⟨sub_mem h.1 h'.1, sub_mem h.2.1 h'.2.1, fun x hx => by rw [map_sub, map_sub, h.2.2 x hx, h'.2.2 x hx]⟩

variable (M V ℓ) in
theorem card_forms_eq_one_or [Fintype V] (b : B) :
    #(M.forms V ℓ b) = 1 ∨ ∃ β : V →+ V →+ ZMod ℓ, M.IsForm b β ∧ ¬ M.Vanishes b β := by
  refine or_iff_not_imp_right.2 fun none =>
    card_eq_one.2 ⟨_, eq_singleton_iff_unique_mem.2 ⟨isForm_zero.mem_forms, fun _ h => ?_⟩⟩
  obtain ⟨β, hβ, rfl⟩ := mem_forms.1 h
  exact onCore_eq_iff.2 (by_contra fun k => none ⟨β, hβ, k⟩)

variable [M.Hides V] [M.Short 220 B] [M.Short 220 C]

theorem invariant_twist (hα : M.IsForm b α) (hβ : M.IsForm b β) :
    M.Invariant b fun p : V × V => M.Twist b α β p.1 p.2 := by
  obtain ⟨f, hf, ef⟩ := hα
  obtain ⟨g, hg, eg⟩ := hβ
  refine Invariant.congr
    (f := fun p : V × V => p.1 ∈ M.core V b ∧ p.2 ∈ M.core V b ∧ ∀ x ∈ M.core V b, f x p.1 = g x p.2)
    (by invariant) fun p => propext <| and_congr_right fun hy => and_congr_right fun hz => ?_
  exact forall₂_congr fun x hx => by rw [ef x hx _ hy, eg x hx _ hz]

variable [Fintype V]

/-! ## Twists exist and are nearly unique -/

theorem Twist.determines_sub (h : M.Twist b α β y z) (h' : M.Twist b α β y z') (hβ : M.IsForm b β)
    (nonzero : ¬ M.Vanishes b β) : M.Determines b (z - z') :=
  hβ.determines nonzero ⟨sub_mem h.2.1 h'.2.1, fun x hx => by rw [map_sub, ← h.2.2 x hx, ← h'.2.2 x hx, sub_self]⟩

theorem Twist.determines (h : M.Twist b α β y z) (hα : M.IsForm b α) (hβ : M.IsForm b β) (nonzero : ¬ M.Vanishes b β) :
    M.Determines (y, b) z := by
  refine ⟨fun z' same => same.eq_of_determines ?_⟩
  have h' : M.Twist b α β y z' := (invariant_twist hα hβ (a := (y, z)) (a' := (y, z')) (by rearrange same)).mp h
  have named := h.determines_sub h' hβ nonzero
  simpa using (by determined : M.Determines (z, y, b) (z - (z - z')))

/-- No invariant form can tell two twists of one vector apart. -/
theorem Twist.apply_eq (h : M.Twist b α β y z) (h' : M.Twist b α β y z') (hβ : M.IsForm b β)
    (nonzero : ¬ M.Vanishes b β) (finer : M.Determines c b) (hγ : M.IsForm c γ) (hx : x ∈ M.core V c)
    (hz : z ∈ M.core V c) (hz' : z' ∈ M.core V c) : γ x z = γ x z' :=
  sub_eq_zero.1 <| map_sub (γ x) z z' ▸
    hγ.apply_eq_zero (sub_mem hz hz') (finer.trans (h.determines_sub h' hβ nonzero)) x hx

/-- There are about `n²` pairs `(y, z)` and only about `n` functionals `α · y - β · z`, so many pairs are twists. -/
theorem exists_generic_twist (α β : V →+ V →+ ZMod ℓ) (finer : M.Determines c b) :
    ∃ y z, z ∈ M.core V c ∧ M.Twist b α β y z ∧ 0 < M.rk (y, z) c := by
  let H : Finset V := {x | x ∈ M.core V c}
  let Γ := {p ∈ H ×ˢ H | M.Twist b α β p.1 p.2}
  let Φ (p : V × V) : AddChar V ℂ := (ψ).compAddMonoidHom (α.flip p.1 - β.flip p.2)
  have count : #(H ×ˢ H) ≤ #Γ * Fintype.card V := by
    refine (card_le_mul_card_image (f := Φ) _ #Γ fun _ h => ?_).trans
      (Nat.mul_le_mul_left _ ((card_le_univ _).trans AddChar.card_eq.le))
    obtain ⟨q, hq, rfl⟩ := mem_image.1 h
    refine card_le_card_of_injOn (· - q) (fun p hp => ?_) sub_left_injective.injOn
    simp only [Γ, H, mem_coe, mem_filter, mem_product, mem_univ, true_and, Prod.fst_sub, Prod.snd_sub] at hp hq ⊢
    have mem := And.intro (sub_mem hp.1.1 hq.1) (sub_mem hp.1.2 hq.2)
    refine ⟨mem, finer.core_le mem.1, finer.core_le mem.2, fun x _ => ?_⟩
    have : α x p.1 - β x p.2 = α x q.1 - β x q.2 := ZMod.injective_stdAddChar (DFunLike.congr_fun hp.2 x)
    rw [map_sub, map_sub]
    linear_combination this
  have many : K * n ^ 0 < #Γ := by
    have K0 := M.slack_pos
    have N0 : 0 < N := Nat.cast_pos.2 Fintype.card_pos
    have count : (#H : ℝ) * #H ≤ #Γ * N := by rw [card_product] at count; exact_mod_cast count
    refine lt_of_mul_lt_mul_right (a := K ^ 2 * N) ?_ (by positivity)
    calc _ = K ^ 3 * N := by ring
      _ < N * N := mul_lt_mul_of_pos_right (M.slack_pow_lt_card V 3) N0
      _ ≤ K * #H * (K * #H) := mul_self_le_mul_self N0.le (M.dense_core V c)
      _ = K ^ 2 * (#H * #H) := by ring
      _ ≤ K ^ 2 * (#Γ * N) := mul_le_mul_of_nonneg_left count (sq_nonneg _)
      _ = _ := by ring
  obtain ⟨⟨y, z⟩, mem, generic⟩ := M.exists_lt_rk c many
  simp only [Γ, H, mem_filter, mem_product, mem_univ, true_and] at mem
  exact ⟨y, z, mem.1.2, mem.2, generic⟩

/-- Every vector has a twist, since the vectors that have one form an invariant subgroup of rank one. -/
theorem exists_twist (hα : M.IsForm b α) (hβ : M.IsForm b β) (nonzero : ¬ M.Vanishes b β) (finer : M.Determines c b) :
    ∀ y ∈ M.core V c, ∃ z ∈ M.core V c, M.Twist b α β y z := by
  obtain ⟨y, z, hz, twist, generic⟩ := exists_generic_twist α β finer
  have := twist.determines hα hβ nonzero
  exact Invariant.core_le (g := y) (by invariant [invariant_twist hα hβ])
    (fun y y' ⟨z, hz, k⟩ ⟨z', hz', k'⟩ => ⟨z - z', sub_mem hz hz', k.sub k'⟩)
    ⟨z, hz, twist⟩ (by ranks only [generic, M.rk_le_one y c])

/-! ## The number of forms -/

variable (M V ℓ) in
/-- There are few forms, since a form is known from the twist of one generic vector. -/
theorem card_forms_le (b : B) : #(M.forms V ℓ b) ≤ K := by
  rcases M.card_forms_eq_one_or V ℓ b with one | ⟨β, hβ, nonzero⟩
  · simpa [one] using M.one_lt_slack.le
  obtain ⟨y, hy, generic⟩ := M.exists_generic_core V b
  choose! α hα e using fun f (h : f ∈ M.forms V ℓ b) => mem_forms.1 h
  choose! z _ twist using fun f h => exists_twist (hα f h) hβ nonzero (.refl M b) y hy
  rw [← card_image_of_injOn (f := z) fun f hf f' hf' same => ?_]
  · exact card_le_of_determines (forall_mem_image.2 fun f h => (twist f h).determines (hα f h) hβ nonzero)
  refine (e f hf).symm.trans (Eq.trans (vanishes_sub_iff.1 (by_contra fun differ => ?_)) (e f' hf'))
  have kernel : M.InKernel b (α f - α f') y :=
    ⟨hy, fun x hx => by simp [(twist f hf).2.2 x hx, (twist f' hf').2.2 x hx, same]⟩
  have := (((hα f hf).sub (hα f' hf')).determines differ kernel).rk_eq_zero
  omega

variable (V ℓ) in
/-- No form is lost when more is fixed. -/
theorem Determines.card_forms_le (finer : M.Determines c b) : #(M.forms V ℓ b) ≤ #(M.forms V ℓ c) := by
  choose! α hα e using fun f (h : f ∈ M.forms V ℓ b) => mem_forms.1 h
  refine card_le_card_of_injOn (fun f => M.onCore c (α f)) (fun f h => ((hα f h).mono finer).mem_forms)
    fun f hf f' hf' equal => (e f hf).symm.trans (Eq.trans ?_ (e f' hf'))
  exact vanishes_sub_iff.1 (((hα f hf).sub (hα f' hf')).vanishes_of_finer finer (vanishes_sub_iff.2 equal))

variable [Module (ZMod ℓ) V]

/-- A form can be composed with a twist. -/
theorem IsForm.exists_twisted (hγ : M.IsForm c γ) (hα : M.IsForm b α) (hβ : M.IsForm b β) (nonzero : ¬ M.Vanishes b β)
    (finer : M.Determines c b) : ∃ γ', M.IsForm c γ' ∧
      ∀ x ∈ M.core V c, ∀ y ∈ M.core V c, ∀ z ∈ M.core V c, M.Twist b α β y z → γ' x y = γ x z := by
  obtain ⟨φ, on, -⟩ := exists_selection ℓ <|
    subgroupOf (g := 0) (fun p : V × V => p.2 ∈ M.core V c ∧ M.Twist b α β p.1 p.2)
      ⟨zero_mem _, zero_mem _, zero_mem _, by simp⟩ fun _ _ k k' => ⟨sub_mem k.1 k'.1, k.2.sub k'.2⟩
  have chosen (y) (hy : y ∈ M.core V c) : φ y ∈ M.core V c ∧ M.Twist b α β y (φ y) :=
    let ⟨z, h⟩ := exists_twist hα hβ nonzero finer y hy
    on y z h
  have value (x) (hx : x ∈ M.core V c) (y) (hy : y ∈ M.core V c) (z) (hz : z ∈ M.core V c) (h : M.Twist b α β y z) :
    γ x (φ y) = γ x z := (chosen y hy).2.apply_eq h hβ nonzero finer hγ hx (chosen y hy).1 hz
  obtain ⟨f, hf, e⟩ := hγ
  refine ⟨γ.compl₂ φ, ⟨fun x y => epsilon fun v => ∃ z ∈ M.core V c, M.Twist b α β y z ∧ f x z = v,
    by invariant [invariant_twist hα hβ], fun x hx y hy => ?_⟩, value⟩
  obtain ⟨z, hz, twist, equal⟩ := epsilon_spec (p := fun v => ∃ z ∈ M.core V c, M.Twist b α β y z ∧ f x z = v)
    ⟨_, φ y, (chosen y hy).1, (chosen y hy).2, rfl⟩
  exact ((value x hx y hy z hz twist).trans (e x hx z hz)).trans equal

variable (M) in
/-- `γ` is invariant over `c`, and is not the restriction of a form that is invariant over `b`. -/
structure IsNewForm (b : B) (c : C) (γ : V →+ V →+ ZMod ℓ) : Prop where
  isForm : M.IsForm c γ
  new : ∀ α, M.IsForm b α → M.onCore c α ≠ M.onCore c γ

/-- If a new form, composed with the twist by `α`, is an old form `δ`, then `α` and `δ` are zero. For a nonzero twist
could be undone, and the new form would be old. -/
theorem IsNewForm.vanishes {δ : V →+ V →+ ZMod ℓ} (hγ : M.IsNewForm b c γ) (hδ : M.IsForm b δ) (hα : M.IsForm b α)
    (hβ : M.IsForm b β) (nonzero : ¬ M.Vanishes b β) (finer : M.Determines c b)
    (equal : ∀ y ∈ M.core V c, ∃ z ∈ M.core V c, M.Twist b α β y z ∧ ∀ x ∈ M.core V c, δ x y = γ x z) :
    M.Vanishes b δ ∧ M.Vanishes b α := by
  have zero : M.Vanishes b α := by
    by_contra k
    obtain ⟨old, isOld, back⟩ := hδ.exists_twisted hβ hα k (.refl M b)
    refine hγ.new old isOld (onCore_eq_iff.2 fun x hx z hz => ?_)
    obtain ⟨y, hy, twist⟩ := exists_twist hβ hα k finer z hz
    obtain ⟨z', hz', twist', equal⟩ := equal y hy
    rw [back x (finer.core_le hx) z twist.1 y twist.2.1 twist, equal x hx]
    exact twist'.apply_eq twist.symm hβ nonzero finer hγ.isForm hx hz' hz
  refine ⟨hδ.vanishes_of_finer finer fun x hx y hy => ?_, zero⟩
  obtain ⟨z, hz, twist, equal⟩ := equal y hy
  have trivial : M.Twist b α β y 0 := ⟨twist.1, zero_mem _, fun x hx => (zero x hx y twist.1).trans (map_zero _).symm⟩
  rw [equal x hx, twist.apply_eq trivial hβ nonzero finer hγ.isForm hx hz (zero_mem _), map_zero]

/-- **A new form squares the number of forms.** An old form, minus the new one composed with the twist by another old
form, is a different form for each pair of old forms. -/
theorem IsNewForm.card_forms_sq_le (hγ : M.IsNewForm b c γ) (finer : M.Determines c b) :
    max 2 (#(M.forms V ℓ b) ^ 2) ≤ #(M.forms V ℓ c) := by
  have two : 1 < #(M.forms V ℓ c) :=
    one_lt_card.2 ⟨_, isForm_zero.mem_forms, _, hγ.isForm.mem_forms, hγ.new 0 isForm_zero⟩
  refine max_le two ?_
  rcases M.card_forms_eq_one_or V ℓ b with one | ⟨β, hβ, nonzero⟩
  · rw [one]; exact two.le
  choose! α hα e using fun f (h : f ∈ M.forms V ℓ b) => mem_forms.1 h
  choose! γ' hγ' value using fun f h => hγ.isForm.exists_twisted (hα f h) hβ nonzero finer
  rw [sq, ← card_product]
  refine card_le_card_of_injOn (fun p => M.onCore c (α p.1 - γ' p.2))
    (fun p h => (((hα _ (mem_product.1 h).1).mono finer).sub (hγ' _ (mem_product.1 h).2)).mem_forms) ?_
  rintro ⟨f, g⟩ h ⟨f', g'⟩ h' equal
  obtain ⟨hf, hg⟩ : f ∈ _ ∧ g ∈ _ := mem_product.1 h
  obtain ⟨hf', hg'⟩ : f' ∈ _ ∧ g' ∈ _ := mem_product.1 h'
  obtain ⟨first, second⟩ := hγ.vanishes ((hα f hf).sub (hα f' hf')) ((hα g hg).sub (hα g' hg')) hβ nonzero finer
    fun y hy => by
      obtain ⟨z, hz, k⟩ := exists_twist (hα g hg) hβ nonzero finer y hy
      obtain ⟨z', hz', k'⟩ := exists_twist (hα g' hg') hβ nonzero finer y hy
      refine ⟨z - z', sub_mem hz hz', ⟨k.1, sub_mem k.2.1 k'.2.1, fun x hx => by simp [k.2.2 x hx, k'.2.2 x hx]⟩,
        fun x hx => ?_⟩
      have := onCore_eq_iff.1 equal x hx y hy
      simp only [AddMonoidHom.sub_apply, map_sub, value g hg x hx y hy z hz k, value g' hg' x hx y hy z' hz' k']
        at this ⊢
      linear_combination this
  rw [← e f hf, ← e g hg, vanishes_sub_iff.1 first, vanishes_sub_iff.1 second, e f' hf', e g' hg']

end PolynomialFactoring.Coloring
