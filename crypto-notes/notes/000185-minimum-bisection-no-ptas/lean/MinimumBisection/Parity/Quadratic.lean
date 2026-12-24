import MinimumBisection.Background.BitDegree

/-!
# Quadratic functions (Section 7.1)

A block of the first system has one bit for each quadratic Boolean function of a symbol. An honest block is the table of
evaluation at the symbol. Among the linear forms on quadratic functions, the evaluations stand out because they vanish
most often on a random product of two affine functions.
-/

noncomputable section

namespace MinimumBisection

open Finset
open Complexity (F2.eq_zero_or_one F2.mul_self F2.eq_one_of_ne_zero)

variable (V : Type) [AddCommGroup V] [Module (ZMod 2) V]

/-- The Boolean functions of degree at most `d`: the Reed–Muller code. -/
def reedMuller (d : ℕ) : Submodule (ZMod 2) (V → ZMod 2) := lowDegreeIn (fun z (φ : Form V) => φ z) d

/-- The affine Boolean functions. -/
abbrev Aff : Type := reedMuller V 1

/-- The quadratic Boolean functions. -/
abbrev Quad : Type := reedMuller V 2

variable {V} {d : ℕ}

instance : One (reedMuller V d) := ⟨⟨fun _ => 1, HasDegreeLEIn.const 1⟩⟩

@[simp] theorem reedMuller_one_apply (z : V) : (1 : reedMuller V d).1 z = 1 := rfl

/-- Evaluation at a point. -/
def ev (z : V) : Form (reedMuller V d) := LinearMap.proj z ∘ₗ (reedMuller V d).subtype

@[simp] theorem ev_apply (z : V) (p : reedMuller V d) : ev z p = p.1 z := rfl

theorem reedMuller_one_ne_zero : (1 : reedMuller V d) ≠ 0 := fun h => one_ne_zero (α := ZMod 2) (congrArg (ev 0) h)

namespace Aff

/-- A linear form, as an affine function. -/
def ofForm : Form V →ₗ[ZMod 2] Aff V :=
  (LinearMap.ltoFun (ZMod 2) V (ZMod 2) (ZMod 2)).codRestrict _ fun φ => bitDegreeLE_iff.1 (.linear φ)

/-- The product of two affine functions. -/
def times (l : Aff V) : Aff V →ₗ[ZMod 2] Quad V :=
  (LinearMap.mulLeft (ZMod 2) l.1).restrict fun _ => HasDegreeLEIn.mul (d := 1) (e := 1) l.2

@[simp] theorem times_apply (l l' : Aff V) (z : V) : (times l l').1 z = l.1 z * l'.1 z := rfl

theorem times_comm (l l' : Aff V) : times l l' = times l' l := Subtype.ext (funext fun _ => mul_comm ..)

theorem times_self (l : Aff V) : times l l = times 1 l := Subtype.ext (funext fun z => by simp [F2.mul_self])

theorem apply_add_sub (l : Aff V) (a b c : V) : l.1 (a + b - c) = l.1 a + l.1 b - l.1 c := by
  have key {f : V → ZMod 2} {d : ℕ} (h : HasDegreeLEIn (fun z (φ : Form V) => φ z) f d) :
      d ≤ 1 → f (a + b - c) = f a + f b - f c := by
    induction h using HasDegreeLEIn.induction with
    | const => simp
    | add f g d _ _ hf hg => exact fun le => by simp only [hf le, hg le]; ring
    | mul_coord f d φ hf =>
      intro le
      obtain ⟨x, const⟩ := hasDegreeLEIn_zero_iff.1 (hf.mono (Nat.le_of_succ_le_succ le))
      simp only [const, map_add, map_sub]
      ring
  exact key l.2 le_rfl

theorem eq_of_times_eq_zero {l l' : Aff V} (h : times l l' = 0) : l = 0 ∨ l' = 0 ∨ l' = l + 1 := by
  have witness {l : Aff V} (h : l ≠ 0) : ∃ z, l.1 z ≠ 0 := not_forall.1 fun zero => h (Subtype.ext (funext zero))
  refine or_iff_not_imp_left.2 fun hl => or_iff_not_imp_left.2 fun hl' => Subtype.ext (funext fun z => ?_)
  obtain ⟨a, ha⟩ := witness hl
  obtain ⟨b, hb⟩ := witness hl'
  have vanish (z : V) : l.1 z * l'.1 z = 0 := congrArg (ev z) h
  -- If both functions vanished at `z`, then neither would vanish at `a + b - z`.
  have bits : ∀ a b z a' b' z' : ZMod 2, a ≠ 0 → b' ≠ 0 → a * a' = 0 → b * b' = 0 → z * z' = 0 →
      (a + b - z) * (a' + b' - z') = 0 → z' = z + 1 := by decide
  exact bits _ _ _ _ _ _ ha hb (vanish a) (vanish b) (vanish z) (by simpa only [apply_add_sub] using vanish (a + b - z))

end Aff

open Aff (times)

variable [Finite V]

theorem pr_eq_le (hd : 1 ≤ d) (p : reedMuller V d) : (unif (reedMuller V d)).pr (· = p) ≤ 1 / Nat.card V := by
  have large : Nat.card V ≤ Nat.card (reedMuller V d) := card_form.ge.trans <|
    Nat.card_le_card_of_injective (fun φ : Form V => ⟨φ, bitDegreeLE_iff.1 ((BitDegreeLE.linear φ).mono hd)⟩)
      fun _ _ h => DFunLike.coe_injective (congrArg Subtype.val h)
  exact (mass_unif' p).trans_le (one_div_le_one_div_of_le (mod_cast Nat.card_pos) (mod_cast large))

theorem pr_times_eq_zero_le :
    ((unif (Aff V)).ex fun l => (unif (Aff V)).pr fun l' => times l l' = 0) ≤ 3 * (1 / Nat.card V) := by
  classical
  have single := pr_eq_le (V := V) le_rfl
  refine (Law.ex_le_add_pr _ (bad := (· = 0)) (c := 2 * (1 / Nat.card V))
    (by linarith [(Law.pr_nonneg _ _).trans (single 0)]) (fun _ => Law.pr_le_one ..) fun l hl => ?_).trans
    (by linarith [single 0])
  exact (Law.pr_le_add _ fun l' h => (Aff.eq_of_times_eq_zero h).resolve_left hl).trans
    (by linarith [single 0, single (l + 1)])

/-- The probability that `y` is 1 on the product of two random affine functions. -/
def onProducts (y : Form (Quad V)) : ℝ := (unif (Aff V)).ex fun l => (unif (Aff V)).pr fun l' => y (times l l') = 1

theorem onProducts_eq (y : Form (Quad V)) :
    onProducts y = (1 - (unif (Aff V)).pr fun l => ∀ l', y (times l l') = 0) / 2 := by
  classical
  have row (l : Aff V) :
      ((unif (Aff V)).pr fun l' => y (times l l') = 1) = if ∀ l', y (times l l') = 0 then 0 else 1 / 2 := by
    split_ifs with h
    · exact Law.pr_eq_zero _ fun l' => by simp [h l']
    · exact pr_form_eq_one (y := y ∘ₗ times l) fun zero => h (DFunLike.congr_fun zero)
  rw [onProducts, Law.ex_congr _ row, Law.ex_ite]
  ring

/-- **Lemma 7.3**, first half. -/
theorem onProducts_ev (z : V) : onProducts (ev z) = 1 / 4 := by
  have kernel (l : Aff V) : (∀ l', ev z (times l l') = 0) ↔ ¬ev z l = 1 := by
    rcases F2.eq_zero_or_one (l.1 z) with h | h
    · simp [h]
    · exact iff_of_false (fun zero => by simpa [h] using zero 1) (not_not.2 h)
  rw [onProducts_eq, Law.pr_congr _ kernel, Law.pr_not,
    pr_form_eq_one fun zero => one_ne_zero (α := ZMod 2) (DFunLike.congr_fun zero 1)]
  norm_num

/-- A nonzero linear form that respects products is an evaluation. -/
theorem exists_eq_ev {y : Form (Quad V)} (ne : y ≠ 0) (mul : ∀ l l', y (times l l') = y (times 1 l) * y (times 1 l')) :
    ∃ z, y = ev z := by
  obtain ⟨z, hz⟩ := (Module.evalEquiv (ZMod 2) V).surjective (y ∘ₗ times 1 ∘ₗ Aff.ofForm)
  have linear (φ : Form V) : y (times 1 (Aff.ofForm φ)) = φ z := (DFunLike.congr_fun hz φ).symm
  have key {f : V → ZMod 2} {d : ℕ} (h : HasDegreeLEIn (fun z (φ : Form V) => φ z) f d) :
      ∀ le : d ≤ 2, y ⟨f, h.mono le⟩ = y 1 * f z := by
    induction h using HasDegreeLEIn.induction with
    | const a d =>
      rcases F2.eq_zero_or_one a with rfl | rfl
      exacts [fun _ => (map_zero y).trans (mul_zero _).symm, fun _ => (mul_one _).symm]
    | add f g d _ _ hf hg => exact fun le => by rw [mul_add, ← hf le, ← hg le, ← map_add]; rfl
    | mul_coord f d φ hf ih =>
      intro le
      refine (mul ⟨f, hf.mono (Nat.le_of_succ_le_succ le)⟩ (Aff.ofForm φ)).trans ?_
      rw [linear, ← mul_assoc, ← ih (Nat.le_of_succ_le le)]
      exact congrArg (y · * φ z) (Subtype.ext (funext fun _ => one_mul _))
  have all (p : Quad V) : y p = y 1 * p.1 z := key p.2 le_rfl
  have one : y 1 = 1 := F2.eq_one_of_ne_zero fun zero => ne (LinearMap.ext fun p => by rw [all, zero, zero_mul]; rfl)
  exact ⟨z, LinearMap.ext fun p => by rw [all, one, one_mul, ev_apply]⟩

/-- **Lemma 7.3**, second half. If `y` fails to respect the product of `l₁` and `l₂`, then the bilinear form `y (l l')`
has rank two on their span. -/
theorem le_onProducts {y : Form (Quad V)} (ne : y ≠ 0) (h : ¬∃ z, y = ev z) : 3 / 8 ≤ onProducts y := by
  obtain ⟨l₁, l₂, fails⟩ : ∃ l₁ l₂, y (times l₁ l₂) ≠ y (times 1 l₁) * y (times 1 l₂) := by
    by_contra! mul
    exact h (exists_eq_ev ne mul)
  let rows : Aff V →ₗ[ZMod 2] ZMod 2 × ZMod 2 := (y ∘ₗ times l₁).prod (y ∘ₗ times l₂)
  have onto : Function.Surjective rows := fun w => by
    have row₁ : rows l₁ = (y (times 1 l₁), y (times l₁ l₂)) := by rw [← Aff.times_self, Aff.times_comm l₁ l₂]; rfl
    have row₂ : rows l₂ = (y (times l₁ l₂), y (times 1 l₂)) := by rw [← Aff.times_self]; rfl
    have span : ∀ a b c u v : ZMod 2, c ≠ a * b →
        0 = (u, v) ∨ (a, c) = (u, v) ∨ (c, b) = (u, v) ∨ (a, c) + (c, b) = (u, v) := by decide
    have := span _ _ _ w.1 w.2 fails
    rw [← row₁, ← row₂, ← map_add, ← map_zero rows] at this
    rcases this with h | h | h | h <;> exact ⟨_, h⟩
  have small : ((unif (Aff V)).pr fun l => ∀ l', y (times l l') = 0) ≤ 1 / 4 := calc
    _ ≤ (unif (Aff V)).pr fun l => rows l = 0 := Law.pr_mono _ fun l zero =>
      Prod.ext ((congrArg y (Aff.times_comm ..)).trans (zero l₁)) ((congrArg y (Aff.times_comm ..)).trans (zero l₂))
    _ = 1 / 4 := (pr_eq_of_unif (law_of_surjective rows.toAddMonoidHom onto) 0).trans (by norm_num)
  linarith [onProducts_eq y]

end MinimumBisection
