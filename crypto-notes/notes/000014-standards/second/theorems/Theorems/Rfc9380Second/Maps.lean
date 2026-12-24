import Standards.Rfc9380Second
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Tactic.ComputeDegree
import Theorems.Field
import Theorems.Rfc9380Second.Spec

/-! The functions of sections 4 and 6 give the one value that the relations allow. -/
namespace Standards.Rfc9380Second
open Entries Spec Polynomial

variable {F : Type} [Field F] [DecidableEq F] [Entries F] [Fact (p F).Prime] [Algebra (ZMod (p F)) F]

/-- 2.1: the entries are the coordinates in the basis `β`. -/
structure Lawful (β : Module.Basis (Fin (m F)) (ZMod (p F)) F) : Prop where
  three_lt : 3 < p F
  entry : ∀ x i, (entry x i).toZMod = β.repr x i
  element : ∀ e i, Entries.entry (element e : F) i = e i

namespace Lawful
variable {β : Module.Basis (Fin (m F)) (ZMod (p F)) F} (h : Lawful β) {sqrt : F → F} {A B Z J K u x y : F}
include h

omit [DecidableEq F]

theorem finite : Finite F := have := h; have := Module.Finite.of_basis β; Module.finite_of_finite (ZMod (p F))

theorem card : Nat.card F = q F := by
  have := h.finite; have := Fintype.ofFinite F
  simpa [q] using Module.card_fintype β

theorem ringChar_eq : ringChar F = p F :=
  have := h; have := charP_of_injective_algebraMap (algebraMap (ZMod (p F)) F).injective (p F)
  ringChar.eq F _

theorem two_ne : (2 : F) ≠ 0 := Ring.two_ne_zero (by rw [h.ringChar_eq]; have := h.three_lt; omega)

theorem three_ne : (3 : F) ≠ 0 := fun e => by
  have := Nat.le_of_dvd (by decide) ((ringChar.spec F 3).1 (by exact_mod_cast e))
  have := h.three_lt; have := h.ringChar_eq; omega

/-- Euler's criterion. -/
theorem euler (hx : x ≠ 0) : IsSquare x ∧ x ^ (q F / 2) = 1 ∨ ¬IsSquare x ∧ x ^ (q F / 2) = -1 := by
  have := h.finite; have := Fintype.ofFinite F
  have hc : ringChar F ≠ 2 := by rw [h.ringChar_eq]; have := h.three_lt; omega
  have h1 := FiniteField.isSquare_iff hc hx
  have h2 := FiniteField.pow_dichotomy hc hx
  have : (-1 : F) ≠ 1 := fun e => h.two_ne (by linear_combination -e)
  rw [← Nat.card_eq_fintype_card, h.card] at h1 h2
  grind

theorem odd_q : q F % 2 = 1 ∧ 3 < q F := by
  have := h.three_lt; have := h.finite
  have : 1 < q F := h.card ▸ Finite.one_lt_card
  have hm : m F ≠ 0 := fun e => by simp [q, e] at this
  exact ⟨Nat.odd_iff.1 (((Fact.out : (p F).Prime).odd_of_ne_two (by omega)).pow),
    lt_of_lt_of_le h.three_lt (Nat.le_self_pow hm _)⟩

theorem isSquare_mul (hx : ¬IsSquare x) (hy : ¬IsSquare y) : IsSquare (x * y) := by
  have hx0 : x ≠ 0 := by rintro rfl; simp at hx
  have hy0 : y ≠ 0 := by rintro rfl; simp at hy
  have : (-1 : F) ≠ 1 := fun e => h.two_ne (by linear_combination -e)
  have := h.euler hx0; have := h.euler hy0; have := h.euler (mul_ne_zero hx0 hy0)
  rw [mul_pow] at this
  grind

theorem inv0_eq (x : F) : inv0 x = x⁻¹ := by
  have := h.odd_q; have := h.finite; have := Fintype.ofFinite F
  rcases eq_or_ne x 0 with rfl | hx
  · simp [inv0, show q F - 2 ≠ 0 by omega]
  · refine eq_inv_of_mul_eq_one_left ?_
    rw [inv0, ← pow_succ, show q F - 2 + 1 = q F - 1 by omega, ← h.card, Nat.card_eq_fintype_card,
      FiniteField.pow_card_sub_one_eq_one x hx]

theorem val_entry (x : F) (i) : (Entries.entry x i).val = (β.repr x i).val := by
  rw [← h.entry, GF.toZMod, ZMod.val_natCast, Nat.mod_eq_of_lt (GF.val_lt _)]

theorem entry_eq_zero (x : F) (i) : Entries.entry x i = 0 ↔ β.repr x i = 0 := by
  rw [← GF.toZMod_injective.eq_iff, h.entry, show (0 : GF _) = .ofNat _ 0 from rfl, GF.toZMod_ofNat, Nat.cast_zero]

theorem sgn0_iff (x : F) : sgn0 x ↔ Negative β x := by
  simp only [sgn0, Negative, Option.any_eq_true, List.find?_map, Option.map_eq_some_iff, List.find?_eq_some_iff_getElem,
    Nat.odd_iff, ← h.val_entry, ← h.entry_eq_zero]
  constructor
  · rintro ⟨_, ⟨i, ⟨-, k, hk, rfl, before⟩, rfl⟩, odd⟩
    exact ⟨_, by simpa using odd, fun j hj => by simpa using before j (by simpa [Fin.lt_def] using hj)⟩
  · rintro ⟨i, odd, before⟩
    refine ⟨_, ⟨i, ⟨?_, i, by simp, by simp, fun j hj => by simpa using before ⟨j, by omega⟩ hj⟩, rfl⟩, by simpa⟩
    simp only [Function.comp, decide_eq_true_eq]
    intro e; rw [e] at odd; exact absurd odd (by simp [show (0 : GF (p F)).val = 0 from GF.val_ofNat 0])

theorem negative_neg (hx : x ≠ 0) : Negative β (-x) ↔ ¬Negative β x := by
  classical
  have ex : ∃ i, β.repr x i ≠ 0 := by by_contra! e; exact hx (β.repr.map_eq_zero_iff.1 (Finsupp.ext e))
  obtain ⟨i, hi, least⟩ := WellFounded.has_min wellFounded_lt {i | β.repr x i ≠ 0} ex
  have key (y : F) (e : ∀ j, β.repr y j = 0 ↔ β.repr x j = 0) : Negative β y ↔ Odd (β.repr y i).val := by
    refine ⟨fun ⟨k, odd, before⟩ => ?_, fun odd => ⟨i, odd, fun j hj => (e j).2 (by by_contra n; exact least j n hj)⟩⟩
    rcases lt_trichotomy k i with lt | rfl | gt
    · exact absurd lt (least k fun z => by simp [(e k).2 z] at odd)
    · exact odd
    · exact absurd ((e i).1 (before i gt)) hi
  have odd : p F % 2 = 1 := Nat.odd_iff.1 ((Fact.out : (p F).Prime).odd_of_ne_two (by have := h.three_lt; omega))
  have := (β.repr x i).val_lt
  rw [key _ (by simp), key _ (by simp), map_neg, Finsupp.neg_apply, ZMod.neg_val, if_no hi, Nat.odd_iff, Nat.odd_iff]
  omega

/-- 6.4: the sign determines the root. -/
theorem eq_of_hasSign {s} (e : x ^ 2 = y ^ 2) (hx : HasSign β s x) (hy : HasSign β s y) : x = y := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 e with rfl | rfl
  · rfl
  · by_contra n
    have h0 : y ≠ 0 := by rintro rfl; simp at n
    have := h.negative_neg h0; have := hx (neg_ne_zero.2 h0); have := hy h0; tauto

theorem signed_eq_iff {s : Bool} {P : Prop} (hs : s ↔ P) {r : F} : signed s r = y ↔ y ^ 2 = r ^ 2 ∧ HasSign β P y := by
  have : signed s r ^ 2 = r ^ 2 ∧ HasSign β P (signed s r) := by
    unfold signed; split
    · exact ⟨rfl, fun _ => by rw [← h.sgn0_iff, ← hs]; simp_all⟩
    · refine ⟨by ring, fun n => ?_⟩
      rw [h.negative_neg (neg_ne_zero.1 n), ← h.sgn0_iff, ← hs]; cases s <;> simp_all
  exact ⟨by rintro rfl; exact this, fun e => h.eq_of_hasSign (this.1.trans e.1.symm) this.2 e.2⟩

variable [DecidableEq F]

theorem isSquare_iff (x : F) : isSquare x ↔ IsSquare x := by
  have := h.odd_q
  have : (-1 : F) ≠ 1 := fun e => h.two_ne (by linear_combination -e)
  simp only [isSquare, decide_eq_true_eq, show (q F - 1) / 2 = q F / 2 by omega]
  rcases eq_or_ne x 0 with rfl | hx
  · simp [show q F / 2 ≠ 0 by omega]
  · have := h.euler hx; grind

omit h [Entries F] [Fact (p F).Prime] [Algebra (ZMod (p F)) F] [DecidableEq F] in
private theorem equation : (short A B).Equation x y ↔ y ^ 2 = g A B x := by
  simp [WeierstrassCurve.Affine.equation_iff, short, g]

omit h [Entries F] [Fact (p F).Prime] [Algebra (ZMod (p F)) F] [DecidableEq F] in
private theorem abscissa : Abscissa (short A B) x ↔ IsSquare (g A B x) := by
  simp [Abscissa, equation, isSquare_iff_exists_sq, eq_comm]

omit h [Entries F] [Fact (p F).Prime] [Algebra (ZMod (p F)) F] [DecidableEq F] in
private theorem eval_g : (Spec.g A B).eval x = g A B x := by simp [Spec.g, g]

omit h in
private theorem first_two {α : Type} {P : α → Prop} [DecidablePred P] {a b x : α} (last : ¬P a → P b) :
    First P (fun | 0 => a | _ => b) x ↔ x = if P a then a else b := by
  constructor
  · rintro ⟨_ | n, rfl, hP, before⟩
    · simp_all
    · simp [show ¬P a from before 0 (by omega)]
  · rintro rfl; split
    exacts [⟨0, rfl, ‹_›, by simp⟩, ⟨1, rfl, last ‹_›, by simpa⟩]

omit h in
private theorem first_three {α : Type} {P : α → Prop} [DecidablePred P] {a b c x : α} (last : ¬P a → ¬P b → P c) :
    First P (fun | 0 => a | 1 => b | _ => c) x ↔ x = if P a then a else if P b then b else c := by
  constructor
  · rintro ⟨_ | _ | n, rfl, hP, before⟩
    · simp_all
    · simp_all
    · simp [show ¬P a from before 0 (by omega), show ¬P b from before 1 (by omega)]
  · rintro rfl; split_ifs
    exacts [⟨0, rfl, ‹_›, by simp⟩, ⟨1, rfl, ‹_›, by simpa⟩,
      ⟨2, rfl, last ‹_› ‹_›, fun k hk => by interval_cases k <;> assumption⟩]

omit [DecidableEq F] in
private theorem point_iff (hs : IsSqrt sqrt) {x₀ : F} (sq : IsSquare (g A B x₀)) :
    (x₀, signed (sgn0 u) (sqrt (g A B x₀))) = (x, y) ↔
      x = x₀ ∧ (short A B).Equation x y ∧ HasSign β (Negative β u) y := by
  rw [Prod.mk.injEq, h.signed_eq_iff (h.sgn0_iff u), hs _ sq, equation]; grind

theorem svdwZ_iff : SvdwZ A B Z ↔ Spec.SvdwZ A B Z := by
  have : (4 : F) ≠ 0 := by rw [show (4 : F) = 2 * 2 by norm_num]; exact mul_ne_zero h.two_ne h.two_ne
  have e : -(Spec.g A B).derivative.eval Z - 3 * A = -(3 * Z ^ 2 + 4 * A) := by simp [Spec.g]; ring
  simp only [SvdwZ, SvdwCriteria, h.isSquare_iff, ← abscissa]
  refine ⟨fun ⟨a, b, c, ⟨r, hr⟩, d⟩ => ⟨a, by rwa [eval_g], ⟨r, by rintro rfl; simp_all, ?_⟩, d⟩,
    fun ⟨a, b, ⟨r, c, hr⟩, d⟩ => ?_⟩
  · rw [e, eval_g, sq, ← hr]; field_simp
  · rw [eval_g] at b; rw [e, eval_g] at hr
    have : -(3 * Z ^ 2 + 4 * A) / (4 * g A B Z) = r * r := by rw [← hr]; field_simp
    exact ⟨a, b, this ▸ mul_ne_zero c c, ⟨r, this⟩, d⟩

/-- 6.6.1. -/
theorem svdw_iff (hs : IsSqrt sqrt) (hZ : Spec.SvdwZ A B Z) : svdw sqrt A B Z u = (x, y) ↔ Svdw β A B Z u x y := by
  classical
  obtain ⟨-, hG, ⟨r, hr, e⟩, four⟩ := hZ
  have two := h.two_ne
  rw [eval_g] at hG
  replace e : 3 * Z ^ 2 + 4 * A = -(2 * r) ^ 2 * g A B Z := by simp [Spec.g] at e; simp only [g]; linear_combination e
  set G := g A B Z with defG
  set c := signed false (sqrt (-G * (3 * Z ^ 2 + 4 * A))) with defc
  have hc (d : F) : d = c ↔ d ^ 2 = -G * (3 * Z ^ 2 + 4 * A) ∧ ¬Negative β d := by
    rw [eq_comm, defc, h.signed_eq_iff (P := False) (by simp), hs _ ⟨2 * r * G, by rw [e]; ring⟩]
    refine and_congr_right fun e' => ?_
    have : d ≠ 0 := by rintro rfl; simp [e, hG, hr, two] at e'
    simp [HasSign, this]
  have c2 := ((hc c).1 rfl).1
  have hD : 3 * Z ^ 2 + 4 * A ≠ 0 := by simp [e, hG, hr, two]
  have c0 : c ≠ 0 := fun z => by simp [z, hG, hD] at c2
  clear_value G c
  obtain ⟨x₁, x₂, x₃, hx⟩ : ∃ x₁ x₂ x₃, svdwCandidates A B Z c u = (x₁, x₂, x₃) := ⟨_, _, _, rfl⟩
  have zero : (1 + u ^ 2 * G) * (1 - u ^ 2 * G) = 0 ↔ (u ^ 2 * G) ^ 2 = 1 := by constructor <;> intro _ <;> grind
  have candidates (y₁ y₂ y₃ : F) : y₁ = x₁ ∧ y₂ = x₂ ∧ y₃ = x₃ ↔ y₁ + y₂ + Z = 0 ∧ ((u ^ 2 * G) ^ 2 = 1 → y₁ = y₂ ∧ y₃ = Z) ∧
      ((u ^ 2 * G) ^ 2 ≠ 1 → (y₂ - y₁) * (1 + u ^ 2 * G) = 2 * u * c ∧
        (y₃ - Z) * (c * (1 - u ^ 2 * G)) ^ 2 = (2 * G * (1 + u ^ 2 * G)) ^ 2) := by
    simp only [svdwCandidates, ← defG, zero] at hx
    split_ifs at hx with t <;> obtain ⟨rfl, rfl, rfl⟩ := hx
    · simp only [t]; grind
    · have ⟨a, b⟩ := not_or.1 (mt mul_eq_zero.2 (mt zero.1 t))
      simp only [t, mul_pow c, c2]
      generalize 3 * Z ^ 2 + 4 * A = D, u ^ 2 * G = τ at *
      constructor
      · rintro ⟨rfl, rfl, rfl⟩; refine ⟨?_, by simp, fun _ => ⟨?_, ?_⟩⟩ <;> field_simp <;> ring
      · rintro ⟨e₁, -, e₂⟩
        obtain ⟨e₂, e₃⟩ := e₂ t
        refine ⟨?_, ?_, ?_⟩ <;> field_simp
        · linear_combination (1 + τ) * e₁ - e₂
        · linear_combination (1 + τ) * e₁ + e₂
        · exact mul_left_cancel₀ hG (by linear_combination -e₃)
  have last : ¬Abscissa (short A B) x₁ → ¬Abscissa (short A B) x₂ → Abscissa (short A B) x₃ := fun n₁ n₂ => by
    obtain ⟨e₁, e₂, e₃⟩ := (candidates _ _ _).1 ⟨rfl, rfl, rfl⟩
    by_cases t : (u ^ 2 * G) ^ 2 = 1
    · obtain ⟨rfl, rfl⟩ := e₂ t
      exact four.resolve_right (by rwa [show -x₃ / 2 = x₁ by field_simp; linear_combination -e₁])
    obtain ⟨e₂, e₃⟩ := e₃ t
    have ⟨a, b⟩ := not_or.1 (mt mul_eq_zero.2 (mt zero.1 t))
    obtain ⟨s, hs⟩ := h.isSquare_mul (mt abscissa.2 n₁) (mt abscissa.2 n₂)
    obtain ⟨w, hw⟩ : ∃ w, x₃ = Z + w ^ 2 := ⟨2 * G * (1 + u ^ 2 * G) / (c * (1 - u ^ 2 * G)), by
      rw [div_pow, ← e₃, mul_div_cancel_right₀ _ (pow_ne_zero 2 (mul_ne_zero c0 b))]; ring⟩
    have hH : w ^ 2 * (x₁ ^ 2 + Z * x₁ + Z ^ 2 + A) = -G := by
      have : 2 ^ 2 * (1 + u ^ 2 * G) ^ 2 * (x₁ ^ 2 + Z * x₁ + Z ^ 2 + A) = (3 * Z ^ 2 + 4 * A) * (1 - u ^ 2 * G) ^ 2 := by
        obtain rfl : x₂ = -Z - x₁ := by linear_combination e₁
        linear_combination ((-Z - x₁ - x₁) * (1 + u ^ 2 * G) + 2 * u * c) * e₂ + 4 * u ^ 2 * c2
      refine mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 2 two) (mul_ne_zero (pow_ne_zero 2 a) hG)) ?_
      rw [hw] at e₃
      linear_combination w ^ 2 * G * this - e₃ + w ^ 2 * (1 - u ^ 2 * G) ^ 2 * c2
    set H := x₁ ^ 2 + Z * x₁ + Z ^ 2 + A with defH
    have H0 : H ≠ 0 := fun z => hG (by simpa [z] using hH)
    refine abscissa.2 ⟨s * w / H, ?_⟩
    have : g A B x₃ * H ^ 3 = (Z * H - G) ^ 3 + A * (Z * H - G) * H ^ 2 + B * H ^ 3 := by
      rw [show Z * H - G = x₃ * H by rw [hw]; linear_combination -hH, g]; ring
    have : g A B x₃ * H ^ 3 = -G * (g A B x₁ * g A B x₂) := by
      rw [this, show x₂ = -Z - x₁ by linear_combination e₁, defG, defH]; simp only [g]; ring
    field_simp
    exact mul_left_cancel₀ H0 (by rw [hs, ← hH] at this; linear_combination this)
  have find : ([x₁, x₂].find? fun x => isSquare (g A B x)).elim x₃ id =
      if Abscissa (short A B) x₁ then x₁ else if Abscissa (short A B) x₂ then x₂ else x₃ := by
    simp only [abscissa, ← h.isSquare_iff]; split_ifs <;> simp_all
  simp only [svdw, ← defG, ← defc, hx, find, Svdw, eval_g]
  rw [h.point_iff hs (abscissa.1 (by split_ifs; exacts [‹_›, ‹_›, last ‹_› ‹_›])), ← first_three last]
  constructor
  · rintro e'
    obtain ⟨a, b, d⟩ := (candidates _ _ _).1 ⟨rfl, rfl, rfl⟩
    exact ⟨c, x₁, x₂, x₃, c2, ((hc c).1 rfl).2, a, b, d, e'⟩
  · rintro ⟨d, y₁, y₂, y₃, a₁, a₂, a₃, a₄, a₅, e'⟩
    obtain rfl := (hc d).2 ⟨a₁, a₂⟩
    obtain ⟨rfl, rfl, rfl⟩ := (candidates _ _ _).2 ⟨a₃, a₄, a₅⟩
    exact e'

theorem sswuZ_iff : SswuZ A B Z ↔ Spec.SswuZ A B Z := by
  have : Irreducible (Spec.g A B - C Z) ↔ ∀ x, g A B x ≠ Z := by
    have deg : (Spec.g A B - C Z).natDegree = 3 := by unfold Spec.g; compute_degree!
    have : Spec.g A B - C Z ≠ 0 := fun z => by simp [z] at deg
    rw [irreducible_iff_roots_eq_zero_of_degree_le_three (by omega) (by omega), Multiset.eq_zero_iff_forall_notMem]
    simp [this, eval_g, sub_eq_zero]
  simp only [SswuZ, h.isSquare_iff, ← abscissa, ← this]
  exact ⟨fun ⟨a, b, c, d⟩ => ⟨a, b, c, d⟩, fun ⟨a, b, c, d⟩ => ⟨a, b, c, d⟩⟩

/-- 6.6.2. Only the first and the last criterion for `Z` are needed. -/
theorem sswu_iff (hs : IsSqrt sqrt) (hA : A ≠ 0) (hZ : ¬IsSquare Z) (four : Abscissa (short A B) (B / (Z * A))) :
    sswu sqrt A B Z u = (x, y) ↔ Sswu β A B Z u x y := by
  classical
  have Z0 : Z ≠ 0 := by rintro rfl; simp at hZ
  simp only [sswu, Sswu, h.isSquare_iff, ← abscissa, show ∀ t : F, t * (t + 1) = t ^ 2 + t from fun t => by ring]
  set t := Z * u ^ 2 with ht
  set x₁ := if t ^ 2 + t = 0 then B / (Z * A) else -B / A * (1 + 1 / (t ^ 2 + t)) with hx
  have unique (x : F) : x = x₁ ↔ (t ^ 2 + t = 0 → Z * A * x = B) ∧
      (t ^ 2 + t ≠ 0 → A * x * (t ^ 2 + t) + B * (t ^ 2 + t + 1) = 0) := by
    rw [hx]; split_ifs with e
    · simp [e, eq_div_iff (mul_ne_zero Z0 hA), mul_comm x]
    · generalize t ^ 2 + t = d at *
      simp only [e]; field_simp; grind
  have last (n : ¬Abscissa (short A B) x₁) : Abscissa (short A B) (t * x₁) := by
    have e : t ^ 2 + t ≠ 0 := fun e => n (by rwa [hx, if_yes e])
    have := ((unique _).1 rfl).2 e
    obtain ⟨s, hs⟩ := h.isSquare_mul hZ (mt abscissa.2 n)
    refine abscissa.2 ⟨t * u * s, ?_⟩
    have : g A B (t * x₁) = t ^ 3 * g A B x₁ := by simp only [g]; linear_combination (1 - t) * this
    rw [this, ht]; linear_combination (Z * u ^ 3) ^ 2 * hs
  rw [h.point_iff hs (abscissa.1 (by split_ifs; exacts [‹_›, last ‹_›])), ← first_two last]
  exact ⟨fun e => ⟨x₁, ((unique _).1 rfl).1, ((unique _).1 rfl).2, e⟩,
    fun ⟨_, a, b, e⟩ => by obtain rfl := (unique _).2 ⟨a, b⟩; exact e⟩

/-- 6.7.1. -/
theorem elligator2_iff (hs : IsSqrt sqrt) (hK : K ≠ 0) (hZ : ¬IsSquare Z) :
    elligator2 sqrt J K Z u = (x, y) ↔ Elligator2 β J K Z u x y := by
  classical
  have on (s t : F) : OnMontgomery J K s t ↔ (t / K) ^ 2 = (s ^ 3 + J * s ^ 2 + s) / K ^ 3 := by
    rw [OnMontgomery]; field_simp
  have above (s : F) : IsSquare ((s ^ 3 + J * s ^ 2 + s) / K ^ 3) ↔ ∃ t, OnMontgomery J K s t := by
    simp only [on, isSquare_iff_exists_sq]
    exact ⟨fun ⟨r, e⟩ => ⟨r * K, by simp [e, hK]⟩, fun ⟨t, e⟩ => ⟨_, e.symm⟩⟩
  simp only [elligator2, Elligator2, h.isSquare_iff, above]
  set s₁ := if 1 + Z * u ^ 2 = 0 then -J else -J / (1 + Z * u ^ 2) with hx
  have zero : 1 + Z * u ^ 2 = 0 ↔ Z * u ^ 2 = -1 := by grind
  have unique (s : F) : s = s₁ ↔ (Z * u ^ 2 = -1 → s = -J) ∧ (Z * u ^ 2 ≠ -1 → s * (1 + Z * u ^ 2) = -J) := by
    rw [hx]; split_ifs with e
    · simp [zero.1 e]
    · simp [mt zero.2 e, eq_div_iff e]
  have last (n : ¬∃ t, OnMontgomery J K s₁ t) : ∃ t, OnMontgomery J K (-s₁ - J) t := by
    by_cases e : Z * u ^ 2 = -1
    · exact ⟨0, by simp [((unique _).1 rfl).1 e, OnMontgomery]⟩
    have := ((unique _).1 rfl).2 e
    obtain ⟨r, hr⟩ := h.isSquare_mul hZ (mt (above _).1 n)
    refine (above _).1 ⟨u * r, ?_⟩
    rw [show -s₁ - J = Z * u ^ 2 * s₁ by linear_combination -this, show J = -(s₁ * (1 + Z * u ^ 2)) by simp [this]]
    rw [show J = -(s₁ * (1 + Z * u ^ 2)) by simp [this]] at hr
    linear_combination u ^ 2 * hr
  have : ∀ s₀, (∃ t, OnMontgomery J K s₀ t) → ((s₀, K * signed (isSquare ((s₁ ^ 3 + J * s₁ ^ 2 + s₁) / K ^ 3))
      (sqrt ((s₀ ^ 3 + J * s₀ ^ 2 + s₀) / K ^ 3))) = (x, y) ↔
      x = s₀ ∧ OnMontgomery J K x y ∧ HasSign β (∃ t, OnMontgomery J K s₁ t) (y / K)) := fun s₀ e => by
    rw [Prod.mk.injEq, mul_comm K, ← eq_div_iff hK, h.signed_eq_iff ((h.isSquare_iff _).trans (above _)),
      hs _ ((above _).2 e), on]
    grind
  rw [this _ (by split_ifs; exacts [‹_›, last ‹_›]), ← first_two (P := fun s => ∃ t, OnMontgomery J K s t) last]
  exact ⟨fun e => ⟨s₁, ((unique _).1 rfl).1, ((unique _).1 rfl).2, e⟩,
    fun ⟨_, a, b, e⟩ => by obtain rfl := (unique _).2 ⟨a, b⟩; exact e⟩

end Lawful
end Standards.Rfc9380Second
