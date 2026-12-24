import NearLinearGoldreich.Identity.Product.TwoFactors

/-! # Terms that are reduced to shorter lists

The variables are an address in Z and some blocks in Y. A class of functions *reduces* if there are a few lists of n bits
such that each member of the class is a sum of functions of one list and the blocks, plus a few cylinder intersections.
The classes are graded by the degree of the coefficients. -/
open scoped Classical

noncomputable section
namespace NearLinearGoldreich.Shortening
open Finset Pke Pke.NormalForm

variable {Ω Z Y ι κ Seen α β α' β' : Type} [Fintype ι] {n N N' : ℕ}

/-- For each degree, a class of functions. -/
abbrev Class (Ω : Type) : Type := ℕ → (Ω → F2) → Prop

/-- The class of the function 1. -/
def Class.one : Class Ω := fun _ h => h = 1

/-- The products of a member of G and a member of G'. -/
def Class.mul (G G' : Class Ω) : Class Ω := fun e g => ∃ e₁ e₂ P Q, e₁ + e₂ ≤ e ∧ G e₁ P ∧ G' e₂ Q ∧ g = P * Q

/-- The class of the functions of a view. -/
def Setting.Of (S : Setting Ω (Z × Y)) (v : Z × Y → α) : Class Ω := fun e g => g ∈ S.View e v

/-- The class G, times the remaining factors H, reduces to N lists of n bits and N cylinder intersections. -/
def Reduces (S : Setting Ω (Z × Y)) (see : ι → Ω → Seen) (n N : ℕ) (H G : Class Ω) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (list : J → Z × Y → V n), Fintype.card J ≤ N ∧ ∀ e e' g h, G e g → H e' h →
    ∃ v ∈ ⨆ j, S.View (e + e') fun p => (list j p, p.2), ∃ c, SumOf (IsCylinder see) N c ∧ g * h = v + c

/-- Some player knows the view v, the further arguments and the coefficients. -/
def Setting.Known (S : Setting Ω (Z × Y)) (see : ι → Ω → Seen) (v : Z × Y → α) : Prop :=
  ∃ i, S.U ≤ Via (see i) ∧ ∀ ω ω', see i ω = see i ω' → v (S.vars ω) = v (S.vars ω') ∧ S.further ω = S.further ω'

variable {S : Setting Ω (Z × Y)} {see : ι → Ω → Seen} {H G G' : Class Ω}

theorem Setting.Known.imp {v : Z × Y → α} {v' : Z × Y → β} (h : S.Known see v) (det : ∀ p q, v p = v q → v' p = v' q) :
    S.Known see v' :=
  let ⟨i, coefficients, view⟩ := h
  ⟨i, coefficients, fun ω ω' e => ⟨det _ _ (view ω ω' e).1, (view ω ω' e).2⟩⟩

theorem Setting.Known.isCylinder {v : Z × Y → α} (h : S.Known see v) {e : ℕ} {g : Ω → F2} (hg : g ∈ S.View e v) : IsCylinder see g :=
  let ⟨i, coefficients, view⟩ := h
  .of_player i (Via.mul_le (Via.poly_le coefficients e) (Via.le_via (v := fun ω => (v (S.vars ω), S.further ω))
    fun ω ω' e => Prod.ext (view ω ω' e).1 (view ω ω' e).2) hg)

namespace Reduces

theorem imp (h : Reduces S see n N H G) (sub : ∀ e g, G' e g → G e g) : Reduces S see n N H G' :=
  let ⟨J, _, list, few, eq⟩ := h
  ⟨J, _, list, few, fun e e' g h hg => eq e e' g h (sub e g hg)⟩

theorem mono (h : Reduces S see n N H G) (le : N ≤ N') : Reduces S see n N' H G :=
  let ⟨J, _, list, few, eq⟩ := h
  ⟨J, _, list, few.trans le, fun e e' g h hg hh => let ⟨v, hv, c, hc, eq⟩ := eq e e' g h hg hh; ⟨v, hv, c, hc.mono le, eq⟩⟩

theorem swap (h : Reduces S see n N H (G.mul G')) : Reduces S see n N H (G'.mul G) :=
  h.imp fun _ _ ⟨e₁, e₂, P, Q, le, hP, hQ, eq⟩ => ⟨e₂, e₁, Q, P, by omega, hQ, hP, eq.trans (mul_comm ..)⟩

theorem views {v : Z × Y → α} {w : Z × Y → β} {v' : Z × Y → α'} {w' : Z × Y → β'} (h : Reduces S see n N H ((S.Of v).mul (S.Of w)))
    (first : ∀ p q, v p = v q → v' p = v' q) (second : ∀ p q, w p = w q → w' p = w' q) :
    Reduces S see n N H ((S.Of v').mul (S.Of w')) :=
  h.imp fun _ _ ⟨e₁, e₂, P, Q, le, hP, hQ, eq⟩ => ⟨e₁, e₂, P, Q, le, view_imp hP first, view_imp hQ second, eq⟩

theorem sum [Fintype κ] {G : κ → Class Ω} (h : ∀ k, Reduces S see n N H (G k)) :
    Reduces S see n (Fintype.card κ * N) H fun e g => ∃ a : κ → Ω → F2, (∀ k, G k e (a k)) ∧ g = ∑ k, a k := by
  choose J _ list few eq using h
  refine ⟨Σ k, J k, inferInstance, fun j => list j.1 j.2, ?_, ?_⟩
  · rw [Fintype.card_sigma]
    simpa using sum_le_card_nsmul univ _ N fun k _ => few k
  · rintro e e' _ h ⟨a, ha, rfl⟩ hh
    choose v hv c hc eq using fun k => eq k e e' (a k) h (ha k) hh
    refine ⟨∑ k, v k, Submodule.sum_mem _ fun k _ => ?_, ∑ k, c k, .sum hc, by simp only [sum_mul, eq, sum_add_distrib]⟩
    exact iSup_le (fun j => le_iSup (fun j : Σ k, J k => S.View (e + e') fun p => (list j.1 j.2 p, p.2)) ⟨k, j⟩) (hv k)

/-- The three kinds of terms in Lemma 15.1. -/
theorem three_kinds {u : ℕ} {G₁ G₃ : Fin u → Class Ω} {G₂ : Class Ω} (h₁ : ∀ i, Reduces S see n N H (G₁ i))
    (h₂ : Reduces S see n N H G₂) (h₃ : ∀ j, Reduces S see n N H (G₃ j))
    (split : ∀ e g, G e g → ∃ (a : Fin u → Ω → F2) (b : Ω → F2) (c : Fin u → Ω → F2),
      (∀ i, G₁ i e (a i)) ∧ G₂ e b ∧ (∀ j, G₃ j e (c j)) ∧ g = ∑ i, a i + b + ∑ j, c j) :
    Reduces S see n ((2 * u + 1) * N) H G := by
  refine ((sum (κ := (Fin u ⊕ Fin 1) ⊕ Fin u) (G := Sum.elim (Sum.elim G₁ fun _ => G₂) G₃)
    (by rintro ((i | _) | j); exacts [h₁ i, h₂, h₃ j])).imp fun e g hg => ?_).mono (Nat.mul_le_mul_right _ (by simp; omega))
  obtain ⟨a, b, c, ha, hb, hc, rfl⟩ := split e g hg
  exact ⟨Sum.elim (Sum.elim a fun _ => b) c, by rintro ((i | _) | j); exacts [ha i, hb, hc j], by simp [Fintype.sum_sum_type]⟩

/-- A function of a short list is reduced. -/
theorem of_fits {v : Z × Y → α} (h : Fits Prod.snd n v) (pos : 0 < N) : Reduces S see n N .one (S.Of v) := by
  obtain ⟨code, det⟩ := h
  refine ⟨Fin 1, inferInstance, fun _ => code, by rw [Fintype.card_fin]; exact pos, fun e e' g h hg hh => ⟨g, ?_, 0, .zero, ?_⟩⟩
  · exact Submodule.mem_iSup_of_mem 0 (view_imp (view_mono hg (Nat.le_add_right ..)) fun p q e => det p q (Prod.mk.inj e).1 (Prod.mk.inj e).2)
  · rw [show h = 1 from hh, mul_one, add_zero]

/-- A product of two players' functions is a cylinder intersection. -/
theorem of_known {v : Z × Y → α} {w : Z × Y → β} (hv : S.Known see v) (hw : S.Known see w) :
    Reduces S see n 1 .one ((S.Of v).mul (S.Of w)) := by
  refine ⟨Fin 0, inferInstance, Fin.elim0, by simp, ?_⟩
  rintro e e' _ h ⟨_, _, P, Q, -, hP, hQ, rfl⟩ hh
  exact ⟨0, zero_mem _, P * Q, .single ((hv.isCylinder hP).mul (hw.isCylinder hQ)), by rw [show h = 1 from hh, mul_one, zero_add]⟩

end Reduces

end NearLinearGoldreich.Shortening
