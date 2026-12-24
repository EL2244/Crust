import NearLinearGoldreich.Identity.Lengths
import NearLinearGoldreich.Identity.Referee

/-! # Two factors: write over the ignored bits (Lemma 15.1)

A function that ignores a string w is split into terms that ignore other bits, and the referee's message takes the
place of w. Two factors are split with the same x.

The paper remembers which factor each piece is "built from", so as to multiply by coefficients afterwards. Here the
coefficients come along from the start: a factor is a polynomial of degree e in a space U, with coefficients that are
functions of a view. -/
open scoped Classical

noncomputable section
namespace NearLinearGoldreich.Shortening
open Finset Pke Pke.NormalForm

/-- The variables Γ of an identity, as functions of a point of Ω, and further arguments that every party knows. -/
structure Setting (Ω Γ : Type) : Type 1 where
  vars : Ω → Γ
  {Further : Type}
  further : Ω → Further
  /-- The space of the coefficients of degree one. -/
  U : Submodule F2 (Ω → F2)

variable {Ω Γ α β δ : Type} {S : Setting Ω Γ} {u l e e' e₁ e₂ : ℕ} {P Q : Ω → F2}

/-- The functions of the view v, with coefficients of degree e. -/
def Setting.View (S : Setting Ω Γ) (e : ℕ) (v : Γ → α) : Submodule F2 (Ω → F2) :=
  NormalForm.Poly e S.U * Via fun ω => (v (S.vars ω), S.further ω)

theorem view_mono {v : Γ → α} (h : P ∈ S.View e v) (le : e ≤ e') : P ∈ S.View e' v :=
  mul_le_mul' (Poly.mono le le_rfl) le_rfl h

theorem view_imp {v : Γ → α} {v' : Γ → β} (h : P ∈ S.View e v) (det : ∀ p q, v' p = v' q → v p = v q) : P ∈ S.View e v' :=
  mul_le_mul' le_rfl (Via.le_via (v := fun ω => (v (S.vars ω), S.further ω)) (v' := fun ω => (v' (S.vars ω), S.further ω))
    fun _ _ e => Prod.ext (det _ _ (Prod.mk.inj e).1) (Prod.mk.inj e).2) h

theorem view_mul {v : Γ → α} (hP : P ∈ S.View e₁ v) (hQ : Q ∈ S.View e₂ v) : P * Q ∈ S.View (e₁ + e₂) v := by
  have := Submodule.mul_mem_mul hP hQ
  rw [Setting.View, Setting.View, mul_mul_mul_comm] at this
  exact mul_le_mul' (Poly.mul_le _) (Via.mul_le le_rfl le_rfl) this

/-- The masked message of Lemma 14.4, for strings y of any type β. -/
structure Message (u l : ℕ) (β : Type) : Type where
  write : V l → (Fin u → β) → V (u * l) → V (u * l)
  inj : ∀ x y w w', write x y w = write x y w' → w = w'
  split : ∀ Φ : V l → (Fin u → β) → F2, ∃ (referee : (Fin u → β) → V (u * l) → F2)
    (player : ∀ i : Fin u, V l → V (u * l) → ({j // j ≠ i} → β) → F2),
    ∀ x y w, Φ x y = referee y (write x y w) + ∑ i, player i x w (without i y)

theorem exists_message (h : HasReferee u l) (β : Type) [Fintype β] [Nonempty β] (small : Fintype.card β ≤ 2 ^ l) :
    Nonempty (Message u l β) := by
  obtain ⟨M, inj, split⟩ := h
  obtain ⟨code, hcode⟩ := exists_code β small
  refine ⟨⟨fun x y => M x fun i => code (y i), fun x y _ _ e => inj _ _ e, fun Φ => ?_⟩⟩
  obtain ⟨referee, player, eq⟩ := split fun x y => Φ x fun i => Function.invFun code (y i)
  refine ⟨fun y => referee fun i => code (y i), fun i x w y => player i x w fun j => if h : j = i then 0 else code (y ⟨j, h⟩),
    fun x y w => ?_⟩
  have back (b : β) : Function.invFun code (code b) = b := Function.leftInverse_invFun hcode b
  have erase (i : Fin u) : Function.update (fun j => code (y j)) i 0 = fun j => if h : j = i then 0 else code (without i y ⟨j, h⟩) :=
    funext fun j => by by_cases h : j = i <;> simp [Function.update_apply, h, without]
  simpa only [back, erase] using eq x (fun i => code (y i)) w

/-- A function of x and y is a function of y and the message, plus functions that each ignore one of the y. -/
theorem Message.one_factor (M : Message u l β) (x : Γ → V l) (y : Γ → Fin u → β) (w : Γ → V (u * l)) (s : Γ → α)
    (hP : P ∈ S.View e fun p => (x p, y p, s p)) :
    ∃ P₀ ∈ S.View e fun p => (y p, M.write (x p) (y p) (w p), s p), ∃ P' : Fin u → Ω → F2,
      (∀ i, P' i ∈ S.View e fun p => (x p, w p, without i (y p), s p)) ∧ P = P₀ + ∑ i, P' i := by
  suffices le : S.View e (fun p => (x p, y p, s p)) ≤ S.View e (fun p => (y p, M.write (x p) (y p) (w p), s p)) ⊔
      ⨆ i : Fin u, S.View e fun p => (x p, w p, without i (y p), s p) by
    obtain ⟨P₀, h₀, P₁, h₁, rfl⟩ := Submodule.mem_sup.1 (le hP)
    obtain ⟨P', h', rfl⟩ := exists_sum_of_mem_iSup h₁
    exact ⟨P₀, h₀, P', h', rfl⟩
  unfold Setting.View
  rw [← Submodule.mul_iSup, ← Submodule.mul_sup]
  refine mul_le_mul' le_rfl fun g hg => ?_
  obtain ⟨Φ, hΦ⟩ := Via.exists_eq hg
  choose referee player eq using fun s z => M.split fun x y => Φ ((x, y, s), z)
  rw [show g = (fun ω => let p := S.vars ω; referee (s p) (S.further ω) (y p) (M.write (x p) (y p) (w p))) +
    ∑ i, fun ω => let p := S.vars ω; player (s p) (S.further ω) i (x p) (w p) (without i (y p)) from
      funext fun ω => by rw [Pi.add_apply, Finset.sum_apply]; exact (hΦ ω).trans (eq ..)]
  refine add_mem (Submodule.mem_sup_left fun ω ω' h => ?_)
    (Submodule.mem_sup_right (Submodule.sum_mem _ fun i _ => Submodule.mem_iSup_of_mem i fun ω ω' h => ?_))
  all_goals simp only [Prod.mk.injEq] at h ⊢; grind

/-- **Lemma 15.1.** P ignores (φ, w) and Q ignores (y, w'). Each writes its message over the bits that it ignores,
treating the other's message as a coordinate from the start. -/
theorem two_factors (M : Message u l (V l)) (M' : Message u l β) (x : Γ → V l) (y : Γ → Fin u → V l) (y' : Γ → Fin u → β)
    (w w' : Γ → V (u * l)) (φ : Γ → δ) (s : Γ → α)
    (hP : P ∈ S.View e₁ fun p => (x p, y p, y' p, w' p, s p)) (hQ : Q ∈ S.View e₂ fun p => (x p, y' p, w p, φ p, s p)) :
    ∃ (P₀ Q₀ : Ω → F2) (T Q' : Fin u → Ω → F2),
      (P₀ ∈ S.View e₁ fun p => (y p, y' p, M.write (x p) (y p) (w p), M'.write (x p) (y' p) (w' p), s p)) ∧
      (Q₀ ∈ S.View e₂ fun p => (y p, y' p, M.write (x p) (y p) (w p), M'.write (x p) (y' p) (w' p), φ p, s p)) ∧
      (∀ i, T i ∈ S.View (e₁ + e₂) fun p => (x p, without i (y p), y' p, w p, w' p, φ p, s p)) ∧
      (∀ j, Q' j ∈ S.View e₂ fun p => (x p, y p, without j (y' p), w p, w' p, φ p, s p)) ∧
      P * Q = ∑ i, T i + P₀ * Q₀ + ∑ j, P₀ * Q' j := by
  obtain ⟨P₀, hP₀, P', hP', eqP⟩ := M.one_factor x y w (fun p => (y' p, M'.write (x p) (y' p) (w' p), s p))
    (view_imp hP (by have := M'.inj; read_off))
  obtain ⟨Q₀, hQ₀, Q', hQ', eqQ⟩ := M'.one_factor x y' w' (fun p => (y p, M.write (x p) (y p) (w p), φ p, s p))
    (view_imp hQ (by have := M.inj; read_off))
  refine ⟨P₀, Q₀, fun i => P' i * Q, Q', view_imp hP₀ (by read_off), view_imp hQ₀ (by read_off),
    fun i => view_mul (view_imp (hP' i) (by read_off)) (view_imp hQ (by read_off)), fun j => view_imp (hQ' j) (by read_off), ?_⟩
  rw [← sum_mul, ← mul_sum, eqP, eqQ]
  ring

end NearLinearGoldreich.Shortening
