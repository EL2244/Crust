import CircuitMinimization.Sums.Defs

/-! # Changes of variables, and small circuits for selection -/

noncomputable section
namespace CircuitMinimization.Sums.Garbling
open Pke Finset
open Pke.Kdm (Str)

/-- Proves an equation between sums of bit strings by cancelling equal pairs. -/
scoped macro "cancel_pairs" : tactic =>
  `(tactic| simp only [when_zero, when_one, add_assoc, add_comm, add_left_comm, LinearBits.add_add_cancel_left,
    LinearBits.add_self, add_zero, zero_add])

/-- Expresses the lengths of compound strings by those of their parts. -/
scoped macro "count_bits" : tactic =>
  `(tactic| try simp only [len_prod, len_fun, len_F2, Fintype.card_fin, Fintype.card_prod, Fintype.card_sum,
    Fintype.card_option, Fintype.card_unit, ZMod.card, card_idx, card_univ, add_zero, zero_add, mul_one, one_mul])

/-- Every function of one bit is affine. -/
theorem apply_eq {A : Type} [AddCommGroup A] [Bits A] [LinearBits A] (f : F2 → A) (b : F2) :
    f b = f 0 + when b (f 0 + f 1) := by
  rcases F2.eq_zero_or_one b with rfl | rfl
  · rw [when_zero, add_zero]
  · rw [when_one, LinearBits.add_add_cancel_left]

theorem when_sum {ι A : Type} [AddCommGroup A] [Bits A] [LinearBits A] (T : Finset ι) (b : ι → F2) (a : A) :
    when (∑ i ∈ T, b i) a = ∑ i ∈ T, when (b i) a := by
  refine map_sum (AddMonoidHom.mk' (fun b : F2 => when b a) fun b c => ?_) b T
  rcases F2.eq_zero_or_one b with rfl | rfl <;> rcases F2.eq_zero_or_one c with rfl | rfl <;> cancel_pairs

section Coins
variable {Ω Ω' Ξ α β : Type} [Finite Ω] [Nonempty Ω] [Finite Ω'] [Nonempty Ω'] [Finite Ξ] [Nonempty Ξ]

/-- A bijection between the coins does not change a distribution. -/
theorem rearrange {X : Ω → α} {Y : Ω' → α} (f : Ω → Ω') (g : Ω' → Ω) (same : ∀ ω, X ω = Y (f ω) := by exact fun _ => rfl)
    (left : ∀ ω, g (f ω) = ω := by exact fun _ => rfl) (right : ∀ ω, f (g ω) = ω := by exact fun _ => rfl) : law X = law Y :=
  (law_congr same).trans (law_equiv ⟨f, g, left, right⟩ Y)

/-- A one-time pad. We may add to the uniform string ω anything that depends only on the other coins. -/
theorem one_time_pad [AddCommGroup Ω] {X Y : Ξ × Ω → α} (c : Ξ → Ω) (same : ∀ ξ ω, X (ξ, ω) = Y (ξ, c ξ + ω)) :
    law X = law Y :=
  law_prod_congr fun ξ => (law_congr (same ξ)).trans (law_comp (law_add_left (c ξ)) fun ω => Y (ξ, ω))

theorem translate [AddCommGroup Ω] {X Y : Ω → α} (c : Ω) (same : ∀ ω, X ω = Y (c + ω)) : law X = law Y :=
  (law_congr same).trans (law_comp (law_add_left c) Y)

/-- Uniform labels may be drawn in two steps: first those that x selects, and then the others. -/
theorem selected_first {X P : Type} [Finite X] [Finite P] [Nonempty P] (x : Ω → X → F2) (f : Ω → (X → P) → (X → F2 → P) → α) :
    (law fun p : Ω × (X → F2 → P) => f p.1 (fun a => p.2 a (x p.1 a)) p.2) =
      law fun p : (X → P) × Ω × (X → F2 → P) => f p.2.1 p.1 (plant₂ p.1 (x p.2.1) p.2.2) := by
  have h := law_comp_snd (Ξ := Ω) (fun ω => law_plant₂ (P := P) (x ω))
    fun p : Ω × (X → F2 → P) => f p.1 (fun a => p.2 a (x p.1 a)) p.2
  refine h.symm.trans (rearrange (fun p => (p.2.2, p.1, p.2.1)) (fun p => (p.2.1, p.2.2, p.1)) fun p => ?_)
  exact congrArg (fun Λ => f p.1 Λ _) (funext fun a => ite_eq_left rfl)

variable [Bits α] [Bits β] {C : Cipher} {n : ℕ}

theorem near_of {μ ν μ' ν' : Law α} (h : C.Near n μ ν) (left : μ' = μ) (right : ν' = ν) : C.Near n μ' ν' := by
  rwa [left, right]

/-- It suffices to compare the two sides for each value of some common coins. -/
theorem near_mix {X : Ξ → Ω → α} {Y : Ξ → Ω' → α} (h : ∀ ξ, C.Near n (law (X ξ)) (law (Y ξ))) :
    C.Near n (law fun p : Ξ × Ω => X p.1 p.2) (law fun p : Ξ × Ω' => Y p.1 p.2) :=
  Indist.law_prod h

theorem near_map {X : Ω → α} {Y : Ω' → α} (h : C.Near n (law X) (law Y)) (Φ : α → β) (shift : IsShift Φ) :
    C.Near n (law fun ω => Φ (X ω)) (law fun ω => Φ (Y ω)) :=
  near_of (Indist.map_shift h shift) (law_map X Φ).symm (law_map Y Φ).symm

end Coins

section Circuits
variable {α β : Type} [Bits α] [Bits β] {s t : ℕ}

/-- Copying wires costs nothing. -/
theorem wires (f : α → β) (h : IsProj f := by fun_prop) : HasCirc f 0 := h.hasCirc

theorem circ_when [Zero β] {b : α → F2} {f : α → β} (hb : HasCirc b s) (hf : HasCirc f t) :
    HasCirc (fun x => when (b x) (f x)) (s + t + 3 * len β) :=
  (hb.ite hf (wires fun _ => (0 : β))).congr fun _ => rfl

theorem circ_choose {T : α → F2 → β} {b : α → F2} (hT : HasCirc T s) (hb : HasCirc b t) :
    HasCirc (fun x => T x (b x)) (s + t + 2 * (1 + 2 * len β)) :=
  (hT.lookup hb).mono (by rw [ZMod.card, len_F2])

/-- One lookup in each of several tables. -/
theorem circ_lookups {Q A : Type} [Fintype Q] [Bits A] [Faithful A] [Fintype A] {T : α → Q → A → β} {a : α → Q → A}
    (hT : HasCirc T s) (ha : HasCirc a t) :
    HasCirc (fun x q => T x q (a x q)) (s + t + Fintype.card Q * (Fintype.card A * (len A + 2 * len β))) :=
  HasCirc.comp₂ (φ := fun (T : Q → A → β) (a : Q → A) q => T q (a q))
    (HasCirc.pi_const fun q =>
      ((wires fun p : (Q → A → β) × (Q → A) => p.1 q).lookup (wires fun p => p.2 q)).mono (by omega)) hT ha

end Circuits

end CircuitMinimization.Sums.Garbling
