import BeyondAlekhnovich.Garbling.Pads
import BeyondAlekhnovich.Conventions.Rules
import Shared.Probability.Coupling

/-!
# Adding noise to a pad in secret

Two pads can be added: their lists and secrets are joined, and their noises add up. The second pad may be chosen
according to the secrets of the first, provided that what is seen of it does not betray them.
-/

noncomputable section
namespace BeyondAlekhnovich
open Complexity Cryptography Filter Shared

variable {A B : ℕ → Type} {k k' : ℕ → ℕ}
  {V : ℕ → Type} [∀ n, AddCommGroup (V n)] [∀ n, Module F2 (V n)] [∀ n, Bits (V n)]
  {W : ℕ → Type} [∀ n, AddCommGroup (W n)] [∀ n, Module F2 (W n)] [∀ n, Bits (W n)] [hW : PolySpace W]

/-- For each `a` there is a pad of length `k` with the noise `noise n a`, and what is seen of it reveals nothing about
`a`. -/
def HiddenNoise (k : ℕ → ℕ) (noise : ∀ n, A n → Law (V n)) : Prop :=
  ∃ pad : ∀ n, A n → Law (PadData (Fin (k n)) (V n)), (∀ n a, (pad n a).map (·.2.2) = noise n a) ∧
    ∃ blind : ∀ n, Law ((Fin (k n) → V n) × V n),
      ∀ a : ∀ n, A n, Indistinguishable (fun n => (pad n (a n)).map PadData.view) blind

namespace HiddenNoise
variable {noise : ∀ n, A n → Law (V n)}

theorem comp (h : HiddenNoise k noise) (f : ∀ n, B n → A n) : HiddenNoise k fun n b => noise n (f n b) :=
  let ⟨pad, marginal, blind, hidden⟩ := h
  ⟨fun n b => pad n (f n b), fun n _ => marginal n _, blind, fun b => hidden fun n => f n (b n)⟩

/-- An event of negligible probability can be removed from the noise. -/
theorem cond (h : HiddenNoise k noise) {P : ∀ n, A n → V n → Prop} {ε : ℕ → ℝ} (hε : Negligible ε)
    (rare : ∀ᶠ n in atTop, ∀ a, ((noise n a).pr fun E => ¬P n a E) ≤ ε n) :
    HiddenNoise k fun n a => (noise n a).cond (P n a) := by
  obtain ⟨pad, marginal, blind, hidden⟩ := h
  refine ⟨fun n a => (pad n a).cond fun x => P n a x.2.2, fun n a => ?_, blind, fun a =>
    (Indistinguishable.of_close hε.polynomially (rare.mono fun n rare => ?_)).trans (hidden a)⟩
  · beta_reduce
    rw [← marginal, Law.cond_map]
  · have rare := rare (a n)
    rw [← marginal, Law.pr_map] at rare
    exact ((close_cond (pad n (a n)) fun x => P n (a n) x.2.2).mono rare).symm.map _

/-- A random linear map may be applied to the noise. -/
theorem map [hV : PolySpace V] (h : HiddenNoise k noise) (hk : PolyBounded k) (ρ : ∀ n, Law (B n))
    (Λ : ∀ n, B n → V n →ₗ[F2] W n) : HiddenNoise k fun n a => (noise n a).bind fun E => (ρ n).map fun b => Λ n b E := by
  obtain ⟨pad, marginal, blind, hidden⟩ := h
  have := PolyCard.fin hk; have := hV.linear; have := hW.linear
  have efficient (b : ∀ n, B n) :
      PolySize fun n (v : (Fin (k n) → V n) × V n) => ((fun i => Λ n (b n) (v.1 i), Λ n (b n) v.2)) :=
    polySize_of_affine fun n => .prodMk
      (.pi fun i => .linearMap _ ((IsAffine.apply (δ := fun _ => V n) i).comp IsAffine.id.fst)) (.linearMap _ IsAffine.id.snd)
  refine ⟨fun n a => (pad n a).bind fun x => (ρ n).map fun b => PadData.image (Λ n b) x, fun n a => ?_, _, fun a =>
    (Indistinguishable.of_eq fun n => ?_).trans
      ((hidden a).bind_map ρ (f := fun n v b => (fun i => Λ n b (v.1 i), Λ n b v.2)) efficient)⟩
  · exact Law.ext' fun φ => by simp only [← marginal, Law.ex_map, Law.ex_bind, PadData.image]
  · exact Law.ext' fun φ => by simp only [Law.ex_map, Law.ex_bind, PadData.view_image]

end HiddenNoise

variable [∀ n, Finite (V n)]

/-- An element of the form `G(ψ) + E` that looks uniform given `G` is a pad. -/
theorem CanLookUniform.exists_hasPad {P : ∀ n, V n → Prop}
    (h : CanLookUniform fun n (G : Fin (k n) → V n) T => ∃ ψ E, P n E ∧ T = combine G ψ + E) :
    ∃ noise, HasPad k noise ∧ ∀ᶠ n in atTop, ∀ E ∈ (noise n).support, P n E := by
  obtain ⟨μ, looks, form⟩ := h
  let ψ (n : ℕ) (x : (Fin (k n) → V n) × V n) := Classical.epsilon fun ψ => P n (x.2 - combine x.1 ψ)
  refine ⟨fun n => (μ n).map fun x => x.2 - combine x.1 (ψ n x),
    ⟨fun n => (μ n).map fun x => (x.1, ψ n x, x.2 - combine x.1 (ψ n x)), fun n => Law.map_map ..,
      looks.of_eq fun n => Law.ext' fun φ => by simp [Law.ex_map]⟩, form.mono fun n form E hE => ?_⟩
  obtain ⟨x, hx, rfl⟩ := Law.mem_support_map.1 hE
  obtain ⟨ψ', E, hE, eq⟩ := form x hx
  exact Classical.epsilon_spec (p := fun ψ => P n (x.2 - combine x.1 ψ)) ⟨ψ', by rwa [eq, add_sub_cancel_left]⟩

variable [hV : PolySpace V]

namespace HasPad
variable {noise : ∀ n, Law (V n)}

/-- The list of a pad may be numbered in any way, and may be shorter than `k`. -/
theorem of_law {κ : ℕ → Type} [∀ n, Fintype (κ n)] (pad : ∀ n, Law (PadData (κ n) (V n))) (hk : PolyBounded k)
    (short : ∀ᶠ n in atTop, Fintype.card (κ n) ≤ k n) (marginal : ∀ n, (pad n).map (·.2.2) = noise n)
    (looks : LooksUniformGiven fun n => (pad n).map PadData.view) : HasPad k noise := by
  have := PolyCard.fin hk; have := PolyCard.of_card (hk.of_eventually_le short); have := hV.linear
  obtain ⟨p, same⟩ := Filter.skolem.1 (short.mono fun n => PadData.exists_padding (κ n) (V n))
  refine ⟨fun n => (pad n).map fun x => ((p n).1 x.1, (p n).2 x.2.1, x.2.2), fun n => (Law.map_map ..).trans (marginal n),
    (looks.transform (fun n G => (p n).1 G) (fun _ _ => 0) (fun _ => .id)
      (fun n => (degLE_of_affine IsAffine.id).linearMap (p n).1) (fun _ => .const 0)
      (.of_forall fun _ => Function.surjective_id)).congr (.of_eventuallyEq (same.mono fun n same => ?_))⟩
  exact Law.ext' fun φ => by simp [Law.ex_map, same, PadData.view]

theorem mono (h : HasPad k noise) (hk : PolyBounded k') (le : ∀ᶠ n in atTop, k n ≤ k' n) : HasPad k' noise :=
  let ⟨pad, marginal, looks⟩ := h
  of_law pad hk (le.mono fun _ h => (Fintype.card_fin _).le.trans h) marginal looks

/-- A pad hides any further noise that is added to it. -/
theorem hides (h : HasPad k noise) (hk : PolyBounded k) (more : ∀ n, A n → Law (V n)) :
    HiddenNoise k fun n a => more n a + noise n := by
  obtain ⟨pad, marginal, looks⟩ := h
  have := PolyCard.fin hk
  refine ⟨fun n a => (more n a).bind fun m => (pad n).map fun x => (x.1, x.2.1, x.2.2 + m), fun n a => ?_,
    fun n => ((pad n).map Prod.fst).prod (unif (V n)), fun a => ((Indistinguishable.of_eq fun n => ?_).trans
      (looks.one_time_pad (fun n => more n (a n)) (fun _ m => m) (f := fun _ _ y => y)
        fun _ => .of_isProj fun _ => IsProj.id)).trans (.of_eq fun n => ?_)⟩
  · exact Law.ext' fun φ => by simp only [← marginal, ex_add_law, Law.ex_map, Law.ex_bind, add_comm (G := V n)]
  · exact Law.ext' fun φ => by simp only [Law.ex_map, Law.ex_bind, PadData.view, add_assoc]
  · exact Law.ext' fun φ => by simp only [Law.ex_map, Law.ex_bind, Law.ex_prod, Law.ex_const]

/-- **Hidden noise may depend on the secrets of a pad.** Here the noise of the pad is drawn in two steps, and `a` is the
outcome of the first. -/
theorem add_hidden {ρ : ∀ n, Law (A n)} {ν ν' : ∀ n, A n → Law (V n)} (h : HasPad k fun n => (ρ n).bind (ν n))
    (h' : HiddenNoise k' ν') (hk : PolyBounded k) (hk' : PolyBounded k') :
    HasPad (fun n => k n + k' n) fun n => (ρ n).bind fun a => ν n a + ν' n a := by
  obtain ⟨pad, marginal, looks⟩ := h
  obtain ⟨extra, marginal', blind, hidden⟩ := h'
  have := PolyCard.fin hk; have := PolyCard.fin hk'; have := hV.linear
  -- Draw the first pad together with `a`.
  choose joint coupling agree using fun n => Law.exists_coupling_of_map_eq (μ := pad n)
    (ρ := (ρ n).bind fun a => (ν n a).map fun E => (a, E)) (X := (·.2.2)) (Y := Prod.snd)
    ((marginal n).trans (Law.ext' fun _ => rfl))
  refine of_law (fun n => (joint n).bind fun w => (extra n w.2.1).map (PadData.join w.1)) (hk.add hk')
    (.of_forall fun _ => by simp) (fun n => Law.ext' fun φ => ?_) ?_
  · refine Eq.trans ?_ (congrArg (Law.ex · fun z => (ν' n z.1).ex fun E => φ (z.2 + E)) (coupling n).2)
    simp only [Law.ex_map, Law.ex_bind, ← marginal', PadData.join]
    exact Law.ex_congr_support _ fun w hw => by rw [← agree n w hw]
  -- What is seen of the second pad may be drawn independently, and then it is only a mask.
  let merge (n : ℕ) (v : (Fin (k n) → V n) × V n) (y : (Fin (k' n) → V n) × V n) := (Sum.elim v.1 y.1, v.2 + y.2)
  have masked : LooksUniformGiven fun n => (blind n).bind fun y => ((pad n).map PadData.view).map (merge n · y) :=
    .bind _ fun y _ => looks.transform (fun n G => Sum.elim G (y n).1) (fun n _ => (y n).2) (fun _ => .id)
      (fun _ => degLE_of_affine (affine_sumElim .id (.const _))) (fun _ => .const _)
      (.of_forall fun _ => Function.surjective_id)
  refine masked.congr (((Indistinguishable.of_eq fun n => ?_).trans (Indistinguishable.bind joint
    (f := fun n w => ((extra n w.2.1).map PadData.view).map (merge n (PadData.view w.1)))
    (g := fun n w => (blind n).map (merge n (PadData.view w.1))) fun w _ => (hidden fun n => (w n).2.1).map
      (polySize_of_affine fun n => ?_))).trans (.of_eq fun n => ?_))
  · exact Law.ext' fun φ => by simp only [Law.ex_map, Law.ex_bind, PadData.view_join, merge]
  · exact .prodMk (affine_sumElim (.const _) IsAffine.id.fst) (.add (.const _) IsAffine.id.snd)
  · simp only [← (coupling n).1, Law.map_map]
    exact Law.bind_comm ..

end HasPad

end BeyondAlekhnovich
