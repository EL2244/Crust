import BlockCiphers.SchemeSecurity.Background.Circuits.ShamirSecretSharing
import ThreeXors.ThreeObjects.HintProblem.GuessingAnyHiddenBit

/-! Finding a hidden bit of a hint problem with one-sided coordinates reduces, with an additional error, to finding
all hidden bits of one with only two-sided coordinates (`Finds.oneSided`). Each one-sided label for 0 becomes a
secret whose Shamir shares are masked by the other one-sided labels for 1, and every threshold is tried. -/

noncomputable section

namespace Pke.Kdm

open Finset Polynomial Shamir

namespace Coord

open Classical

variable (c : Coord) {K : Type} [Field K] [Fintype K] [Bits K] [LinearBits K] (ξ : Option c.X ↪ K) {τ : ℕ}

variable (K) in
/-- The pad of an entry consists of the new entry and one mask per shared secret. -/
abbrev Pad : Type := K × (c.X → K)

/-- The indicator of the one-sided coordinates whose value is 1. -/
noncomputable def live (x : c.X → F2) (a : c.X) : F2 := if c.one a then x a else 0
/-- The shares of the secret of a; the masks come from the entries for the value 1 at the one-sided
coordinates other than a. -/
noncomputable def masked (p : c.X → degreeLT K τ) (T : c.X → F2 → c.Pad K) (a a' : c.X) : K :=
  if c.one a' ∧ a' ≠ a then value ξ (p a) (some a') + (T a' 1).2 a else 0
/-- The new matrix, in which the entry for the value 0 of a one-sided coordinate is its secret. -/
noncomputable def filled (p : c.X → degreeLT K τ) (T : c.X → F2 → c.Pad K) (a : c.X) (b : F2) : K :=
  if c.one a ∧ b = 0 then value ξ (p a) none else (T a b).1
/-- The new function, computed from the masked shares C and the pads G of the old values. -/
noncomputable def opened (G : c.X → c.Pad K) (C : c.X → c.X → K) (z : c.X → F2) (a : c.X) : K :=
  if c.live (1 + z) a = 1 then recover ξ (c.live z) fun a' => C a a' + (G a').2 a else (G a).1

variable {c}

theorem isProj_live : IsProj c.live := by unfold live; fun_prop

omit [Fintype K] in
theorem hasCirc_opened : HasCirc (fun p : (c.X → c.Pad K) × (c.X → c.X → K) × (c.X → F2) => c.opened ξ p.1 p.2.1 p.2.2)
    (Fintype.card c.X * (Fintype.card c.X * (Fintype.card c.X * (len K * (2 * len K + 5)) + 2 * len K + 1) +
      3 * len K)) := by
  refine .pi_const fun a => ?_
  have test : HasCirc (fun p : (c.X → c.Pad K) × (c.X → c.X → K) × (c.X → F2) => c.live (1 + p.2.2) a)
      (len (c.X → F2)) := ((IsProj.apply a).comp isProj_live).comp_circ (IsShift.hasCirc (by fun_prop))
  have shares : HasCirc (fun (p : (c.X → c.Pad K) × (c.X → c.X → K) × (c.X → F2)) a' => p.2.1 a a' + (p.1 a').2 a) _ :=
    .pi_const fun a' => .add (IsProj.hasCirc (s := 0) (by fun_prop)) (IsProj.hasCirc (s := 0) (by fun_prop))
  refine (test.ite ((hasCirc_recover ξ).comp₂ ((isProj_live.comp IsProj.id.snd.snd).hasCirc (s := 0)) shares)
    (IsProj.hasCirc (s := 0) (by fun_prop))).mono (le_of_eq ?_)
  simp only [len_fun, len_F2]
  ring

theorem live_eq_one {x : c.X → F2} {a : c.X} : c.live x a = 1 ↔ c.one a ∧ x a = 1 := by
  by_cases h : c.one a <;> simp [live, h]

/-- The new matrix is planted when the threshold equals the number of one-sided coordinates of value 1. -/
theorem law_filled {x : c.X → F2} (hτ : #{a | c.live x a = 1} = τ) (G : c.X → c.Pad K) :
    (law fun ω : (c.X → degreeLT K τ) × (c.X → F2 → c.Pad K) =>
      (c.masked ξ ω.1 (c.plant G x ω.2), c.filled ξ ω.1 (c.plant G x ω.2))) =
    law fun q : ((c.X → degreeLT K τ) × (c.X → F2 → c.Pad K)) × (c.X → F2 → K) =>
      (c.masked ξ q.1.1 (c.plant G x q.1.2), plant₂ (c.opened ξ G (c.masked ξ q.1.1 (c.plant G x q.1.2)) x) x q.2) := by
  -- change the secret of a live coordinate while leaving the visible shares as they are
  have vanish (a) (k : K) : ∃ q : degreeLT K τ, value ξ q none = (if c.live x a = 1 then k else 0) ∧
      ∀ a', c.live x a' = 1 → a' ≠ a → value ξ q (some a') = 0 := by
    split_ifs with ha
    · obtain ⟨q, h, h'⟩ := exists_vanishing ξ
        (hτ ▸ card_erase_lt_of_mem (a := a) (s := {a | c.live x a = 1}) (by simpa using ha)) k
      exact ⟨q, h, fun a' ha' ne => h' a' (by simp [ha', ne])⟩
    · exact ⟨0, eval_zero, fun _ _ _ => eval_zero⟩
  choose q secret share using vanish
  have twice (k : K) : k + k = 0 := LinearBits.add_self k
  rw [law_plant₂_of_shift (x := x) (fun u => (fun a => q a (u a), fun a _ => (u a, fun a' =>
    value ξ (q a' (u a')) (some a)))) (fun ω u => funext₂ fun a a' => ?_) fun ω u a b => ?_]
  · refine law_congr fun ω => Prod.ext rfl (congrFun (congrFun (congrArg plant₂ (funext fun a => ?_)) _) _)
    have flip : 1 + x a = 1 ↔ x a = 0 := add_eq_left
    simp only [filled, opened, live_eq_one, Pi.add_apply, Pi.one_apply, flip]
    split_ifs with ha
    · refine (recover_eq ξ hτ _ fun a' ha' => ?_).symm
      obtain ⟨h1, h2⟩ := live_eq_one.1 ha'
      have ne : a' ≠ a := by rintro rfl; exact zero_ne_one (ha.2.symm.trans h2)
      simp [masked, plant, h1, h2, ne, add_assoc, twice]
    · simp only [plant, ha, not_false_eq_true, and_self, ite_true]
  · unfold masked
    split_ifs with h
    · rcases F2.eq_zero_or_one (x a') with hx | hx
      · simp [plant, hx, value_add, add_add_add_comm _ (value ξ (q a _) _), twice]
      · simp [plant, hx, value_add, share a _ a' (live_eq_one.2 ⟨h.1, hx⟩) h.2]
    · rfl
  · by_cases h : c.one a <;> rcases F2.eq_zero_or_one (x a) with hx | hx <;>
      rcases F2.eq_zero_or_one b with rfl | rfl <;> simp [filled, plant, value_add, secret, live, h, hx]

/-- Find the assignment for each threshold and check the entry for the value 1 at a₀. A false match
requires a uniform entry to fall in the small set B. -/
theorem Finds.oneSided {D : Type} [Bits D] {S T : ℕ} {η : ℝ} {G : D → (c.X → F2) → c.X → c.Pad K}
    (hG : HasCirc (fun p : D × _ => G p.1 p.2) T) {a₀ : c.X} {B : Finset K}
    (hB : ∀ d z, (G d z a₀).1 ∈ B)
    (h : (two c.X).Finds (fun (d : D × (c.X → c.X → K)) z => c.opened ξ (G d.1 z) d.2 z) (fun z => z) S η) :
    c.Finds G (· a₀) ((Fintype.card c.X + 1) *
      (T + S + len D + (Fintype.card c.X + 1) ^ 2 * len K + len K + 1) + 1) (η + #B / Fintype.card K) := by
  obtain ⟨Ω, _, _, A, hA, e⟩ := h
  let Thr := Fin (Fintype.card c.X + 1)
  let guess (ω : Ω × ∀ τ : Thr, c.X → degreeLT K τ) (p : D × (c.X → F2 → c.Pad K)) (τ : Thr) : c.X → F2 :=
    A ω.1 ((p.1, c.masked ξ (ω.2 τ) p.2), c.filled ξ (ω.2 τ) p.2)
  refine ⟨_, inferInstance, inferInstance,
    fun ω p => if ∃ τ, (G p.1 (guess ω p τ) a₀).1 = (p.2 a₀ 1).1 then 1 else 0, fun ω => ?_, fun d x => ?_⟩
  · have check (τ : Thr) := (IsProj.comp_circ (g := fun y : c.X → c.Pad K => (y a₀).1) (by fun_prop)
      (hG.comp ((IsProj.id.fst.hasCirc (s := 0)).prodMk ((hA ω.1).comp (IsShift.hasCirc
        (f := fun p : D × (c.X → F2 → c.Pad K) => ((p.1, c.masked ξ (ω.2 τ) p.2), c.filled ξ (ω.2 τ) p.2))
        (by unfold masked filled; fun_prop)))))).eqTest
      (IsProj.hasCirc (f := fun p => (p.2 a₀ 1).1) (s := 0) (by fun_prop))
    refine (((HasCirc.prod_unary univ (fun _ y => y + 1) fun τ _ => check τ).op (fun y _ => y + 1)
      (IsProj.hasCirc (s := 0) (.const 0))).congr fun p => ?_).mono (le_of_eq ?_)
    · rw [← F2.prod_eq_ite (c := ¬∃ τ, (G p.1 (guess ω p τ) a₀).1 = (p.2 a₀ 1).1) _ _ (by simp [guess])]
      by_cases h : ∃ τ, (G p.1 (guess ω p τ) a₀).1 = (p.2 a₀ 1).1 <;> simp only [h, not_true, not_false_eq_true] <;> rfl
    · simp only [len_prod, len_fun, ZMod.card, card_univ, Thr, Fintype.card_fin]
      ring
  · have η0 : 0 ≤ η := (Law.pr_nonneg _ _).trans (e (d, 0) x)
    rcases F2.eq_zero_or_one (x a₀) with hx | hx
    · have entry : (law fun p : (Ω × ∀ τ : Thr, c.X → degreeLT K τ) × (c.X → F2 → c.Pad K) => (p.2 a₀ 1).1) = unif K :=
        (law_snd fun U : c.X → F2 → c.Pad K => (U a₀ 1).1).trans <|
          (law_comp (law_apply (K := fun _ => F2 → c.Pad K) a₀) fun V => (V 1).1).trans <|
          (law_comp (law_apply (K := fun _ : F2 => c.Pad K) 1) Prod.fst).trans (law_fst fun k => k)
      have small : (unif K).pr (· ∈ B) = #B / Fintype.card K := by simp [pr_unif]
      rw [← small, ← entry]
      refine (Law.pr_mono _ fun p hp => ?_).trans (le_add_of_nonneg_left η0)
      obtain ⟨τ, hτ⟩ : ∃ τ, (G d (guess p.1 (d, c.plant (G d x) x p.2) τ) a₀).1 = (p.2 a₀ 1).1 := by
        simpa [hx, plant] using hp
      exact (hτ ▸ hB .. : (p.2 a₀ 1).1 ∈ B)
    · let τ : Thr := ⟨#{a | c.live x a = 1}, Nat.lt_succ_of_le (card_le_univ _)⟩
      let Ξ := (c.X → degreeLT K τ) × (c.X → F2 → c.Pad K)
      let C (ω : Ξ) := c.masked ξ ω.1 (c.plant (G d x) x ω.2)
      have view : (law fun p : (Ω × ∀ τ : Thr, c.X → degreeLT K τ) × (c.X → F2 → c.Pad K) =>
            guess p.1 (d, c.plant (G d x) x p.2) τ) =
          (unif Ξ).bind fun ω => law fun q : Ω × (c.X → F2 → K) =>
            A q.1 ((d, C ω), plant₂ (c.opened ξ (G d x) (C ω) x) x q.2) := by
        rw [← law_prod fun r : Ξ × Ω × (c.X → F2 → K) =>
            A r.2.1 ((d, C r.1), plant₂ (c.opened ξ (G d x) (C r.1) x) x r.2.2),
          ← law_equiv (Equiv.prodAssoc ..).symm, law_left_comm (Ω := Ξ)]
        exact law_prod_congr fun ω => (law_comp_fst
          (fun _ => law_apply (K := fun τ : Thr => c.X → degreeLT K τ) τ) fun r : Ξ =>
          A ω ((d, C r), c.filled ξ r.1 (c.plant (G d x) x r.2))).trans
            (law_comp_congr (law_filled ξ (x := x) (τ := τ) rfl (G d x)) fun y => A ω ((d, y.1), y.2))
      have missed : ((unif _).pr fun p : (Ω × ∀ τ : Thr, c.X → degreeLT K τ) × (c.X → F2 → c.Pad K) =>
          guess p.1 (d, c.plant (G d x) x p.2) τ ≠ x) ≤ η := by
        rw [← pr_law _ (· ≠ x), view, Law.pr_bind, ← (unif Ξ).ex_const η]
        exact Law.ex_mono _ fun ω => by simpa only [plant_two, pr_law] using e (d, C ω) x
      refine (Law.pr_mono _ fun p hp found => hp ?_).trans (missed.trans (le_add_of_nonneg_right (by positivity)))
      exact (ite_eq_left (Exists.intro τ (by simp [found, plant, hx]))).trans hx.symm

end Coord

end Pke.Kdm
