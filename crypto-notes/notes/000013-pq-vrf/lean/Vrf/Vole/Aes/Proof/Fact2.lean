import Vrf.Vole.Aes.Proof.Fact2Pairs
import Vrf.Vole.Aes.Proof.Fact3
/-! # Fact 2: twins at heights 1, 2 and 3 -/
noncomputable section
namespace Vrf.Vole.Aes
open Classical Finset Function
open scoped BigOperators
set_option linter.unusedSectionVars false
variable {Ω A Com : Type} [Fintype Ω] [AddCommGroup A] [Fintype A] (F : Form A) {tab : Ω → Tab A Com} {p q : ℝ} {k : ℕ}

namespace Form
theorem same_congr {w w' : Tab A Com} (c : w.C = w'.C) (h : ℕ) (π : List Bool)
    (e : ∀ t, π.length ≤ t → t < π.length + h → w.G t = w'.G t) : F.Same w h π = F.Same w' h π := by
  induction h generalizing π with
  | zero => funext u v; simp [Same, c]
  | succ h ih =>
    funext u v
    simp only [Same, step, e π.length le_rfl (by omega)]
    exact forall_congr fun b => by rw [ih (b :: π) fun t h1 h2 => e t (by simp at h1; omega) (by simp at h2; omega)]
theorem cap_congr {w w' : Tab A Com} (c : w.C = w'.C) (n h : ℕ) (e : ∀ t, F.D ≤ t + h → t < F.D → w.G t = w'.G t) :
    F.Cap w n h ↔ F.Cap w' n h :=
  forall₂_congr fun π a => by
    simp only [cls, F.same_congr c h π fun t h1 h2 => e t (by have := a.1; omega) (by have := a.1; omega)]
theorem cap_setG (w : Tab A Com) {t h : ℕ} (g : A → A) (n : ℕ) (e : t + h < F.D) : F.Cap (w.setG t g) n h ↔ F.Cap w n h :=
  F.cap_congr (w := w.setG t g) (w' := w) rfl n h fun s h1 _ => by simp [Tab.setG, update_of_ne (show s ≠ t by omega)]
theorem same_refl (w : Tab A Com) (h : ℕ) (π : List Bool) (u : A) : F.Same w h π u u := by
  induction h generalizing π u with
  | zero => rfl
  | succ h ih => exact fun b => ih _ _
theorem same_symm {w : Tab A Com} {h : ℕ} {π : List Bool} {u v : A} (e : F.Same w h π u v) : F.Same w h π v u := by
  induction h generalizing π u v with
  | zero => exact e.symm
  | succ h ih => exact fun b => ih (e b)
theorem same_trans {w : Tab A Com} {h : ℕ} {π : List Bool} {u v x : A} (e : F.Same w h π u v) (e' : F.Same w h π v x) :
    F.Same w h π u x := by
  induction h generalizing π u v x with
  | zero => exact e'.trans e
  | succ h ih => exact fun b => ih (e b) (e' b)

/-- The argument of a child, from the node's argument and its cipher value. -/
def kid (b : Bool) (π : List Bool) (z : A × A) : A := z.2 + F.φ b z.1 + F.κ (b :: π)
theorem kid_inj {π : List Bool} {z z' : A × A} (h : F.kid false π z = F.kid false π z') (h' : F.kid true π z = F.kid true π z') :
    z = z' := by
  simp only [kid, add_left_inj] at h h'
  have e : z.1 = z'.1 := F.sides (by
    show F.φ true z.1 - F.φ false z.1 = F.φ true z'.1 - F.φ false z'.1
    rw [← add_sub_add_left_eq_sub _ _ z.2, h, h', add_sub_add_left_eq_sub])
  exact Prod.ext e (by rw [e] at h; exact add_right_cancel h)
variable (w : Tab A Com)
def Rel (h : ℕ) (π : List Bool) (z z' : A × A) : Prop := ∀ b, F.Same w h (b :: π) (F.kid b π z) (F.kid b π z')
theorem same_setG (h : ℕ) (π : List Bool) (g : A → A) (u v : A) :
    F.Same (w.setG π.length g) (h + 1) π u v ↔ F.Rel w h π (u, g u) (v, g v) :=
  forall_congr' fun b => by
    rw [F.same_congr (w := w.setG π.length g) (w' := w) rfl h _ fun t h1 _ => by
      simp [Tab.setG, update_of_ne (show t ≠ π.length by simp at h1; omega)]]
    simp [step, kid, Tab.setG]
/-- The ordered pairs of twins at a node. -/
def twins (h : ℕ) (π : List Bool) : Finset (A × A) := {z | z.1 ≠ z.2 ∧ F.Same w h π z.1 z.2}
variable {F w} {n h : ℕ} {π : List Bool}
theorem At.kid (a : F.At (h + 1) π) (b : Bool) : F.At h (b :: π) := ⟨by have := a.1; simp; omega, by simp⟩
theorem rel_le (c : F.Cap w n h) (a : F.At (h + 1) π) (z : A × A) : #{z' | F.Rel w h π z z'} ≤ n ^ 2 := by
  refine le_trans (card_le_card_of_injOn (t := ({v | F.Same w h (false :: π) (F.kid false π z) v} : Finset A) ×ˢ
    ({v | F.Same w h (true :: π) (F.kid true π z) v} : Finset A)) (fun y => (F.kid false π y, F.kid true π y))
    (fun y hy => ?_) fun y _ y' _ e => F.kid_inj (Prod.ext_iff.1 e).1 (Prod.ext_iff.1 e).2) ?_
  · have : F.Rel w h π z y := by simpa using hy
    simpa using ⟨this false, this true⟩
  · rw [card_product, sq]; exact Nat.mul_le_mul (c _ (a.kid _) _) (c _ (a.kid _) _)
theorem card_rel_le {α : Type} [Fintype α] {T : α → α → Prop} {m : ℕ} (e : ∀ a, #{b | T a b} ≤ m) :
    #{z : α × α | T z.1 z.2} ≤ Fintype.card α * m := by
  rw [card_eq_sum_card_fiberwise (f := Prod.fst) (t := univ) (by simp)]
  refine le_of_le_of_eq (sum_le_card_nsmul _ _ m fun a _ => le_trans (card_le_card_of_injOn Prod.snd (fun z hz => ?_)
    fun z hz z' hz' e => ?_) (e a)) (by simp)
  · simp at hz ⊢; rw [← hz.2]; exact hz.1
  · simp at hz hz'; exact Prod.ext (hz.2.trans hz'.2.symm) e
theorem related_all (c : F.Cap w n h) (a : F.At (h + 1) π) : #(related (F.Rel w h π)) ≤ (Fintype.card A * n) ^ 2 :=
  le_trans (card_le_card fun z => by simp +contextual [mem_related]) ((card_rel_le (rel_le c a)).trans_eq (by rw [Fintype.card_prod]; ring))
theorem related_twins (c : F.Cap w n h) (a : F.At (h + 1) π) :
    #(related (F.Rel w h π)) ≤ (#(F.twins w h (false :: π)) + #(F.twins w h (true :: π))) * (Fintype.card A * n) := by
  let S (b) : Finset (A × A) := {z | F.Same w h (b :: π) z.1 z.2}
  have s (b) : #(S b) ≤ Fintype.card A * n := card_rel_le (c _ (a.kid b))
  refine le_trans (card_le_card_of_injOn (t := F.twins w h (false :: π) ×ˢ S true ∪ S false ×ˢ F.twins w h (true :: π))
    (fun z => ((F.kid false π z.1, F.kid false π z.2), (F.kid true π z.1, F.kid true π z.2))) (fun z hz => ?_) fun z _ z' _ e => ?_) ?_
  · obtain ⟨n, r⟩ := mem_related.1 hz
    have : F.kid false π z.1 ≠ F.kid false π z.2 ∨ F.kid true π z.1 ≠ F.kid true π z.2 := by
      by_contra! e; exact n (congrArg _ (F.kid_inj e.1 e.2))
    simpa [twins, S, r false, r true] using this
  · simp only [Prod.mk.injEq] at e; exact Prod.ext (F.kid_inj e.1.1 e.2.1) (F.kid_inj e.1.2 e.2.2)
  · refine (card_union_le ..).trans ?_
    rw [card_product, card_product, add_mul, mul_comm #(S false)]; gcongr <;> exact s _
end Form

variable {F} [Nonempty Ω] (H : Rand tab F.D p q k) (hp : 0 ≤ p) {n h : ℕ} {π : List Bool} (a : F.At (h + 1) π)
  {P : Tab A Com → Prop} (inv : ∀ w g, P (w.setG π.length g) ↔ P w)
include H a in
theorem Rand.at : Spread (fun ω => (tab ω).G π.length) p 4 :=
  H.node _ (List.length_pos_iff.2 a.2) (by have := a.1; omega)
include H a inv
/-- One step: means over the cipher of the node's level, for a property P of the tables below it. -/
theorem step_mean (f : Tab A Com → ℝ) (r : ℝ → ℝ)
    (e : ∀ w, P w → 𝔼 ω, f (w.setG π.length ((tab ω).G π.length)) ≤ r #(related (F.Rel w h π))) :
    𝔼 ω, ind (P (tab ω)) * f (tab ω) ≤ 𝔼 ω, ind (P (tab ω)) * r #(related (F.Rel (tab ω) h π)) := by
  refine H.condG π.length (f := fun w => ind (P w) * f w) (h := fun w => ind (P w) * r #(related (F.Rel w h π))) fun w => ?_
  simp only [inv, ← mul_expect]
  by_cases c : P w
  · simpa [ind_pos c] using e w c
  · simp [ind_neg c]
theorem step_twins : 𝔼 ω, ind (P (tab ω)) * #(F.twins (tab ω) (h + 1) π) ≤
    (𝔼 ω, ind (P (tab ω)) * #(related (F.Rel (tab ω) h π))) * p ^ 2 := by
  refine (step_mean H a inv (fun w => #(F.twins w (h + 1) π)) (· * p ^ 2) fun w _ => ?_).trans_eq (by simp [expect_mul, mul_assoc])
  simpa only [Form.twins, F.same_setG] using pairs_mean (H.at a)
theorem step_square : 𝔼 ω, ind (P (tab ω)) * #(apartPairs (F.Same (tab ω) (h + 1) π)) ≤
    𝔼 ω, ind (P (tab ω)) * (#(related (F.Rel (tab ω) h π)) * p ^ 2) ^ 2 := by
  refine step_mean H a inv (fun w => #(apartPairs (F.Same w (h + 1) π))) (fun x => (x * p ^ 2) ^ 2) fun w _ => ?_
  have e (g) : F.Same (w.setG π.length g) (h + 1) π = fun u v => F.Rel w h π (u, g u) (v, g v) := by
    funext u v; exact propext (F.same_setG ..)
  simpa only [e] using pairs_square (H.at a)
omit H a inv in
theorem pr_and (E E' : Ω → Prop) : pr (fun ω => E ω ∧ E' ω) = 𝔼 ω, ind (E ω) * ind (E' ω) :=
  expect_congr rfl fun ω _ => by by_cases c : E ω <;> simp [ind, c]
include hp in
theorem step_three (c : ∀ w, P w → F.Cap w n h) : pr (fun ω => P (tab ω) ∧ ∃ u, 3 ≤ F.cls (tab ω) (h + 1) π u) ≤
    (𝔼 ω, ind (P (tab ω)) * #(related (F.Rel (tab ω) h π))) * p ^ 2 * (n ^ 2 * p) := by
  rw [pr_and]
  refine (step_mean H a inv (fun w => ind (∃ u, 3 ≤ F.cls w (h + 1) π u)) (· * p ^ 2 * (n ^ 2 * p)) fun w hw => ?_).trans_eq
    (by simp [expect_mul, mul_assoc])
  simpa only [Form.cls, F.same_setG, expect_ind, Nat.cast_pow] using pairs_three (Form.rel_le (c w hw) a) hp (H.at a)
theorem step_four (c : ∀ w, P w → F.Cap w n h) : pr (fun ω => P (tab ω) ∧ ∃ u, 4 ≤ F.cls (tab ω) (h + 1) π u) ≤
    (𝔼 ω, ind (P (tab ω)) * #(related (F.Rel (tab ω) h π))) * p ^ 2 * (n ^ 2 * p) ^ 2 := by
  rw [pr_and]
  refine (step_mean H a inv (fun w => ind (∃ u, 4 ≤ F.cls w (h + 1) π u)) (· * p ^ 2 * (n ^ 2 * p) ^ 2) fun w hw => ?_).trans_eq
    (by simp [expect_mul, mul_assoc])
  simpa only [Form.cls, F.same_setG, expect_ind, Nat.cast_pow] using pairs_four (Form.rel_le (c w hw) a) (H.at a)
end Vrf.Vole.Aes
