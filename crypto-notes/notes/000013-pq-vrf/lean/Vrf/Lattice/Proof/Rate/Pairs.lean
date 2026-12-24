import Vrf.Lattice.Proof.Rate.Pairs.Blur
import Vrf.Lattice.Proof.Rate.Pairs.Apart
import Vrf.Lattice.Proof.Rate.Inside
/-! # What two symbols read is nearly independent -/
noncomputable section
namespace Vrf.Lattice.Rate
open Classical Common Finset Function Vrf.Leftover Vrf.Streams Streams
open scoped ENNReal
namespace Pairs
variable {P : Params}

/-! ## One symbol after what comes before it, and two symbols -/
variable {S : Secrets P} {δ : ℝ≥0∞} (h : Shape P)
  (I1 : ∀ π : Fin 2 → _, π.Injective → Inner (multiples 4 _) δ (fun u => ({u.1 with A1 := 0}, u.2)) (·.2.2) fun u y =>
    atPlaces P.L1.q π ((Head.make u.1 S).K1.phase (low y.1) y.2.1))
  (I2 : ∀ π : Fin 2 → _, π.Injective → Inner (multiples 4 _) δ (fun u => ({u.1 with A2 := 0}, u.2)) (·.2.2.2) fun u y =>
    atPlaces P.L2.q π ((Head.make u.1 S).K2.phase (low y.1) (y.first (.make u.1 S))))
/-- The weight does not read the matrix of the symbol's layer. -/
def Before (r : Drawn P → State P → ℝ≥0∞) : Sym P → Prop
  | .inr (.inr (.inl _)) => ∀ u, r ({u.1 with A1 := 0}, u.2) = r u
  | .inr (.inr (.inr _)) => ∀ u, r ({u.1 with A2 := 0}, u.2) = r u
  | _ => True
theorem seen_first (S : Secrets P) (u : Drawn P) (y : State P) (j : Calls P.L1 P.n1) :
    seen (.make {u.1 with A2 := 0} S) y (.inr (.inr (.inl j))) = seen (.make u.1 S) y (.inr (.inr (.inl j))) := by
  simp only [seen, Head.make]
include h I1 I2
theorem after (j : Sym P) {r : Drawn P → State P → ℝ≥0∞} (r1 : ∀ u y, r u y ≤ 1) (b : Before r j)
    (p : ∀ u y a, r u (put y j a) = r u y) {F : ℤ × ℤ → ℝ≥0∞} (f : ∀ x, F x ≤ 1) :
    Near δ (fun u => mean (inside P) fun y => r u y * F (seen (.make u.1 S) y j))
      fun u => mean (inside P) (r u) * mean (ideal P j) F := by
  rcases j with j | j | j | j
  · exact .of_eq fun u => (apart _ (p u) fun a => F (0, a)).trans (by rw [ideal, mean_map]; rfl)
  · exact .of_eq fun u => (apart _ (p u) fun a => F (0, a)).trans (by rw [ideal, mean_map]; rfl)
  · exact (single h.fours.1 h.fours.2.2.1 Prod.fst I1 r1 b j f).congr (fun _ => rfl) fun u => by
      rw [ideal, mean_callLaw]; exact (apart _ (p u) _).symm
  · exact (single h.fours.2.1 h.fours.2.2.2 id I2 r1 b j f).congr (fun _ => rfl) fun u => by
      rw [ideal, mean_callLaw]; exact (apart _ (p u) _).symm
variable {F F' : ℤ × ℤ → ℝ≥0∞} (f : ∀ x, F x ≤ 1) (f' : ∀ x, F' x ≤ 1)
include f f'
theorem later (j j' : Sym P) (b : Before (fun u y => F (seen (.make u.1 S) y j)) j')
    (p : ∀ K y a, seen K (put y j' a) j = seen K y j) :
    Near (δ + δ) (fun u => mean (inside P) fun y => F (seen (.make u.1 S) y j) * F' (seen (.make u.1 S) y j'))
      fun _ => mean (ideal P j) F * mean (ideal P j') F' := by
  have one := after h I1 I2 j (r := fun _ _ => 1) (fun _ _ => le_rfl) (by rcases j with j | j | j | j <;> simp [Before])
    (fun _ _ _ => rfl) f
  simp only [one_mul, mean_const] at one
  exact (after h I1 I2 j' (fun _ _ => f _) b (fun u y a => by rw [p]) f').trans (one.mul (mean_le_one _ f'))
omit h I1 I2 f f' in
theorem bars (j j' : Sym P) (ne : j ≠ j') (g g' : ℤ → ℝ≥0∞) :
    mean (inside P) (fun y => 1 * (g (coef y j) * g' (coef y j'))) = mean (law j) g * mean (law j') g' := by
  have := apart j (r := fun _ => 1) (fun _ _ => rfl) g
  simp only [one_mul, mean_const] at this ⊢
  rw [apart j' (r := fun y => g (coef y j)) fun y a => by rw [coef_put, if_neg ne], this]
theorem both_near (j j' : Sym P) (ne : j ≠ j') :
    Near (δ + δ) (fun u => mean (inside P) fun y => F (seen (.make u.1 S) y j) * F' (seen (.make u.1 S) y j'))
      fun _ => mean (ideal P j) F * mean (ideal P j') F' := by
  have swap (b : Before (fun u y => F' (seen (.make u.1 S) y j')) j) (p : ∀ K y a, seen K (put y j a) j' = seen K y j') :=
    (later h I1 I2 f' f j' j b p).congr (fun u => mean_congr _ fun y _ => mul_comm (F _) _) fun _ => mul_comm (mean _ F) _
  have flat (K : Head P) (y : State P) (a : ℤ) := congrArg (fun x : ℤ => ((0 : ℤ), x)) ((coef_put y j' j a).trans (if_neg ne))
  rcases j with j | j | j | j <;> rcases j' with j' | j' | j' | j'
  · exact later h I1 I2 f f' _ _ trivial flat
  · exact later h I1 I2 f f' _ _ trivial flat
  · exact later h I1 I2 f f' _ _ (fun _ => by simp only [seen]) flat
  · exact later h I1 I2 f f' _ _ (fun _ => by simp only [seen]) flat
  · exact later h I1 I2 f f' _ _ trivial flat
  · exact later h I1 I2 f f' _ _ trivial flat
  · exact later h I1 I2 f f' _ _ (fun _ => by simp only [seen]) flat
  · exact later h I1 I2 f f' _ _ (fun _ => by simp only [seen]) flat
  · exact swap (fun _ => by simp only [seen]) fun _ _ _ => by simp only [seen, put]
  · exact swap (fun _ => by simp only [seen]) fun _ _ _ => by simp only [seen, put]
  · exact ((calls h.fours.1 h.fours.2.2.1 Prod.fst I1 (r := fun _ _ => 1) (fun _ _ => le_rfl) (fun _ => rfl)
      (fun e => ne (by rw [e])) f f').trans (.of_eq fun _ => bars _ _ ne _ _)).congr
      (fun _ => mean_congr _ fun _ _ => (one_mul _).symm) fun _ => by rw [ideal, ideal, mean_callLaw, mean_callLaw]; rfl
  · exact later h I1 I2 f f' _ _ (fun u => funext fun y => congrArg F (seen_first S u y j)) fun _ _ _ => by simp only [seen, put]
  · exact swap (fun _ => by simp only [seen]) fun _ _ _ => by simp only [seen, put]
  · exact swap (fun _ => by simp only [seen]) fun _ _ _ => by simp only [seen, put]
  · exact swap (fun u => funext fun y => congrArg F' (seen_first S u y j')) fun _ _ _ => by simp only [seen, put]
  · exact ((calls h.fours.2.1 h.fours.2.2.2 id I2 (r := fun _ _ => 1) (fun _ _ => le_rfl) (fun _ => rfl)
      (fun e => ne (by rw [e])) f f').trans (.of_eq fun _ => bars _ _ ne _ _)).congr
      (fun _ => mean_congr _ fun _ _ => (one_mul _).symm) fun _ => by rw [ideal, ideal, mean_callLaw, mean_callLaw]; rfl
end Pairs
open Pairs

theorem pairs : Pairs := fun P _ e h s S j j' ne f f' hf hf' => by
  have one {f : ℤ × ℤ → ℝ} (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) (x) : ENNReal.ofReal (f x) ≤ 1 := ENNReal.ofReal_le_one.2 (hf x).2
  obtain ⟨E, a, b⟩ := both_near (S := S) h
    (fun π i => transfer P _ _ _ e _ _ (fun c u y => atPlaces P.L1.q π ((Head.make u.1 S).K1.phase (low c) y.2.1)) h.half
      fun c => (s S c).1 π i)
    (fun π i => transfer P _ _ _ e _ _ (fun c u y => atPlaces P.L2.q π ((Head.make u.1 S).K2.phase (low c) (y.first (.make u.1 S))))
      h.half fun c => (s S c).2.1 π i) (one hf) (one hf') j j' ne
  refine (mean_mono _ fun u _ => ?_).trans (a.trans_eq (by ring))
  rw [Math.ex_eq_mean _ fun y => mul_nonneg (hf _).1 (hf' _).1, Math.ex_eq_mean _ fun x => (hf x).1,
    Math.ex_eq_mean _ fun x => (hf' x).1, ← ENNReal.toReal_mul]
  simp only [ENNReal.ofReal_mul (hf _).1]
  obtain e | e := eq_or_ne (E u) ⊤
  · simp [e]
  have t1 := mean_ne_top (inside P) fun y => mul_le_one' (one hf (seen (.make u.1 S) y j)) (one hf' (seen (.make u.1 S) y j'))
  have t2 := ENNReal.mul_ne_top (mean_ne_top (ideal P j) (one hf)) (mean_ne_top (ideal P j') (one hf'))
  refine ENNReal.ofReal_le_of_le_toReal (abs_sub_le_iff.2 ⟨?_, ?_⟩)
  · linarith [toReal_le_add t2 e (b u).1]
  · linarith [toReal_le_add t1 e (b u).2]
end Vrf.Lattice.Rate
