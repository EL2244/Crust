import Shared.Quantum.Entropy.DataProcessing
import Shared.Quantum.Entropy.Subsystems

/-! # The basic inequalities for subsystems

The registers `a`, `b` and `c` are functions on the basis, and `e` is everything else. Weak monotonicity and the inequality of
Araki and Lieb are strong subadditivity and subadditivity for a purification. -/

noncomputable section
namespace Shared.Quantum
open Matrix Finset
open scoped ComplexOrder
variable {Ω A B C E : Type} [Fintype Ω] [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype C] [DecidableEq C]
  [Fintype E]

local notation "S" => vonNeumannEntropy
attribute [local irreducible] vonNeumannEntropy reduce

theorem isChannel_reduce [DecidableEq Ω] {f : Ω → A} {g : Ω → E} (h : ∀ x y, f x = f y → g x = g y → x = y) :
    IsChannel (reduce f g) := by
  classical exact (isChannel_kraus (sum_reduceKraus h)).congr fun ρ => (reduce_eq_sum f g ρ).symm

omit [DecidableEq A] [DecidableEq B] [DecidableEq C] in
theorem onRight_traceLeft_eq_reduce (ρ : Op (A × B × C)) :
    onRight traceLeft ρ = reduce (fun p => (p.1, p.2.2)) (fun p => p.2.1) ρ :=
  let e : B × A × C ≃ A × B × C := ⟨fun p => (p.2.1, p.1, p.2.2), fun p => (p.2.1, p.1, p.2.2), fun _ => rfl, fun _ => rfl⟩
  (traceLeft_eq_reduce (ρ.submatrix e e)).trans (reduce_submatrix _ _ ρ e)

section
variable {ρ : Op Ω}

/-- Measuring a register does not decrease the entropy. -/
theorem vonNeumannEntropy_le_reduce_id [DecidableEq Ω] (h : ρ.PosSemidef) (g : Ω → E) : S ρ ≤ S (reduce (fun x => x) g ρ) :=
  (isChannel_reduce fun _ _ e _ => e).vonNeumannEntropy_le
    (reduce_id_eq_self fun _ _ ne => one_apply_ne (ne_of_apply_ne g ne)) h

theorem conditionalEntropy_reduce (a : Ω → A) (b : Ω → B) (e : Ω → E) (ρ : Op Ω) :
    conditionalEntropy (reduce (fun x => (a x, b x)) e ρ) =
      S (reduce (fun x => (a x, b x)) e ρ) - S (reduce b (fun x => (a x, e x)) ρ) := by
  rw [conditionalEntropy, traceLeft_eq_reduce, reduce_reduce]

theorem mutualInformation_reduce (a : Ω → A) (b : Ω → B) (e : Ω → E) (ρ : Op Ω) :
    mutualInformation (reduce (fun x => (a x, b x)) e ρ) =
      S (reduce a (fun x => (b x, e x)) ρ) + S (reduce b (fun x => (a x, e x)) ρ) - S (reduce (fun x => (a x, b x)) e ρ) := by
  rw [mutualInformation, traceLeft_eq_reduce, traceRight_eq_reduce, reduce_reduce, reduce_reduce]

/-- Strong subadditivity: S(ABC) + S(C) ≤ S(AC) + S(BC). -/
theorem strong_subadditivity (h : ρ.PosSemidef) (a : Ω → A) (b : Ω → B) (c : Ω → C) (e : Ω → E) :
    S (reduce (fun x => (a x, b x, c x)) e ρ) + S (reduce c (fun x => (a x, b x, e x)) ρ) ≤
      S (reduce (fun x => (a x, c x)) (fun x => (b x, e x)) ρ) + S (reduce (fun x => (b x, c x)) (fun x => (a x, e x)) ρ) := by
  have := conditionalMutualInformation_nonneg (posSemidef_reduce h (fun x => (a x, b x, c x)) e)
  rw [conditionalMutualInformation, onRight_traceLeft_eq_reduce, reduce_reduce, conditionalEntropy_reduce,
    conditionalEntropy_reduce] at this
  linarith

/-- Weak monotonicity: S(A) + S(B) ≤ S(AC) + S(BC). -/
theorem weak_monotonicity (h : ρ.PosSemidef) (a : Ω → A) (b : Ω → B) (c : Ω → C) (e : Ω → E) :
    S (reduce a (fun x => (b x, c x, e x)) ρ) + S (reduce b (fun x => (a x, c x, e x)) ρ) ≤
      S (reduce (fun x => (a x, c x)) (fun x => (b x, e x)) ρ) + S (reduce (fun x => (b x, c x)) (fun x => (a x, e x)) ρ) := by
  classical
  obtain ⟨ψ, rfl⟩ : ∃ ψ : Ket (Ω × Ω), ρ = traceRight (ketbra ψ ψ) :=
    have ⟨M, hM⟩ := exists_eq_mul_conjTranspose h
    ⟨fun p => M p.1 p.2, hM⟩
  have hψ := posSemidef_ketbra ψ
  simp only [traceRight_eq_reduce, reduce_reduce]
  -- Replace the two subsystems that contain A by their complements.
  refine (add_le_add ((vonNeumannEntropy_reduce_ketbra _ _ ψ).trans ?_).le (le_of_eq ?_)).trans
    ((strong_subadditivity hψ (fun p => (e p.1, p.2)) (fun p => c p.1) (fun p => b p.1) fun p => a p.1).trans
      (add_le_add ((vonNeumannEntropy_reduce_ketbra _ _ ψ).trans ?_).le (le_of_eq ?_))) <;>
  exact vonNeumannEntropy_reduce_congr hψ (fun _ _ => by grind) fun _ _ => by grind

end

/-! ## Two registers -/

variable {ρ : Op (A × B)}

/-- The inequality of Araki and Lieb. -/
theorem abs_vonNeumannEntropy_sub_le (h : IsDensity ρ) : |S (traceRight ρ) - S (traceLeft ρ)| ≤ S ρ := by
  have half {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] {ρ : Op (A × B)} (h : IsDensity ρ) :
      S (traceRight ρ) ≤ S ρ + S (traceLeft ρ) := by
    have wm := weak_monotonicity h.posSemidef Prod.fst (fun _ => ()) Prod.snd fun _ => ()
    have h₀ := vonNeumannEntropy_nonneg (h.reduce (f := fun _ => ()) (g := fun x => (x.1, x.2, ())) (by grind))
    rw [vonNeumannEntropy_reduce_congr h.posSemidef (f := Prod.fst) (f' := Prod.fst) (g' := Prod.snd) (by simp) (by simp),
      vonNeumannEntropy_reduce_congr h.posSemidef (f := fun x => ((), x.2)) (f' := Prod.snd) (g' := Prod.fst) (by simp) (by simp),
      show reduce (fun x => (x.1, x.2)) (fun _ => ((), ())) ρ = ρ from reduce_id_eq_self (by simp)] at wm
    rw [traceRight_eq_reduce, traceLeft_eq_reduce]
    linarith
  have other := half (h.submatrix (Equiv.prodComm B A))
  rw [vonNeumannEntropy_submatrix h.isHermitian] at other
  change S (traceLeft ρ) ≤ S ρ + S (traceRight ρ) at other
  exact abs_le.2 ⟨by linarith, by linarith [half h]⟩

theorem abs_conditionalEntropy_le (h : IsDensity ρ) : |conditionalEntropy ρ| ≤ S (traceRight ρ) := by
  rw [conditionalEntropy, abs_le]
  constructor <;> linarith [vonNeumannEntropy_le_add h, (abs_le.1 (abs_vonNeumannEntropy_sub_le h)).1]

theorem mutualInformation_le_two_mul_left (h : IsDensity ρ) : mutualInformation ρ ≤ 2 * S (traceRight ρ) := by
  rw [mutualInformation]; linarith [(abs_le.1 (abs_vonNeumannEntropy_sub_le h)).1]

theorem mutualInformation_le_two_mul_right (h : IsDensity ρ) : mutualInformation ρ ≤ 2 * S (traceLeft ρ) := by
  rw [mutualInformation]; linarith [(abs_le.1 (abs_vonNeumannEntropy_sub_le h)).2]

end Shared.Quantum
