import ShannonKEM.Bridge.Means
import ShannonKEM.Bridge.Programs
import ShannonKEM.Definitions.Assumptions
import ShannonKEM.GeneralForm.OracleCircuits
import ShannonKEM.Specification.Equations
/-!
# The assumption, with rational numbers
-/
noncomputable section
namespace ShannonKEM.KEM.Bridge

theorem cast_Pr_errors (p : SD) (E : Bits (Fin p.n) → Prop) [DecidablePred E] :
    ((Pr fun e : OfWeight (Fin p.n) p.t => E e.1 : ℚ) : ℝ) =
      (∑ e ∈ p.errors, if E e then 1 else 0) / p.errors.card := by
  have mem (e) : e ∈ p.errors ↔ Nat.card {j // e j = 1} = p.t := by
    rw [SD.errors, Finset.mem_filter_univ, hammingNorm_eq_card_ones, card_filter_eq_card_subtype]
  show ((Pr fun e : {e : Bits (Fin p.n) // Nat.card {j // e j = 1} = p.t} => E e.1 : ℚ) : ℝ) = _
  rw [Pr, avg, finsum_eq_sum_of_fintype, Nat.subtype_card p.errors mem,
    Finset.sum_subtype (F := inferInstance) p.errors mem, Rat.cast_div, Rat.cast_sum,
    Rat.cast_natCast]
  simp only [cast_ind]

theorem decodingIsHard {p : SD} {cost : ℝ} {W : ℕ} (hard : p.IsHard cost) (le : W ≤ cost) :
    DecodingIsHard W p.n p.r p.t := by
  intro M cheap
  obtain ⟨E, -, cost, run⟩ := of_program (In := p.Instance) M fun q => q.2.elim (.inr q.1) fun j =>
    .inl (q.1, j)
  refine (Rat.cast_lt (K := ℝ)).1 (lt_of_eq_of_lt ?_
    ((hard E ((Nat.cast_le.2 (cost.trans cheap)).trans le)).trans_eq (by norm_num)))
  rw [cast_avg, SD.success, ← Law.ex_sum, ← Law.ex_div_const]
  refine Law.ex_congr _ fun H => Eq.trans ?_ (cast_Pr_errors p _)
  congr 2
  funext e
  rw [run]
  congr 2
  funext ⟨i, o⟩
  cases o <;> rfl

end ShannonKEM.KEM.Bridge
