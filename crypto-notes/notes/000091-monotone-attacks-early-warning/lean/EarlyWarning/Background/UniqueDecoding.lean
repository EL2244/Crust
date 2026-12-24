import EarlyWarning.Background.Monotone
import EarlyWarning.Background.RandomCode
import Shared.LinearAlgebra.Numerical

/-! # Unique decoding, and decoders that find the errors inside a set of positions -/

noncomputable section
namespace EarlyWarning
open Matrix

/-- A syndrome has at most one preimage of weight at most `t`. -/
def UniquelyDecodable (H : ParityCheck) : Prop := Set.InjOn H.mulVec {e | hammingNorm e ≤ t}

theorem pr_uniquelyDecodable : 1 - 1 / 2 ^ 100 ≤ randomCode.pr UniquelyDecodable := by
  have q_large : (1 : ℝ) < q := by norm_num [q_eq]
  have q_pos := sub_pos.2 q_large
  have each (S : Finset Position) :
      (randomCode.pr fun H => S.card ≤ 2 * t ∧ ¬LinearIndepOn 𝔽 H.col S) ≤ (q : ℝ) ^ (2 * t) / q ^ Fintype.card Row / (q - 1) := by
    have := pr_dependent_le S
    generalize Fintype.card Row = r, S.card = s at this ⊢
    by_cases small : s ≤ 2 * t
    · exact (Law.pr_mono _ fun _ h => h.2).trans (this.trans (by gcongr; exact q_large.le))
    · rw [Law.pr_eq_zero _ fun _ h => small h.1]
      positivity
  have cover (H) (h : ¬UniquelyDecodable H) : ∃ S : Finset Position, S.card ≤ 2 * t ∧ ¬LinearIndepOn 𝔽 H.col S := by
    by_contra! none
    refine h fun e (he : _ ≤ t) e' (he' : _ ≤ t) => eq_of_independent (none (supp e ∪ supp e') ?_) fun i hi => ?_
    · exact (Finset.card_union_le _ _).trans (by rw [card_supp, card_supp]; omega)
    · simp only [Finset.mem_union, mem_supp, not_or, not_not] at hi
      rw [hi.1, hi.2]
  have := (Law.pr_mono _ cover).trans (Law.pr_exists_le_card_mul_const _ each)
  rw [Law.pr_not, Fintype.card_finset, Nat.cast_pow] at this
  refine sub_le_comm.1 (this.trans ?_)
  rw [card_position, card_row, q_eq, t_eq]
  numerical

variable {Coins : Type} {coins : Law Coins} {A : Decoder Coins}

theorem success_decoding (v : ℕ) :
    (decoding coins).success A v = randomCode.ex fun H => coins.ex fun c => (χ v).pr fun e => A (H, H *ᵥ e, c) = some e := rfl

theorem density_inside (V : Finset Position) (v : ℕ) :
    density {x : List Error | x.length ≤ v ∧ ∀ a ∈ x, a.1 ∈ V} v = (V.card / 65536) ^ v := by
  have := pr_randomList_forall (fun a : Error => a.1 ∈ V) v
  rw [pr_unif_fst (· ∈ V), pr_unif_mem, card_position, Nat.cast_ofNat] at this
  rw [← this, density]
  exact Law.pr_congr_support _ fun x hx => and_iff_right (mem_support_randomList.1 hx).le

/-- A decoder is monotone if, on most matrices, it finds the errors whenever they lie among `b` positions that its coins choose. -/
theorem isMonotone_of_finds_inside {s a : ℝ} {b : ℕ} (good : ParityCheck → Coins → Prop) (V : Coins → Finset Position)
    (card : ∀ c, (V c).card = b) (finds : ∀ H c, good H c → ∀ e, hammingNorm e ≤ t → supp e ⊆ V c → A (H, H *ᵥ e, c) = some e)
    (hs : 2 ^ (-s) ≤ (b / 65536 : ℝ) ^ t) (ha : ∀ c, 2 ^ (-a) ≤ randomCode.pr (good · c)) :
    (decoding coins).IsMonotone A (s + a) a := by
  refine Problem.isMonotone_of_good (fun ρ => good ρ.1 ρ.2) (fun ρ => {x | x.length ≤ t ∧ ∀ a ∈ x, a.1 ∈ V ρ.2})
    (fun ρ x hx y hy => ?_) (fun ρ => by rw [density_inside, card]) (fun ρ hρ x hx => ?_) hs
    ((Law.const_le_ex coins ha).trans (Law.pr_prod' randomCode coins fun ρ => good ρ.1 ρ.2).ge)
  · have sub : y ⊆ x := hy.elim (·.subset) (·.subset)
    exact ⟨le_trans (hy.elim (·.length_eq.le) (·.length_le)) hx.1, fun a ha => hx.2 a (sub ha)⟩
  · refine finds ρ.1 ρ.2 hρ _ ((hammingNorm_errorVector_le x).trans hx.1) fun i hi => by_contra fun outside => ?_
    exact mem_supp.1 hi (errorVector_eq_zero fun a ha e => outside (e ▸ hx.2 a ha))

end EarlyWarning
