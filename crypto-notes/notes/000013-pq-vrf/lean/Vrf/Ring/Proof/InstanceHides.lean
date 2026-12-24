import Vrf.Ring.Proof.Headline
import Vrf.Ring.Proof.Hashed
import Vrf.Vole.Statement.Direct
noncomputable section
namespace Vrf.Ring
open Common Classical Vrf.Ascon Vrf.Vole Fintype
set_option exponentiation.threshold 600

theorem wires_le (c : Fin 9 → ℕ) : 128 ≤ card (Wire c) := by
  have := card_le_of_injective (Sum.elim Wire.k1 Wire.k2 : ZMod 64 ⊕ ZMod 64 → Wire c) (by
    rintro (a | a) (b | b) h <;> cases h <;> rfl)
  simpa [ZMod.card] using this
theorem asconHides_of (H : WholeHidesDirect) : AsconHides := fun S X M h => by
  refine ⟨wholeLawful (S.whole X M) _ _ _ (S.outer X M), fun G RG E B q n fit => ?_⟩
  simp only
  split_ifs with hn
  · have dir : (S.outer X M).Direct
        (fun s w => Sum.elim 0 (Wires.honest s.2.1 s.2.2 w.1.key (S.digits w.2)).write) fun _ => ((), fun _ _ => ()) :=
      ⟨fun _ _ _ => rfl, fun _ => rfl, fun s w r => S.honest X M h.basis s w r _ (PMF.mem_support_pure_iff _ _ |>.2 rfl),
        fun s w _ _ => honest_ne_zero _ _ _ _, fun _ _ _ => rfl⟩
    have two : (2 : ℝ) ^ 128 ≤ 2 ^ card (Wire S.c) := pow_le_pow_right₀ one_le_two (wires_le _)
    refine (H (S.whole X M) _ _ _ (S.outer X M) _ _ (2 ^ 256) dir h.exact (S.graded X M) trivial four_pos
      (by positivity) ⟨by show _ ≤ (card S.z.Salt : ℝ); rw [h.salt]; norm_num, ?_⟩
      (by show _ ≤ (card S.z.D : ℝ); rw [h.digest]; norm_num) ?_ G RG E B q n fit).trans ?_
    · show _ ≤ (card S.z.Sent : ℝ) * min (2 ^ card (Wire S.c)) (card S.Seed : ℝ)
      rw [h.sent, h.seed, Nat.cast_pow, Nat.cast_ofNat, min_eq_right two, ← pow_add]
    · show _ ≤ (card S.Com : ℝ) ^ S.G.τ
      rw [h.com, Nat.cast_pow, Nat.cast_ofNat]; exact le_self_pow₀ (one_le_pow₀ one_le_two) h.groups.ne'
    · have a : (n.choose 5 : ℝ) ≤ n * (2 ^ 94) ^ 4 := by
        exact_mod_cast (Nat.choose_le_pow n 5).trans ((pow_succ' n 4).le.trans (by gcongr))
      have b : shared (S.whole X M).co n 4 ≤ n / 2 ^ 128 := by
        show (n.choose 5 : ℝ) / (card S.z.Sent : ℝ) ^ 4 ≤ _
        rw [h.sent, div_le_div_iff₀ (by positivity) (by positivity)]
        have : (0 : ℝ) ≤ n := by positivity
        push_cast; nlinarith
      have c : (((4 : ℕ) : ℝ) * q / (card S.Seed : ℝ)) = 4 * (q / 2 ^ 128) := by rw [h.seed]; push_cast; ring
      have d : (0 : ℝ) ≤ q / 2 ^ 128 := by positivity
      have e : (0 : ℝ) ≤ n / 2 ^ 128 := by positivity
      show ((4 : ℕ) : ℝ) * q / (card S.Seed : ℝ) + shared (S.whole X M).co n 4 + _ + _ ≤ _
      rw [c, show 5 * ((q : ℝ) + n) / 2 ^ 128 = 5 * (q / 2 ^ 128) + 5 * (n / 2 ^ 128) by ring]
      linarith
  · exact (sub_le_self _ ENNReal.toReal_nonneg).trans (ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using PMF.coe_le_one _ _))

end Vrf.Ring
