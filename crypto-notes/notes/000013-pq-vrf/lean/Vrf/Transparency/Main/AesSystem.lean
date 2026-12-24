import Vrf.Transparency.Statement.AesSystem
import Vrf.Transparency.Main.AsconSystem
import Vrf.Transparency.Proof.AesKeys
noncomputable section
namespace Vrf.Transparency
open Common Fintype Vrf.Nizk Vrf.Vole Nets
theorem aesRounds (K S : Type) [Field K] [Algebra F2 K] [Fintype S] [Nonempty S] {X : Type} (P : Block.Padding X Block) (ν D : ℕ) (o) :
    ∀ i, ((aesRotate K S P).jobs (ν := ν) o D i).z.steps.length ≤ 41 * ν + 648 := by
  rintro (_ | n)
  · exact (rounds_le _ 10 fun d => lg_le (by decide) _).trans (show ν + 128 + 40 * (ν + 10 + 3) ≤ _ by omega)
  · exact Nat.zero_le _
theorem theorem2Aes_of (hid : Conceals) : Theorem2Aes := by
  intro X S _ _ P H N _ c t ν D q n o e cut F J L Γ W A ht hc hf
  obtain ⟨once, sec, law, -⟩ := serves F _ _ _ _ _ _ _ e _ J _ (paddedSized c t).2.1 (aesRounds F.G.K S P ν D o)
  obtain ⟨stray, fr⟩ := fresh_block X _ _ S Block _ aesPerm P H (directoryLaw F e J)
  have := privacy _ X _ _ _ _ _ _ _ _ _ N L Γ id cut H (fun x => .pure (P.pad x)) _ _ _ _ _ _ _ q n A once law
    (hid F _ _ _ _ _ _ _ e _ J _ (paddedSized c t).2.1 (aesRounds F.G.K S P ν D o) (show 128 ≤ card Aes.Str by simp) ht) (fun w => congrFun sec w) hc stray hf
  rw [(paddedSized c t).2.2] at this
  erw [Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => congrArg abs (fr _ _).1] at this
  have c' : max (90752 + 2 * (41 * ν + 648) + 2 * F.z.counters) (90752 + 2 * (41 * ν + 648)) = 2 * c + 82 * ν + 92048 := by
    rw [show F.z.counters = c from rfl]; omega
  have b : (card Block : ℝ) = 2 ^ 128 := by rw [card_fun, ZMod.card, card_prod, card_fin, card_fin]; norm_num
  have d : (card (BitVec 128) : ℝ) / (card Block * (card Block - 1)) = 1 / (2 ^ 128 - 1) := by
    rw [← card_congr spelled.symm, b, ← div_div, div_self (by positivity)]
  rw [c', d, card_option, card_fin, mul_one_div] at this
  push_cast at this
  rwa [add_assoc (D : ℝ), one_add_one_eq_two] at this
theorem auditAes : AuditAes := by
  intro G X S Pk D N _ _ R H P c t ν m q p o e pub T F J L Γ W ε
  obtain ⟨-, -, law, x⟩ := serves F _ _ _ _ _ _ _ e _ J _ (paddedSized c t).2.1 (aesRounds F.G.K S P ν m o)
  rw [card_option, card_fin, Nat.cast_add, Nat.cast_add, Nat.cast_one, add_assoc (m : ℝ), one_add_one_eq_two] at x
  refine ⟨fun B a b => ?_, fun B h a b => ?_⟩
  · obtain ⟨u, v⟩ := Agreement.one_answer _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L pub T Γ W B
    exact (u law.start).trans (add_le_add_left (x _ _ _ H q 0 p _ (v q p a b).1 (v q p a b).2.1) _)
  · obtain ⟨u, v⟩ := Agreement.stays _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L pub T Γ W B
    exact (u (Agreement.one_to_one.2 _ _ _ _ _ _) h law.start).trans (add_le_add_left (x _ _ _ H q 0 p _ (v q p a b).1 (v q p a b).2.1) _)
end Vrf.Transparency
