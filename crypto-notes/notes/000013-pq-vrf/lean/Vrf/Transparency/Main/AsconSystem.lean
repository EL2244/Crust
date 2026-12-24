import Vrf.Transparency.Statement.AsconSystem
import Vrf.Transparency.Main.Directory
import Vrf.Transparency.Proof.AsconKeys
import Vrf.Transparency.Main.Fresh
import Vrf.Transparency.Main.Privacy
import Vrf.Transparency.Main.Trees
import Vrf.Transparency.Main.Histories
import Vrf.Math.UnifHom
import Vrf.Vole.Gadget.Main
noncomputable section
namespace Vrf.Transparency
open Common Fintype Vrf.Nizk Vrf.Vole Vrf.Math Nets Alternating
theorem paddedSized : PaddedSized := fun _ t => by
  obtain ⟨a, b, c, -⟩ := Crt.exact_sets (11, 121) (by decide)
  have bits : ∀ n, card (Bits (Fin n)) = 2 ^ n := fun n => by rw [card_fun, ZMod.card, card_fin]
  have k : card (Crt.even 11 121).K = 2 ^ 128 := Gf.card
  have τ : 0 < 11 := by decide
  refine ⟨⟨a, k, (@Nat.card_eq_fintype_card _ (_)).symm.trans c, ⟨rfl, .inl ⟨rfl, rfl⟩⟩, bits 128, bits 128, τ, (bits 256).ge, (bits 256).ge⟩,
    ⟨a, k, (@Nat.card_eq_fintype_card _ (_)).symm.trans c, ⟨rfl, .inr ⟨rfl, rfl⟩⟩, bits 128, bits 128, τ, (bits 256).ge, (bits 256).ge⟩, fun dm g cap r => ?_⟩
  have : ∑ i : Fin 11, 2 ^ (Crt.depth 11 121 i - 1 + 1) = 22528 := by decide
  exact (congrArg₂ (4 * · + 2 * · + 2 * r + 16) this (Nat.card_eq_fintype_card.symm.trans b)).trans (by omega)
theorem rounds_le (z : Size) (g : ℕ) (h : ∀ d, z.lg d ≤ g) : z.steps.length ≤ z.ν + z.outs + z.top * (z.ν + g + 3) := by
  rw [z.count.2.2.1]
  exact Nat.add_le_add_left ((Finset.sum_le_card_nsmul _ _ (z.ν + g + 3) fun d _ => by have := h d; omega).trans (by simp)) _
theorem lg_le {l : List ℕ} {g : ℕ} (h : ∀ a ∈ l, a ≤ 2 ^ g) (d : ℕ) : Nat.clog 2 (l.getD d 0) ≤ g :=
  (Nat.clog_le_iff_le_pow one_lt_two).2 (by
    rw [List.getD_eq_getElem?_getD]
    cases e : l[d]? with
    | none => simp
    | some a => exact h a (List.mem_of_getElem? e))
theorem asconRounds : AsconRounds := fun K S _ _ _ _ long ν ν' D o o' => by
  constructor
  · rintro (_ | n)
    · exact (rounds_le _ 9 fun d => lg_le (by decide) _).trans (show ν + 320 + 24 * (ν + 9 + 3) ≤ _ by omega)
    · exact Nat.zero_le _
  · rintro (n | _ | _)
    · exact Nat.zero_le _
    · exact (rounds_le _ 10 fun d => lg_le (by cases long <;> decide) _).trans (show ν + 640 + 36 * (ν + 10 + 3) ≤ _ by omega)
    · exact (rounds_le _ 11 fun d => lg_le (by cases long <;> decide) _).trans (show ν' + 480 + 38 * (ν' + 11 + 3) ≤ _ by omega)
theorem key_share (long : Bool) : (card (KeyBit long → ZMod 2) : ℝ) / card F320 = 2 ^ (128 + 8 * long.toNat) / 2 ^ 320 := by
  rw [F320.card, card_fun, ZMod.card, card_fin, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat]
theorem string_long (long : Bool) : 128 ≤ card (KeyBit long ⊕ ZMod 64 ⊕ Bit) := by simp
theorem theorem2Ascon_of (hid : Conceals) : Theorem2Ascon := by
  intro X S _ _ long N _ c t ν D q n o e cut F J L Γ W A ht hc hf
  have r := (asconRounds F.G.K S long ν 0 D o num).1
  obtain ⟨once, sec, law, -⟩ := serves F _ _ _ _ _ _ _ e _ J _ (paddedSized c t).1 r
  obtain ⟨stray, fr⟩ := fresh_alternating X _ _ S F320 _ (E (long := long)) (directoryLaw F e J)
  have := privacy _ X _ _ _ _ _ _ _ _ _ N L Γ id cut (.random keyLaw) (fun _ => unif F320) _ _ _ _ _ _ _ q n A once law
    (hid F _ _ _ _ _ _ _ e _ J _ (paddedSized c t).1 r (string_long long) ht) (fun w => congrFun sec w) hc stray hf
  rw [(paddedSized c t).2.2] at this
  erw [Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => congrArg abs (fr _ _).1] at this
  have c' : max (90752 + 2 * (25 * ν + 608) + 2 * F.z.counters) (90752 + 2 * (25 * ν + 608)) = 2 * c + 50 * ν + 91968 := by
    rw [show F.z.counters = c from rfl]; omega
  rw [c', key_share, card_option, card_fin, Nat.cast_add, Nat.cast_add, Nat.cast_one, add_assoc (D : ℝ), one_add_one_eq_two] at this
  exact this
theorem auditAscon : AuditAscon := by
  intro G S Pk D N _ _ R H long c t ν m q p o e pub T F J L Γ W ε
  obtain ⟨-, -, law, x⟩ := serves F _ _ _ _ _ _ _ e _ J _ (paddedSized c t).1 (asconRounds F.G.K S long ν 0 m o num).1
  rw [card_option, card_fin, Nat.cast_add, Nat.cast_add, Nat.cast_one, add_assoc (m : ℝ), one_add_one_eq_two] at x
  refine ⟨fun B a b => ?_, fun B h a b => ?_⟩
  · obtain ⟨u, v⟩ := Agreement.one_answer _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L pub T Γ W B
    exact (u law.start).trans (add_le_add_left (x _ _ _ H q 0 p _ (v q p a b).1 (v q p a b).2.1) _)
  · obtain ⟨u, v⟩ := Agreement.stays _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L pub T Γ W B
    exact (u (Agreement.one_to_one.1 _ _ _ _) h law.start).trans (add_le_add_left (x _ _ _ H q 0 p _ (v q p a b).1 (v q p a b).2.1) _)
theorem setting : Anchored.Setting F320 (Fin 160 → ZMod 2) := ⟨inferInstance, fun _ => funext fun _ => CharTwo.add_self_eq_zero _⟩
theorem shapes (D : ℕ) : (card (Fin (D + 1) ⊕ Bool) : ℝ) = D + 3 := by simp; ring
theorem theorem3Ascon : Theorem3Ascon := by
  intro X S C Sd A G N _ _ _ _ R E long c t ν ν' D n links m q q' p εs o o' e H T F J Γ W B h z s f a a' b
  obtain ⟨-, -, law, x⟩ := serves F _ _ _ _ _ _ _ e _ J _ (paddedSized c t).1 (asconRounds F.G.K S long ν ν' D o o').2
  obtain ⟨u, v⟩ := Anchored.Rooted.theorem3 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (cipher long) H T Γ E _ εs n links m q' B
  rw [shapes] at x
  exact (u setting h law.start z s f (by convert a' using 2 with x; rcases x with (_ | _) | _ <;> rfl)).trans (add_le_add_left (add_le_add_left (x _ _ _ _ q 0 p _ (v q p a b).1 (v q p a b).2.1) _) _)
theorem cut_unif (long : Bool) : (unif F320).map (cipher long).cut = unif (KeyBit long → ZMod 2) := by
  refine unif_map_hom (.mk' (cipher long).cut fun a b => by simp only [cipher, map_add]; rfl) fun k => ?_
  refine ⟨F320.lanes.symm fun i j => word k i j, funext fun i => ?_⟩
  have : i.val < 136 := i.2.trans_le (by cases long <;> decide)
  have e : 64 * (i.val / 64 % 5) + i.val % 64 = i := by omega
  simp only [cipher, AddMonoidHom.mk'_apply, LinearEquiv.apply_symm_apply, first, word, Fin.val_ofNat, ZMod.val_natCast, e, i.2, dif_pos]
theorem theorem3KnownAscon : Theorem3KnownAscon := by
  intro X S C Sd A G N _ _ _ _ R E long c t ν ν' D n links q q' p εs o o' e H T F J Γ W know B h z s a a' b
  obtain ⟨-, -, law, x⟩ := serves F _ _ _ _ _ _ _ e _ J _ (paddedSized c t).1 (asconRounds F.G.K S long ν ν' D o o').2
  obtain ⟨u, v⟩ := Anchored.Rooted.theorem3_known _ _ _ _ _ _ _ _ _ _ (cipher long) H T know n setting h _ _ _ _ _ Γ E _ εs links q' B
    (by convert a' using 2 with x; rcases x with (_ | _) | _ <;> rfl)
  rw [shapes] at x
  exact (u law.start law.plain z s).trans (add_le_add_left (add_le_add_left (x _ _ _ _ q 0 _ _ (v q p a b).1 (v q p a b).2.1) _) _)
theorem theorem4Ascon_of (hid : Conceals) (four : Anchored.Theorem4) : Theorem4Ascon := by
  intro X S C Sd _ _ _ _ _ long N _ c t ν ν' D q n m a q' first o o' e dig le cutA cut hidden F J Γ L W A T ht h1 h2 h3 h4 h5
  have r := (asconRounds F.G.K S long ν ν' D o o').2
  obtain ⟨once, sec, law, -⟩ := serves F _ _ _ _ _ _ _ e _ J _ (paddedSized c t).1 r
  obtain ⟨-, fr⟩ := fresh_anchored X _ S F320 C Sd _ _ _ (E (long := long)) (directoryLaw F e J)
  have := four X _ S F320 _ C Sd _ _ _ _ N (cipher long) Γ id dig le cutA cut first hidden _ _ _ _ _ _ q n m a q' A setting (cut_unif long)
    once law (hid F _ _ _ _ _ _ _ e _ J _ (paddedSized c t).1 r (string_long long) ht) (fun w => congrFun sec w) h1 h2 h3
    (fun b => by convert h4 b using 2 with x; rcases x with _ | ⟨_, _ | _, _ | _, _⟩ <;> rfl) h5
  rw [(paddedSized c t).2.2] at this
  erw [Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => congrArg abs (fr _ _).1] at this
  have c' : max (90752 + 2 * (39 * max ν ν' + 1110) + 2 * F.z.counters) (90752 + 2 * (39 * max ν ν' + 1110)) =
      2 * c + 78 * max ν ν' + 92972 := by rw [show F.z.counters = c from rfl]; omega
  rw [c', key_share, shapes, F320.card, Nat.cast_pow, Nat.cast_ofNat] at this
  exact this
theorem theorem4ManyAscon_of (hid : Conceals) (four : Anchored.Theorem4Many) : Theorem4ManyAscon := by
  intro X S C Sd _ _ _ _ _ long N _ c t ν ν' D q n m a q' first o o' e dig le cutA cut hidden F J Γ L W A T ht h1 h2 h3 h4 h5
  have r := (asconRounds F.G.K S long ν ν' D o o').2
  obtain ⟨once, sec, law, -⟩ := serves F _ _ _ _ _ _ _ e _ J _ (paddedSized c t).1 r
  obtain ⟨-, fr⟩ := fresh_anchored X _ S F320 C Sd _ _ _ (E (long := long)) (directoryLaw F e J)
  have := four X _ S F320 _ C Sd _ _ _ _ N (cipher long) Γ id dig le cutA cut first hidden _ _ _ _ _ _ q n m a q' A setting (cut_unif long)
    once law (hid F _ _ _ _ _ _ _ e _ J _ (paddedSized c t).1 r (string_long long) ht) (fun w => congrFun sec w) h1 h2 h3
    (fun b => by convert h4 b using 2 with x; rcases x with _ | ⟨_, _ | _, _ | _, _⟩ <;> rfl) h5
  rw [(paddedSized c t).2.2] at this
  erw [Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => congrArg abs (fr _ _).1] at this
  have c' : max (90752 + 2 * (39 * max ν ν' + 1110) + 2 * F.z.counters) (90752 + 2 * (39 * max ν ν' + 1110)) =
      2 * c + 78 * max ν ν' + 92972 := by rw [show F.z.counters = c from rfl]; omega
  rw [c', key_share, shapes, F320.card, Nat.cast_pow, Nat.cast_ofNat] at this
  exact this
end Vrf.Transparency
