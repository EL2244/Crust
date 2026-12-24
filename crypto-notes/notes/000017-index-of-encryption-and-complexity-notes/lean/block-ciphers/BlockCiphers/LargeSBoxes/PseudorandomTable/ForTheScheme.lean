import BlockCiphers.LargeSBoxes.Notions
import BlockCiphers.SumsOfProducts.NormalForm.SplitAndExchange
import ThreeXors.AnyPredicate.NoisyParities.ClosurePropertiesOfHiding
import ThreeXors.Background.Circuits.AffineMapsOfGroups
import ThreeXors.Background.RandomizedEncodings.PolynomialTimeLocalEncoding
import ThreeXors.PublicKeys.CompressingObfuscator.IndependentCopies

/-! A pseudorandom table of sums of products of lookups has the two forms that the proof of the scheme uses. -/

set_option synthInstance.maxSize 4096
noncomputable section
namespace BlockCiphers.LargeSBoxes
open Pke Finset Pke.Keys Pke.WeakPrfs.Lin Classical

theorem exactCellsStep : ExactCellsStep := by
  rintro n lo K q s γ ε ζ ⟨W, _, _, _, Y, _, _, ptr, S, c₁, c₂, prf⟩
  refine ⟨W, inferInstance, inferInstance, inferInstance, Y, inferInstance, inferInstance, ptr, fun w y x => ∑ i, ∏ a, S y i a (ptr w i x a),
    fun y i _ => S y i, c₁, c₂, prf, fun w x => ?_⟩
  refine Law.ex_le_const _ fun y => (ite_eq_right fun h => h ?_).le.trans (by positivity)
  exact sum_congr rfl fun i _ => by simp

theorem lookupFormStep : LookupFormStep := by
  rintro n n' lo K κ q γ b L L' hn hK hb hq hL ⟨W, _, _, _, Y, _, _, ptr, S, -, c₂, prf⟩
  have pow {i j : ℕ} (h : i ≤ j) : 2 ^ i ≤ 2 ^ j := Nat.pow_le_pow_right two_pos h
  have sh := Pseudorandom.shared (ι := V n × V n) (s' := 2 ^ L)
    (P := fun (w : W) (y : Y) (x : V n') => ∑ i, ∏ a, S y i a (ptr w i x a)) prf (fun y => (c₂ y).localCirc) (by
      have a := pow (show L + γ + 2 ≤ L' by omega)
      have e : 2 ^ (L + γ + 2) = 4 * (2 ^ L * 2 ^ γ) := by ring
      have b₁ : 2 ^ L ≤ 2 ^ L * 2 ^ γ := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos γ)
      have b₂ : 2 ^ γ ≤ 2 ^ L * 2 ^ γ := Nat.le_mul_of_pos_left _ (Nat.two_pow_pos L)
      rw [add_mul, mul_assoc]
      omega)
  obtain ⟨e⟩ : Nonempty (V n ↪ V n') := Function.Embedding.nonempty_of_card_le (by simpa using pow hn)
  have s2 := ((sh.map_proj (f := fun y : W × (V n × V n → V n' → F2) => y.2) (by fun_prop)
    ((law_snd fun y => y).trans law_id)).uncurry).restrict (e := fun q : (V n × V n) × V n => (q.1, e q.2))
      fun q q' h => Prod.ext (Prod.mk.inj h).1 (e.injective (Prod.mk.inj h).2)
  obtain ⟨lam, rd⟩ := NoisyTools.exists_round (W × (V n × V n → Y)) (L + 1)
  obtain ⟨cut, close⟩ := rd lam le_rfl
  obtain ⟨tag⟩ : Nonempty (Fin K × V lo ↪ V b) := Function.Embedding.nonempty_of_card_le (by
    have : K * 2 ^ lo ≤ 2 ^ b := (Nat.mul_le_mul_right _ hK).trans (by rw [← pow_add]; exact pow (by omega))
    simpa using this)
  refine ⟨lam, 2 ^ q, fun key i x a => tag (a, ptr (cut key).1 i (e x) a), fun _ _ _ => 0, fun _ v => ∏ a, v a,
    fun key i r => Function.extend tag (fun p => S ((cut key).2 r) i p.1 p.2) 0, pow hq, ?_⟩
  simp only [tag.injective.extend_apply]
  refine (NoisyTools.pseudorandom_of_close s2 close).mono le_rfl ?_
  have : Fintype.card (V n × V n) = 2 ^ (2 * n) := by
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ZMod.card, ← pow_add, two_mul]
  rw [this]
  have a : (1 : ℝ) / 2 ^ L' ≤ 1 / 2 ^ (2 * n + (L + 1)) :=
    one_div_le_one_div_of_le (by positivity) (by exact_mod_cast pow (show 2 * n + (L + 1) ≤ L' by omega))
  refine le_trans (add_le_add (mul_le_mul_of_nonneg_left a (by positivity)) le_rfl) (le_of_eq ?_)
  show _ = (1 : ℝ) / ((2 ^ L : ℕ) : ℝ)
  push_cast
  rw [pow_add, pow_add]
  field_simp
  ring

end BlockCiphers.LargeSBoxes
