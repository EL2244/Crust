import Vrf.Ring.Statement.Headline
import Vrf.Ring.Proof.Instance
import Vrf.Ring.Proof.AnyKeyCounts
import Vrf.Ring.Proof.HonestCounts
import Vrf.Ring.Proof.Maps
import Vrf.Ring.Proof.Tree.Table
noncomputable section
namespace Vrf.Ring
open Common Classical Vrf.Ideal

theorem asconAnyKey_of (H : AsconExtracts) : AsconAnyKey := fun S X M Y B _ _ _ W₀ h β A o a hh q s n c fit => by
  intro R ε
  have costs : R.Costs o 1 2 0 0 := ⟨fun k a => ⟨Bool.toNat_le _, fun _ => trivial⟩,
    fun s => ⟨(Bool.toNat_le _).trans (by omega), fun _ => ⟨by
      have := Bool.toNat_le (o (.inl none)); have := Bool.toNat_le (o (.inl (some s.x))); omega, fun _ => trivial⟩⟩,
    fun _ _ _ => trivial, fun _ => trivial⟩
  have e : R.Γ.simExt R.env (R.extR β A) ≤ ε := by
    have := H S X M h _ _ _ (hashed W₀ (Option X) Block).env _ hh 0 n (anyKeyCounts _ _ _ _ _ _ _ R β A o 1 2 0 0 a hh q s n c costs fit).1
    refine le_trans this (le_of_eq ?_)
    simp [ε, extErr]
  have z : stray R.T (R.strayR β A) = 0 := tableExact _ _ _ _
  refine ⟨?_, fun L => ⟨?_, fun Φ => ?_⟩⟩
  · linarith [few _ _ _ _ _ _ _ R β A]
  · linarith [unique _ _ _ _ _ _ _ R β L A]
  · linarith [(unbiased _ _ _ _ _ _ _ R β L Φ A).1]
theorem asconAnyKey : AsconAnyKey := asconAnyKey_of asconExtracts

theorem asconHonest_of (H : AsconExtracts) (H' : AsconHides) : AsconHonest := fun S X M _ W₀ h U o a hh v n hn => by
  intro R nv stuck
  obtain ⟨law, hide⟩ := H' S X M h
  have u : (U : ℝ) * Fintype.card KeyBits / Fintype.card Block = U / 2 ^ 160 := by
    rw [mapsFit.1, mapsFit.2.1, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat,
      show (2 : ℝ) ^ 320 = 2 ^ 160 * 2 ^ 160 by rw [← pow_add], mul_div_mul_right _ _ (by positivity)]
  refine ⟨fun A fit => ?_, fun Y _ _ A q hY fit => ?_⟩
  · have := secretBound _ _ _ _ _ R U A o a hh v n _ fit hide
    simp only [if_pos hn, u] at this
    simpa only [zkErr] using this
  · have := forgeBound _ _ _ _ _ _ R U A o _ _ _ _ a hh v n q _ _ law fit hide (H S X M h)
    have z : stray R.T (R.forgeStray A) = 0 := tableExact _ _ _ _
    simp only [if_pos hn, u, z, hY] at this
    refine this.trans (le_of_eq ?_)
    simp only [zkErr, extErr, nv, stuck, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one,
      show (2 : ℝ) * 2 ^ 256 = 2 ^ 257 by rw [← pow_succ']]
    generalize (2 : ℝ) ^ 257 = a; generalize (2 : ℝ) ^ 256 = b; generalize (2 : ℝ) ^ 128 = c; generalize (2 : ℝ) ^ 160 = d
    ring

end Vrf.Ring
