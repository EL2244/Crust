import BlockCiphers.SecretSBoxes.Notions
import ThreeXors.ThreeObjects.InvertingToDistinguishing.CheckingCandidateKeys
import ThreeXors.ThreeObjects.InvertingToDistinguishing.ReadingKeysAndSamples

/-! A pseudorandom generator from a sum of products that is somewhat hard to predict. -/

set_option synthInstance.maxSize 4096
noncomputable section
namespace BlockCiphers.SecretSBoxes
open Pke Finset Pke.Keys Pke.WeakPrfs.Lin Classical KeySearch
open LargeSBoxes (IsSumOfProducts HardToPredict KeyedGenerator)

def ge_X {ν n N K lo : ℕ} {A I : Type} [Fintype I] (ptr : A → I → Fin K → V lo) (e : Fin ν × I × Fin K × V lo ≃ Fin n) (ω : (Fin ν → Fin N → A) × V n) : V N :=
  fun x => ∑ p, ∑ i, ∏ a, ω.2 (e (p, i, a, ptr (ω.1 p x) i a))

theorem ge_circ {ν n N K lo T : ℕ} {A I : Type} [Bits A] [Fintype I] {ptr : A → I → Fin K → V lo} (hp : HasCirc ptr T) (e : Fin ν × I × Fin K × V lo ≃ Fin n) :
    HasCirc (ge_X (N := N) ptr e) (N * (ν * (Fintype.card I * (K * (T + 2 ^ lo * (lo + 2) + 1) + 1) + 1))) := by
  have one (x : Fin N) (p : Fin ν) (i : I) (a : Fin K) :
      HasCirc (β := F2) (fun ω : (Fin ν → Fin N → A) × V n => ω.2 (e (p, i, a, ptr (ω.1 p x) i a))) (T + 2 ^ lo * (lo + 2)) := by
    have p1 : IsProj fun (ω : (Fin ν → Fin N → A) × V n) (v : V lo) => ω.2 (e (p, i, a, v)) := by fun_prop
    have p2 : IsProj fun t : I → Fin K → V lo => t i a := by fun_prop
    exact (HasCirc.lookup (p1.hasCirc (s := 0)) (p2.comp_circ (hp.comp_proj (f := fun ω : (Fin ν → Fin N → A) × V n => ω.1 p x) (by fun_prop)))).mono (by simp)
  have all : HasCirc (ge_X (N := N) ptr e) _ :=
    HasCirc.pi_const fun x => HasCirc.sum univ fun p _ => HasCirc.sum univ fun i _ => HasCirc.prod univ fun a _ => one x p i a
  refine all.mono (le_of_eq ?_)
  simp only [card_univ, Fintype.card_fin, len_F2]

theorem keyedGeneratorStep (xo : LargeSBoxes.XorLemmaStep) : KeyedGeneratorStep := by
  obtain ⟨c, xo⟩ := xo
  refine ⟨c + 8, ?_⟩
  rintro Ω A _ _ _ _ _ f K M l ν τ y E L L' hA ⟨I, _, lo, ptr, T, cI, hlo, cp, ef⟩ hK hν hy hM l0 hE hL h
  have prf := xo Ω A (Fin (2 ^ y)) _ M l ν y E L L' (by rw [Fintype.card_fin]; exact hM) (by rw [Fintype.card_fin]) (pbu y hν) l0 hE
    (le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _) hL) h
  obtain ⟨e⟩ : Nonempty (Fin ν × I × Fin K × V lo ≃ Fin (ν * (Fintype.card I * (K * 2 ^ lo)))) := ⟨Fintype.equivFinOfCardEq (by simp)⟩
  have circ := ge_circ (N := 2 ^ y) cp e
  have big : 8 * τ + 8 ≤ (c + 8) * τ + (c + 8) := by rw [Nat.add_mul]; omega
  generalize (c + 8) * τ + (c + 8) = g at big ⊢
  have up {a i : ℕ} (h : a ≤ 2 ^ i) : a + 1 ≤ 2 ^ (i + 1) := by have := Nat.two_pow_pos i; rw [pow_succ]; omega
  have a0 : lo + 2 ≤ 2 ^ (τ + 2) := le_trans (by omega) (Nat.lt_two_pow_self (n := τ + 2)).le
  have a1 := pbm (pbp hlo) a0
  have a1' := pbp (show τ ≤ τ + (τ + 2) by omega)
  have a1'' : 2 ^ τ + 2 ^ lo * (lo + 2) ≤ 2 ^ (τ + (τ + 2) + 1) := by rw [pow_succ]; omega
  have a2 := pbu (y + g) (pbm (le_refl (2 ^ y)) (pbm hν (up (pbm cI (up (pbm hK (up a1'')))))))
  have a3 := pbu (y + g) (pbm hν (pbm (le_refl (2 ^ y)) hA))
  have ln : len (Fin ν → Fin (2 ^ y) → A) = ν * (2 ^ y * len A) := by simp only [len_fun, Fintype.card_fin]
  rw [← ln] at a3
  refine ⟨_, pbu g (pbm hν (pbm cI (pbm hK (pbp hlo)))), Fin ν → Fin (2 ^ y) → A, inferInstance, inferInstance, inferInstance, Fin ν → Ω, inferInstance, inferInstance,
    fun o j => T (o (e.symm j).1) (e.symm j).2.1 (e.symm j).2.2.1 (e.symm j).2.2.2, ge_X ptr e, a3, circ.mono a2, ?_⟩
  have same : (fun ω : (Fin ν → Fin (2 ^ y) → A) × (Fin ν → Ω) =>
      (ω.1, ge_X ptr e (ω.1, fun j => T (ω.2 (e.symm j).1) (e.symm j).2.1 (e.symm j).2.2.1 (e.symm j).2.2.2))) =
      fun ω => (ω.1, fun i => ∑ p, f (ω.2 p) (ω.1 p i)) := funext fun ω => Prod.ext rfl (funext fun i => by
    simp only [ge_X, Equiv.symm_apply_apply, ef])
  exact same ▸ prf

end BlockCiphers.SecretSBoxes
