import BlockCiphers.LargeSBoxes.Notions
import BlockCiphers.SumsOfProducts.NormalForm.SplitAndExchange
import ThreeXors.Background.Circuits.AffineMapsOfGroups
import ThreeXors.Background.RandomizedEncodings.PolynomialTimeLocalEncoding
import ThreeXors.ThreeObjects.InvertingToDistinguishing.CheckingCandidateKeys

/-! A pseudorandom generator from a bit that is somewhat hard to predict. -/

set_option synthInstance.maxSize 4096
noncomputable section
namespace BlockCiphers.LargeSBoxes
open Pke Finset Pke.Keys Pke.WeakPrfs.Lin Classical KeySearch

def ge_X {u ν n N : ℕ} {A : Type} (Q : SBox u × A → V u) (b : Fin u) (e : Fin ν × V u × Fin u ≃ Fin n) (ω : (Fin ν → Fin N → A) × V n) : V N :=
  fun i => ∑ p, Q (fun a t => ω.2 (e (p, a, t)), ω.1 p i) b

theorem ge_circ {u ν n N T : ℕ} {A : Type} [Bits A] {Q : SBox u × A → V u} (hQ : HasCirc Q T) (b : Fin u) (e : Fin ν × V u × Fin u ≃ Fin n) :
    HasCirc (ge_X (N := N) Q b e) (N * (ν * (T + 1))) := by
  have one (i : Fin N) (p : Fin ν) : HasCirc (β := F2) (fun ω : (Fin ν → Fin N → A) × V n => Q (fun a t => ω.2 (e (p, a, t)), ω.1 p i) b) T :=
    (IsProj.apply (δ := fun _ : Fin u => F2) b).comp_circ
      (hQ.comp_proj (f := fun ω : (Fin ν → Fin N → A) × V n => ((fun a t => ω.2 (e (p, a, t)), ω.1 p i) : SBox u × A)) (by fun_prop))
  have bit (i : Fin N) : HasCirc (β := F2) (fun ω => ge_X Q b e ω i) (ν * (T + 1)) := by
    have sm := HasCirc.sum (β := F2) (univ : Finset (Fin ν)) fun p _ => one i p
    rw [card_univ, Fintype.card_fin, len_F2] at sm
    exact sm
  have all := HasCirc.pi_const (δ := fun _ : Fin N => F2) (f := ge_X (N := N) Q b e) bit
  rwa [Fintype.card_fin] at all

theorem keyedGeneratorStep (xo : XorLemmaStep) : KeyedGeneratorStep := by
  obtain ⟨c, xo⟩ := xo
  refine ⟨c, fun u Ω A _ _ _ _ _ κ Q b M l ν τ y E K K' hA hQ hν hy hM l0 hE hK h => ?_⟩
  have prf := xo Ω A (Fin (2 ^ y)) _ M l ν y E K K' (by rw [Fintype.card_fin]; exact hM) (by rw [Fintype.card_fin]) (pbu y hν) l0 hE hK h
  obtain ⟨e⟩ : Nonempty (Fin ν × V u × Fin u ≃ Fin (ν * (2 ^ u * u))) := ⟨Fintype.equivFinOfCardEq (by simp)⟩
  have circ := ge_circ (N := 2 ^ y) hQ b e
  have p0 := Nat.two_pow_pos τ
  have a1 : 2 ^ τ + 1 ≤ 2 ^ (1 + τ) := pbs 1 (c := 2) (by omega)
  have a2 := pbu (y + (2 * τ + 1)) (pbm (le_refl (2 ^ y)) (pbm hν a1))
  have a3 := pbu (y + (2 * τ + 1)) (pbm hν (pbm (le_refl (2 ^ y)) hA))
  have ln : len (Fin ν → Fin (2 ^ y) → A) = ν * (2 ^ y * len A) := by simp only [len_fun, Fintype.card_fin]
  rw [← ln] at a3
  refine ⟨Fin ν → Fin (2 ^ y) → A, inferInstance, inferInstance, inferInstance, Fin ν → Ω, inferInstance, inferInstance,
    fun o j => κ (o (e.symm j).1) (e.symm j).2.1 (e.symm j).2.2, ge_X Q b e, a3, circ.mono a2, ?_⟩
  have same : (fun ω : (Fin ν → Fin (2 ^ y) → A) × (Fin ν → Ω) =>
      (ω.1, ge_X Q b e (ω.1, fun j => κ (ω.2 (e.symm j).1) (e.symm j).2.1 (e.symm j).2.2))) =
      fun ω => (ω.1, fun i => ∑ p, Q (κ (ω.2 p), ω.1 p i) b) := funext fun ω => Prod.ext rfl (funext fun i => by
    simp only [ge_X, Equiv.symm_apply_apply])
  exact same ▸ prf

end BlockCiphers.LargeSBoxes
