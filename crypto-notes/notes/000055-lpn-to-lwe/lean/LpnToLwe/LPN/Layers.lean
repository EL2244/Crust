import LpnToLwe.LPN.Digits

/-!
# Pads that are built one layer at a time

A partly built pad `P κ + e` looks like a uniform vector of a subspace `V`. The next layer enlarges `V`, and its noise
matters only modulo `V`, so a large noise can be traded for a small one. When `V` is the whole space we have a pad.
-/

noncomputable section
namespace LpnToLwe
open Complexity Cryptography Finset

variable {Q : ℕ} [NeZero Q] {Y K Ω A ι : Type} [Fintype Y] {S k n J : ℕ} {ε η : ℝ}

/-- The pair `(P, P κ + e)`, for a key `κ` of uniform residues. -/
def linearPad [Fintype K] (family : Law (K → Y → ZMod Q)) (noise : Law (Y → ZMod Q)) :
    Law ((K → Y → ZMod Q) × (Y → ZMod Q)) :=
  family.bind fun P => (unif (K → ZMod Q)).bind fun key => noise.map fun e => (P, ∑ l, key l • P l + e)

/-- Some pad with `n` layers looks like a uniform vector of `V`. Each layer has `k` residues of key, noise level `η`
and advantage `ε`. -/
def Masks (S : ℕ) (ε : ℝ) (k : ℕ) (η : ℝ) (n : ℕ) (V : Submodule (ZMod Q) (Y → ZMod Q)) : Prop :=
  ∃ (K : Type) (_ : Fintype K) (family : Law (K → Y → ZMod Q)) (noise : Law (Y → ZMod Q)), Fintype.card K ≤ n * k ∧
    NoiseLevel (n * η) noise ∧ linearPad family noise ≋[S, n * ε] family.prod (law fun v : V => v.1)

namespace Masks
variable {V : Submodule (ZMod Q) (Y → ZMod Q)}

theorem bot : Masks S ε k η 0 (⊥ : Submodule (ZMod Q) (Y → ZMod Q)) :=
  ⟨Empty, inferInstance, 0, 0, by simp, NoiseLevel.zero.mono (by simp), (AffIndist.of_eq <| by
    ext
    simp [linearPad, Law.ex_prod, fun v : (⊥ : Submodule (ZMod Q) (Y → ZMod Q)) => (Submodule.mem_bot _).1 v.2]).le
      (by simp)⟩

/-- Add a layer that would mask the range of `f` with a `large` noise, using a `small` noise that agrees with it
modulo `V`. -/
theorem add_layer [AddCommGroup A] [Module (ZMod Q) A] [Finite A] (h : Masks S ε k η n V) (f : A →ₗ[ZMod Q] Y → ZMod Q)
    {layer : Law (Fin k → Y → ZMod Q)} {coins : Law Ω} {small large : Ω → Y → ZMod Q}
    (secure : linearPad layer (coins.map large) ≋[S, ε] layer.prod (law f)) (agree : ∀ ω, small ω - large ω ∈ V)
    (level : NoiseLevel η (coins.map small)) : Masks S ε k η (n + 1) (V ⊔ LinearMap.range f) := by
  obtain ⟨K, _, family, noise, card, noiseLevel, masks⟩ := h
  refine ⟨K ⊕ Fin k, inferInstance, family.bind fun P => layer.map (Sum.elim P), noise + coins.map small,
    by simpa [add_mul] using card, (noiseLevel.add level).mono (by simp [add_mul]), ?_⟩
  let join (q : (K → Y → ZMod Q) × (Y → ZMod Q)) (q' : (Fin k → Y → ZMod Q) × (Y → ZMod Q)) :=
    (Sum.elim q.1 q'.1, q.2 + q'.2)
  have old := masks.reduce (linearPad layer (coins.map small)) (fun q' q => join q q')
    fun _ => .prodMk (.pi (Affine.id.fst.sumElim (.const _))) (by fun_prop)
  have new := AffIndist.bind (family.prod (law fun v : V => v.1)) fun q =>
    secure.map (join q) (.prodMk (.pi ((Affine.const _).sumElim Affine.id.fst)) (by fun_prop))
  refine ((old.congr ?_ ?_).trans (new.congr rfl ?_)).le (by simp [add_mul]) <;> ext φ <;>
    simp only [linearPad, join, Law.ex_bind, Law.ex_map, Law.ex_prod, ex_law, ex_add_law]
  · simp only [← ex_unif_equiv (Equiv.sumArrowEquivProdArrow K (Fin k) (ZMod Q)).symm, ex_unif_pair,
      Law.ex_comm noise layer, Law.ex_comm noise (unif _), Law.ex_comm (unif _) layer, Fintype.sum_sum_type,
      Equiv.sumArrowEquivProdArrow_symm_apply_inl, Equiv.sumArrowEquivProdArrow_symm_apply_inr]
    iterate 6 refine Law.ex_congr _ fun _ => ?_
    rw [add_add_add_comm]
    rfl
  · -- The uniform vector of `V` absorbs the difference between the two noises.
    simp only [Law.ex_comm (unif V) layer, Law.ex_comm (unif V) (unif (Fin k → ZMod Q)), Law.ex_comm (unif V) coins]
    iterate 3 refine Law.ex_congr _ fun _ => ?_
    refine Law.ex_congr _ fun ω => ?_
    conv_rhs => rw [← ex_unif_comp (law_add_right (⟨_, agree ω⟩ : V))]
    refine Law.ex_congr _ fun v => congrArg φ (congrArg _ ?_)
    simp only [Submodule.coe_add]
    abel
  · let sum : V × A →+ ↥(V ⊔ LinearMap.range f) :=
      .mk' (fun p => ⟨p.1.1 + f p.2, Submodule.add_mem_sup p.1.2 ⟨p.2, rfl⟩⟩) fun _ _ =>
        Subtype.ext (by simp [add_add_add_comm])
    have onto : Function.Surjective sum := fun ⟨_, h⟩ => by
      obtain ⟨v, hv, _, ⟨a, rfl⟩, rfl⟩ := Submodule.mem_sup.1 h
      exact ⟨(⟨v, hv⟩, a), rfl⟩
    simp only [← ex_unif_comp (law_of_surjective sum onto), ex_unif_pair, Law.ex_comm (unif V) layer]
    rfl

/-- Write the key in binary, fill it up with unused bits, and delete the surplus rows. -/
theorem hasPad [Fintype ι] (h : Masks S ε k η n (⊤ : Submodule (ZMod (2 ^ J)) (Y → ZMod (2 ^ J)))) (row : ι ↪ Y) {d : ℕ}
    (hd : J * (n * k) ≤ d) : HasPad (2 ^ J) ι S (n * ε) d 1 (n * η) := by
  classical
  obtain ⟨K, _, family, noise, card, level, masks⟩ := h
  obtain ⟨place⟩ : Nonempty (Fin J × K ↪ Fin d) :=
    Function.Embedding.nonempty_of_card_le (by simpa using (Nat.mul_le_mul_left J card).trans hd)
  let binary (P : K → Y → ZMod (2 ^ J)) (l : Fin d) (v : Str 1) (r : ι) : ZMod (2 ^ J) :=
    ∑ q, if place q = l then 2 ^ q.1.val * ((v 0).val : ℕ) * P q.2 (row r) else 0
  refine ⟨⟨family.map binary, noise.map (· ∘ row)⟩, (masks.map fun q => (binary q.1, fun r => q.2 (row r))).congr
    ?_ ?_, fun r => level (row r)⟩ <;> simp only [linearPad, Law.prod, Law.bind_map, Law.map_bind] <;>
    refine family.bind_congr fun P => ?_
  · have digits : (law fun (key : Fin d → Str 1) p l => key (place (p, l)) 0) = unif _ :=
      law_of_surjective (.mk' (fun (key : Fin d → Str 1) p l => key (place (p, l)) 0) fun _ _ => rfl) fun x =>
        ⟨fun l _ => Function.extend place (Function.uncurry x) 0 l,
          funext₂ fun _ _ => place.injective.extend_apply _ _ _⟩
    ext φ
    refine (ex_unif_comp ((law_comp digits digitSum).trans law_digitSum) _).symm.trans
      (Law.ex_congr _ fun key => noise.ex_congr fun e => congrArg φ (Prod.ext rfl (funext fun r => ?_)))
    simp only [binary, Pi.add_apply, Finset.sum_apply, sum_comm (s := (univ : Finset (Fin d))), sum_ite_eq]
    simp [Fintype.sum_prod_type_right, digitSum, lift, sum_mul]
  · exact law_comp (law_of_surjective (Ω := (⊤ : Submodule (ZMod (2 ^ J)) (Y → ZMod (2 ^ J))))
      (.mk' (fun v r => v.1 (row r)) fun _ _ => rfl)
      fun x => ⟨⟨Function.extend row x 0, trivial⟩, funext (row.injective.extend_apply _ _)⟩) (Prod.mk (binary P))

end Masks
end LpnToLwe
