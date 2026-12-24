import BeyondAlekhnovich.Scheme.Correct
import BeyondAlekhnovich.Conventions.Pseudorandom
import Shared.Cryptography.PublicKey.Notions

/-!
# The scheme is secure if its noise hides a secret (Section 2.2)

Applied to the rows, condition (2.2) replaces the public key by a uniform array. Applied to the columns of that array,
it replaces the ciphertext by a uniform one.
-/

noncomputable section
namespace BeyondAlekhnovich
open Complexity Cryptography Filter Shared

variable {J N S : ℕ} {ε : ℝ} {D : Law (Fin (J + 1) → Mat N)}

/-- Condition (2.2) for the rows: the public key is pseudorandom. -/
theorem publicKey_pseudorandom (h : HidesSecret D J S ε) : Pseudorandom ((scheme J N D).gen.map Prod.fst) S ε := by
  let rows : (Fin J → Fin (J + 1) → Mat N) →+ Fin J → Fin J → Mat N := .mk' (fun T i => Fin.tail (T i)) fun _ _ => rfl
  let key : (Fin J → Fin (J + 1) → Mat N) × (Fin (J + 1) → Mat N) →+ Fin (J + 1) → Fin J → Mat N :=
    .mk' (fun x => Fin.cons (Fin.tail x.2) (rows x.1)) fun _ _ => funext (Fin.cases rfl fun _ => rfl)
  have rows_onto : Function.Surjective rows := fun T => ⟨fun i => Fin.cons 0 (T i), rfl⟩
  have key_onto : Function.Surjective key := fun T =>
    ⟨(fun i => Fin.cons 0 (T i.succ), Fin.cons 0 (T 0)), funext (Fin.cases rfl fun _ => rfl)⟩
  have wires : IsProj key := IsProj.pi <| Fin.cases (IsProj.pi fun j => (IsProj.apply j.succ).comp IsProj.id.snd)
    fun i => IsProj.pi fun j => (IsProj.apply j.succ).comp ((IsProj.apply i).comp IsProj.id.fst)
  have real : (scheme J N D).gen.map Prod.fst =
      ((unif _).bind fun T => (unif (Str J)).bind fun s => D.map fun E => (T, combine T s + E)).map key := by
    rw [scheme_gen, ← law_of_surjective rows rows_onto, law_bind]
    simp only [Law.bind_map, Law.map_map]
    refine Law.bind_congr _ fun T => Law.bind_congr _ fun s => Law.map_congr _ fun E => ?_
    have : combine (rows T) s + Fin.tail E = Fin.tail (combine T s + E) := by
      funext j
      simp only [combine, Fin.tail, Pi.add_apply, Finset.sum_apply, Pi.smul_apply]
      rfl
    rw [publicKey, this]
    rfl
  rw [Pseudorandom, real, ← law_of_surjective key key_onto]
  exact Indist.map_proj h wires

/-- Condition (2.2) for the columns: under a uniform public key, the ciphertext is pseudorandom. -/
theorem ciphertext_pseudorandom (h : HidesSecret D J (S + 1) ε) (μ : F2) :
    Pseudorandom ((unif _).bind fun T => ((scheme J N D).enc T μ).map fun C => (T, C)) S ε := by
  let swap : (Fin J → Fin (J + 1) → Mat N) ≃ (Fin (J + 1) → Fin J → Mat N) := Equiv.piComm _
  let both := swap.prodCongr (Equiv.refl (Fin (J + 1) → Mat N))
  have wires : IsProj both := IsProj.prodMk
    (IsProj.pi fun i => IsProj.pi fun j => (IsProj.apply i).comp ((IsProj.apply j).comp IsProj.id.fst)) IsProj.id.snd
  have shifted := (Indist.map_proj h wires).add_const (0, fun i => if i = 0 then μ • 1 else 0)
  rw [unif_map, law_bijective both.bijective, unif_map, law_add_right] at shifted
  refine ((Indist.of_eq ?_).trans shifted).mono le_rfl (zero_add ε).le
  rw [← law_bijective swap.bijective]
  have column (T : Fin J → Fin (J + 1) → Mat N) (z : Str J) (E' : Fin (J + 1) → Mat N) :
      ciphertext (swap T) μ z E' = combine T z + E' + fun i => if i = 0 then μ • 1 else 0 := by
    funext i
    simp only [ciphertext, combine, Pi.add_apply, Finset.sum_apply]
    rfl
  simp only [law_bind, scheme_enc, Law.bind_map, Law.map_map, column, Prod.add_def, add_zero]
  rfl

/-- A bound on the size of a circuit that encrypts with fixed coins. -/
def encryptionCost (J N : ℕ) : ℕ :=
  len ((Fin (J + 1) → Fin J → Mat N) × (Fin (J + 1) → Mat N)) * ((len (Fin (J + 1) → Fin J → Mat N) + 1) * 3)

/-- For either message, the public key and the ciphertext are jointly pseudorandom. -/
theorem view_pseudorandom (h : HidesSecret D J (S + encryptionCost J N + 1) ε) (μ : F2) :
    Pseudorandom ((scheme J N D).view fun _ => μ) S (2 * ε) := by
  have coins (keys : Law (Fin (J + 1) → Fin J → Mat N)) :
      (keys.bind fun T => ((scheme J N D).enc T μ).map fun C => (T, C)) =
        ((unif (Str J)).prod D).bind fun c => keys.map fun T => (T, ciphertext T μ c.1 c.2) :=
    keys.bind_comm ((unif (Str J)).prod D) fun T c => Law.pure (T, ciphertext T μ c.1 c.2)
  have circuit (z : Str J) (E' : Fin (J + 1) → Mat N) :
      HasCirc (fun T => (T, ciphertext T μ z E')) (encryptionCost J N) := by
    have : IsAffine fun T => ciphertext T μ z E' := IsAffine.pi fun i =>
      ((IsAffine.sum _ fun j => ((IsAffine.apply j).comp (IsAffine.apply i)).const_smul (z j)).add (.const _)).add (.const _)
    simpa only [pow_one, encryptionCost] using hasCirc_of_degLE (degLE_of_affine (IsAffine.id.prodMk this))
  have key : (((scheme J N D).gen.map Prod.fst).bind fun T => ((scheme J N D).enc T μ).map fun C => (T, C)) ≈[S, ε]
      (unif _).bind fun T => ((scheme J N D).enc T μ).map fun C => (T, C) := by
    rw [coins, coins]
    exact Indist.bind _ fun c => Indist.map (publicKey_pseudorandom h) (circuit c.1 c.2) (by omega)
  exact (key.trans (ciphertext_pseudorandom (Indist.mono h (by omega) le_rfl) μ)).mono le_rfl (two_mul ε).ge

theorem cpa_of_hidesSecret (h : HidesSecret D J (2 * S + (encryptionCost J N + 2)) ε) : (scheme J N D).CPA S (8 * ε) := by
  have view := view_pseudorandom (D := D) (S := 2 * S + 1) (Indist.mono h (by omega) le_rfl)
  rw [show 8 * ε = 2 * (2 * ε + 2 * ε) by ring]
  exact Encryption.Hides.cpa fun μ μ' => Indist.trans (view μ) (Indist.symm (view μ'))

theorem secure_if_noise_hides : SecureIfNoiseHides := by
  intro J N D hJ hN h
  have cost : PolyBounded fun n => encryptionCost (J n) (N n) + 2 := by
    simp only [encryptionCost, len_prod, len_fun, len_matrix, len_F2, Fintype.card_fin]
    fun_prop
  exact h.of_reduces (.linear (monotonic_indist _ _) (by monotonic) (.const 2) cost (.const 8)
    (.of_forall fun n S ε _ h => by simpa using cpa_of_hidesSecret h))

end BeyondAlekhnovich
