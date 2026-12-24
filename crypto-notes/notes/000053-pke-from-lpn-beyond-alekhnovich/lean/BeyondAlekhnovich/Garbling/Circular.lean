import BeyondAlekhnovich.Garbling.Circuit
import BeyondAlekhnovich.Garbling.Hiding
import BeyondAlekhnovich.Conventions.Assumption

/-!
# Circular security from LPN (Lemma 10.2)

A bit `β` is encrypted under the key `c` by `n` pairs `(a, ⟨a, c⟩ + e + β)`, and the ciphertext is the circuit that
decrypts these pairs by majority. If `β` is an affine function of the key, its pairs are LPN samples shifted by the
coefficients of that function, so they still look uniform.
-/

noncomputable section
namespace BeyondAlekhnovich
open Complexity Cryptography Filter Shared
open scoped Finset

instance {ι : ℕ → Type} [h : PolyCard ι] : PolyCard fun n => Option (ι n) :=
  have (n : ℕ) := @Fintype.ofFinite _ (h.finite n)
  .of_card (by simpa using (PolyCard.card ι).add (.const 1))

instance {I O : ℕ → Type} {s : ℕ → ℕ} [∀ n, Finite (I n)] [∀ n, Finite (O n)] [PolyCard I] [PolyCard O]
    [PolyCard fun n => Fin (s n)] : PolySpace fun n => AndCircuit (I n) (s n) (O n) :=
  have : PolySpace fun n => Fin (s n) → Wire (I n) (s n) → F2 := inferInstance
  have : PolySpace fun n => O n → Wire (I n) (s n) → F2 := inferInstance
  inferInstance

/-- LPN stays pseudorandom if we leave out the errors that would spoil a majority. -/
theorem lpn_with_minority_errors (hard : Assumption) : ∃ σ ≥ 1, ∀ (O : ℕ → Type) [∀ n, Fintype (O n)] [PolyCard O],
    ∃ errors : ∀ n, Law (O n × Fin n → F2), Hides (fun n => unif (Fin (n ^ σ) → O n × Fin n → F2)) errors ∧
      ∀ᶠ n in atTop, ∀ e ∈ (errors n).support, ∀ o, 2 * #{j | e (o, j) ≠ 0} < n := by
  obtain ⟨σ, hσ, lpn⟩ := hard.lpn
  obtain ⟨η, rate, lpn⟩ := lpn (fun n => n) 1 (.of_forall fun n => (pow_one n).ge)
  refine ⟨σ, hσ, fun O _ _ => ?_⟩
  obtain ⟨errors, close, few⟩ := exists_indist_of_negligible (μ := fun n => bernoulliBits (O n × Fin n) (η n))
    (P := fun n e => ∀ o, 2 * #{j | e (o, j) ≠ 0} < n) (Negligible.inv_two_pow.poly_mul (PolyCard.card O)) (by
      filter_upwards [eventually_ge_atTop 16] with n hn
      simp only [not_forall, not_lt]
      refine Law.pr_exists_le_card_mul_const _ fun o => le_of_eq_of_le ?_ (pr_half_wrong_le_inv_two_pow (N := n) (rate n).1
        ((rate n).2.trans (one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hn))))
      exact congrArg (·.pr fun e : Fin n → F2 => n ≤ 2 * #{j | e j ≠ 0})
        (Law.pi_map_comp (fun _ : O n × Fin n => bernoulliBit (η n)) (e := fun j => (o, j)) fun _ _ h => (Prod.mk.inj h).2))
  exact ⟨errors, (lpn fun n => O n × Fin n).of_indist_noise close, few⟩

section
variable {I ι : Type} [Fintype I] [Fintype ι]

/-- The pairs that encrypt the bits `m` under the key `c`. -/
def encryptPairs (errors : Law (ι → F2)) (c : I → F2) (m : ι → F2) : Law (Pairs I ι) :=
  (unif (I → ι → F2)).bind fun T => errors.map fun e => (T, combine T c + (e + m))

/-- The encryption of an affine function `f` of the key is a list of LPN samples, shifted by the coefficients of `f`. -/
theorem encryptPairs_affine (errors : Law (ι → F2)) (f : Pairs I ι) :
    ((unif (I → F2)).bind fun c => encryptPairs errors c (combine f.1 c + f.2)) =
      (noisy (unif (I → ι → F2)) errors).map (· + f) := by
  refine Law.ext' fun φ => ?_
  simp only [encryptPairs, noisy, Law.ex_bind, Law.ex_map]
  rw [Law.ex_comm, ← ex_unif_comp (law_add_right f.1)]
  refine Law.ex_congr _ fun T => Law.ex_congr _ fun c => Law.ex_congr _ fun e => congrArg φ (Prod.ext rfl ?_)
  have split : combine (T + f.1) c = combine T c + combine f.1 c := by
    simp only [combine, Pi.add_apply, smul_add, Finset.sum_add_distrib]
  calc combine (T + f.1) c + (e + (combine f.1 c + f.2)) = combine T c + e + f.2 + (combine f.1 c + combine f.1 c) := by
        rw [split]; abel
    _ = combine T c + e + f.2 := by rw [F2.module_add_self, add_zero]

end

/-- **Lemma 10.2.** There is a secret-key encryption scheme with keys of `n ^ σ` bits in which a ciphertext is a circuit
that maps the key to the message, with `n²` gates for each bit of the message. The encryptions of all affine functions
of the key look like one fixed distribution. -/
theorem circular_security (hard : Assumption) : ∃ σ ≥ 1, ∀ (O : ℕ → Type) [∀ n, Fintype (O n)] [PolyCard O] (s : ℕ → ℕ),
    PolyBounded s → (∀ᶠ n in atTop, n * (n * Fintype.card (O n)) ≤ s n) →
    ∃ (encrypt : ∀ n, Str (n ^ σ) → (O n → F2) → Law (AndCircuit (Fin (n ^ σ)) (s n) (O n)))
      (dummy : ∀ n, Law (AndCircuit (Fin (n ^ σ)) (s n) (O n))),
      (∀ n c m, ∀ g ∈ (encrypt n c m).support, ReadsEarlier g) ∧
      (∀ᶠ n in atTop, ∀ c m, ∀ g ∈ (encrypt n c m).support, ∃ z, IsRun g c m z) ∧
      ∀ f : ∀ n, Pairs (Fin (n ^ σ)) (O n),
        Indistinguishable (fun n => (unif (Str (n ^ σ))).bind fun c => encrypt n c (combine (f n).1 c + (f n).2)) dummy := by
  obtain ⟨σ, hσ, lpn⟩ := lpn_with_minority_errors hard
  refine ⟨σ, hσ, fun O _ _ s hs room => ?_⟩
  have := PolyCard.fin hs
  obtain ⟨errors, hides, few⟩ := lpn O
  choose D affine ordered runs using fun n => exists_decryptor (Fin (n ^ σ)) (O n) n (s n)
  refine ⟨fun n c m => (encryptPairs (errors n) c fun k => m k.1).map (D n), fun n => law (D n), fun n c m g hg => ?_, ?_,
    fun f => ?_⟩
  · obtain ⟨x, -, rfl⟩ := Law.mem_support_map.1 hg
    exact ordered n x
  · filter_upwards [room, few] with n room few c m g hg
    obtain ⟨x, hx, rfl⟩ := Law.mem_support_map.1 hg
    obtain ⟨T, -, hx⟩ := Law.mem_support_bind.1 hx
    obtain ⟨e, he, hx⟩ := Law.mem_support_map.1 hx
    have bits : combine x.1 c + x.2 = fun k => e k + m k.1 := by
      rw [← hx]
      exact (add_assoc ..).symm.trans (by rw [F2.module_add_self, zero_add]; rfl)
    simpa only [bits, fun o => majority_eq (not_le.2 (few e he o)) (m o)] using runs n room x c
  · let f' (n : ℕ) : Pairs (Fin (n ^ σ)) (O n × Fin n) := (fun v k => (f n).1 v k.1, fun k => (f n).2 k.1)
    have shifted := Indistinguishable.map hides.looksUniform (f := fun n x => D n (x + f' n))
      (polySize_of_affine fun n => (affine n).comp (.add .id (.const _)))
    refine (Indistinguishable.of_eq fun n => ?_).trans (shifted.trans (.of_eq fun n => ?_))
    · rw [← Law.map_map _ (· + f' n) (D n), ← encryptPairs_affine, Law.bind_map]
      exact Law.bind_congr _ fun c => congrArg (fun m => (encryptPairs (errors n) c m).map (D n))
        (funext fun k => by simp [f', combine, Finset.sum_apply])
    · exact law_comp (law_add_right (f' n)) (D n)

end BeyondAlekhnovich
