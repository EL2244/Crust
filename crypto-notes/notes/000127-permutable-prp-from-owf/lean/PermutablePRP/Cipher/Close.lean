import PermutablePRP.Cipher.Construction
import PermutablePRP.Tables.Uniform

/-! # With truly random coins, the cipher is a nearly uniform permutation -/

noncomputable section
namespace PermutablePRP
open Complexity Cryptography

/-- **Lemma 8.2.** There are `2 ^ 2n` names, and each table errs by at most `2 ^ -(λ + 2n)`. -/
theorem Sampler.close_perm (sampler : Sampler) (lam N : ℕ) :
    Close (1 / 2 ^ lam) (law (sampler.perm (lam := lam) N)) (unif _) := by
  rcases lam with _ | lam
  · simpa using close_one _ _
  let μ : Law (Margins → ℕ) := law fun (seeds : Fin (sampler.leaves (lam + 1) N) → Str (lam + 1)) m =>
    sampler.draw _ _ m fun j => orZero (seeds j) 0
  have fair : (law fun (seeds : Fin (sampler.leaves (lam + 1) N) → Str (lam + 1)) j => orZero (seeds j) 0) = unif _ := by
    rw [law_pi_eq_pi fun _ (k : Str (lam + 1)) => orZero k 0, unif_fun]
    exact congrArg Law.pi (funext fun _ => (congrArg (Law.map · _) (unif_fun _ _)).trans (Law.pi_map_apply (fun _ => unif F2) 0))
  have tables (m : Margins) (balanced : m.Balanced) (le : m.total ≤ N) :
      Close (1 / 2 ^ (lam + 1 + 2 * width N)) (randomTable μ m) (hypergeometric m) := by
    have close := sampler.close (width N) (lam + 1 + 2 * width N) m balanced (le.trans (Nat.le_pow_clog one_lt_two N))
    rwa [law, ← fair] at close
  have independent : law (sampler.perm (lam := lam + 1) N) = randomPerm N (name N) μ := by
    rw [randomPerm, Law.iid, ← law_pi_eq_pi]
    rfl
  rw [independent]
  refine (close_randomPerm_unif name_injective tables).mono (le_of_eq ?_)
  rw [show Fintype.card (Str (width N + width N)) = 2 ^ (2 * width N) by simp [two_mul]]
  push_cast
  rw [pow_add _ (lam + 1)]
  field_simp

end PermutablePRP
