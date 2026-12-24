import BeyondAlekhnovich.Conventions.Sums
import Shared.Complexity.Circuit.Boolean

/-!
# A hidden secret is hard to find

If the first `K` bits of the secret already make the instance look uniform, then they hide the other bits, which can
only be guessed.
-/

noncomputable section
namespace BeyondAlekhnovich
open Complexity Cryptography Filter Shared

theorem ex_unif_append {α : Type} [Finite α] [Nonempty α] {K m : ℕ} (φ : (Fin (K + m) → α) → ℝ) :
    (unif _).ex φ = (unif (Fin m → α)).ex fun y => (unif (Fin K → α)).ex fun x => φ (Fin.append x y) := by
  rw [← ex_unif_equiv (Fin.appendEquiv K m), ex_unif_pair, Law.ex_comm]
  rfl

section
variable {V : Type} [AddCommGroup V] [Module F2 V] {K m S : ℕ} {ε : ℝ}

theorem combine_append (T : Fin K → V) (T' : Fin m → V) (s : Str K) (s' : Str m) :
    combine (Fin.append T T') (Fin.append s s') = combine T s + combine T' s' := by
  simp only [combine, Fin.sum_univ_add, Fin.append_left, Fin.append_right]

variable [Finite V] [Bits V] [LinearBits V] {D : Law V}

theorem HidesSecret.hard_to_find (h : HidesSecret D K (m + S + 1) ε) : SecretIsHardToFind D (K + m) S (1 / 2 ^ m + ε) := by
  intro A hA
  -- The reduction appends `T'` to the list, and reads off the guess for the last `m` bits.
  let guess (T' : Fin m → V) (x : (Fin K → V) × V) : Str m := fun i => A (Fin.append x.1 T', x.2) (Fin.natAdd K i)
  have hidden (T' : Fin m → V) (s' : Str m) : ((noisy (unif _) D).pr fun x => guess T' (x + (0, combine T' s')) = s') ≤
      ((unif _).pr fun x => guess T' x = s') + ε := by
    have shifted := Indist.add_const (μ := noisy (unif (Fin K → V)) D) h (0, combine T' s')
    rw [unif_map, law_add_right] at shifted
    have last : IsProj fun (s : Str (K + m)) i => s (Fin.natAdd K i) := by fun_prop
    have circuit : HasCirc (guess T') S :=
      last.comp_circ (hA.comp_proj ((IsProj.id.fst.append (.const T')).prodMk IsProj.id.snd))
    have close := (le_abs_self _).trans (shifted _ (((hasCirc_eq_const s').comp circuit).mono (by simp)))
    simp only [ite_eq_left_iff, zero_ne_one, imp_false, not_not, Law.pr_map] at close
    exact sub_le_iff_le_add'.1 close
  have blind (T' : Fin m → V) : ((unif (Str m)).ex fun s' => (unif _).pr fun x => guess T' x = s') ≤ 1 / 2 ^ m :=
    (Law.ex_comm _ _ _).trans_le <| Law.ex_le_const (unif ((Fin K → V) × V)) fun x =>
      ((unif (Str m)).pr_mono (E := (guess T' x = ·)) fun _ => Eq.symm).trans_eq (by simp [pr_unif_eq])
  simp only [Law.bind_eq, Law.pr_bind (unif _), ex_unif_append]
  refine Law.ex_le_const _ fun T' => le_trans ?_ (add_le_add (blind T') le_rfl)
  rw [Law.ex_comm, ← (unif (Str m)).ex_const ε, ← Law.ex_add]
  refine Law.ex_mono _ fun s' => le_trans ?_ (hidden T' s')
  simp only [noisy, Law.pr_bind (unif _), Law.pr_map]
  refine Law.ex_mono _ fun T => Law.ex_mono _ fun s => D.pr_mono fun E found => ?_
  simp only [combine_append, add_right_comm _ _ E] at found
  simp only [guess, Prod.mk_add_mk, add_zero, found, Fin.append_right]

end

/-- It is enough that the secret is longer by a power of `n`. -/
theorem hard_to_find_of_longer {V : ℕ → Type} [∀ n, AddCommGroup (V n)] [∀ n, Module F2 (V n)] [∀ n, Finite (V n)]
    [∀ n, Bits (V n)] [∀ n, LinearBits (V n)] {D : ∀ n, Law (V n)} {K K' : ℕ → ℕ} {c : ℕ}
    (h : Polynomially fun n => HidesSecret (D n) (K n)) (bounded : PolyBounded K')
    (longer : ∀ᶠ n in atTop, K n ≤ K' n ∧ n ≤ (K' n - K n) ^ c) : Polynomially fun n => SecretIsHardToFind (D n) (K' n) := by
  have guessing := (Negligible.inv_two_pow.comp (longer.mono fun _ => And.right)).polynomially
  refine (h.and guessing).of_reduces (.linear ((monotonic_indist _ _).and (monotonic_le _))
    (fun _ _ _ _ _ => Unpredictable.mono) (.const 1) (bounded.add (.const 1)) (.const 2) ?_)
  filter_upwards [longer] with n ⟨le, _⟩ S ε _ ⟨hides, small⟩
  have hard := HidesSecret.hard_to_find (D := D n) (K := K n) (m := K' n - K n) (S := S) (Indist.mono hides (by omega) le_rfl)
  rw [Nat.add_sub_cancel' le] at hard
  exact Unpredictable.mono hard le_rfl (by push_cast; linarith)

end BeyondAlekhnovich
