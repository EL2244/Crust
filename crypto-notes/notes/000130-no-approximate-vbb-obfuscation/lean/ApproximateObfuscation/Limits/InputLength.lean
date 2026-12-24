import ApproximateObfuscation.Background.Inverters
import ApproximateObfuscation.Background.Strings
import Shared.Complexity.PolyTime.Circuit.GateAdvice
import Shared.Cryptography.OneWay.Existence

/-!
# A one-way function may have inputs of any polynomial length

The assumption asks for a function on `N` bits for every `N`. From a function with longer inputs we get one by taking a root of
`N` as the security parameter, and ignoring the bits that are left over. Against circuits, the library has this.
-/

noncomputable section

namespace ApproximateObfuscation

open Complexity Cryptography Shared Filter

/-- Unused bits in the input, and another way to write the output, do not help an inverter. -/
theorem inversionRate_comp_le {X X' Y Y' : Type} [Finite X] [Nonempty X] [Finite X'] [Nonempty X'] (f : X → Y) {cut : X' → X}
    {pad : Y → Y'} (uniform : law cut = unif X) (injective : Function.Injective pad) (A : Y' → Law X') :
    inversionRate (fun x => pad (f (cut x))) A ≤ inversionRate f fun y => (A (pad y)).map cut :=
  le_trans (Law.ex_mono _ fun _ => Law.pr_mono _ fun _ eq => injective eq)
    (ex_unif_comp uniform fun x => (A (pad (f x))).pr fun x' => f (cut x') = f x).le

namespace Attackers.CannotInvert

variable {𝒜 : Attackers} {X Y : ℕ → Type} [∀ n, Coded (X n)] [∀ n, Bits (X n)] [∀ n, Coded (Idx (X n))] [∀ n, Finite (X n)]
  [∀ n, AddCommGroup (X n)] [∀ n, Coded (Y n)] [∀ n, Bits (Y n)] [∀ n, Coded (Idx (Y n))] {f : ∀ n, X n → Y n}

/-- A machine with advice can run the best circuit of each polynomial size. -/
theorem circuits (hard : nonuniform.CannotInvert f) (hX : PSpace enc X) (hY : PSpace enc Y) :
    Polynomially fun n => OneWay (f n) := fun c => by
  have best (n : ℕ) : ∃ A : Y n → X n, HasCirc A (n ^ c) ∧
      (((unif (X n)).pr fun x => f n (A (f n x)) = f n x) ≤ 1 / (n ^ c : ℕ) → OneWay (f n) (n ^ c) (1 / (n ^ c : ℕ))) := by
    by_contra! h
    exact (h (fun _ => 0) (IsProj.hasCirc (by fun_prop))).2 fun A small => (h A small).1
  choose A small best using best
  obtain ⟨e, hn, short, run⟩ := exists_advice (e := enc) small (by ptime) hY hX
  filter_upwards [(hard e ⟨hn, short, nofun⟩ (fun n y => .pure (A n y)) (by ptime)).abs_le_inv_pow c] with n fails
  exact best n (by rw [Nat.cast_pow]; exact (le_abs_self _).trans fails)

variable [∀ n, LinearBits (X n)] [∀ n, AddCommGroup (Y n)] [∀ n, LinearBits (Y n)]

/-- Without advice, the reduction does not know at which of the lengths `N` with the same root the inverter succeeds. It
picks one at random. -/
theorem machines (hard : uniform.CannotInvert f) (hf : Efficient f) (hX : PSpace enc X) (hY : PSpace enc Y) :
    OneWayFunctionsExist .uniform := by
  obtain ⟨a, φ, -, ha, -, read, -⟩ := exists_flattening X hX
  obtain ⟨b, ψ, -, hb, write, -⟩ := exists_flattening Y hY
  obtain ⟨k, d, hk, fits⟩ : ∃ (k : ℕ → ℕ) (d : ℕ), PTime enc k ∧ ∀ᶠ N in atTop, a (k N) + b (k N) ≤ N ∧ N ≤ k N ^ d := by
    obtain ⟨c, hc⟩ := (polyBounded_of_pbound (ha.pbound.add hb.pbound)).exists_le_pow
    refine ⟨(c + 1).nthRoot, 2 * (c + 1), PTime.self.nthRoot _, (eventually_ge_atTop ((2 + 2) ^ (c + 1))).mono fun N hN => ?_⟩
    obtain ⟨two, below, above⟩ := nthRoot_bounds c.succ_pos hN
    exact ⟨((hc _ two).trans (Nat.pow_le_pow_right (two_pos.trans_le two) c.le_succ)).trans below, above⟩
  let cut (n : ℕ) {N : ℕ} (x : Str N) : X n := (φ n).symm (beginning (a n) x)
  let pad {n : ℕ} (N : ℕ) (y : Y n) : Str N := beginning N (ψ n y)
  refine ⟨fun N => N, fun N x => pad N (f (k N) (cut (k N) x)), ?_, fun A hA => ?_⟩
  · exact efficient_iff.2 (ptime_beginning PTime.self.weaken (write.call hk.weaken
      (hf.call hk.weaken (read.call hk.weaken (ptime_beginning (ha.pull k hk).weaken .var)))))
  have total := hard.sum uniform.knows_enc (ι := fun n => Fin (n ^ d + 1)) (by ptime) hX.pAdd.zero
    (fun n N y => (A N (pad N y)).map fun x => cut n x) (by unfold pad cut; ptime [hA.call, read.call, write.call])
  refine (total.comp (fits.mono fun _ h => h.2)).of_le (fits.mono fun N ⟨room, near⟩ => ?_)
  refine (abs_of_nonneg (inversionRate_nonneg _ (A N))).trans_le (le_trans ?_
    (Finset.single_le_sum (fun _ _ => inversionRate_nonneg _ _) (Finset.mem_univ ⟨N, Nat.lt_succ_of_le near⟩)))
  exact inversionRate_comp_le (f (k N)) (cut := cut (k N)) (pad := pad N)
    ((law_comp (law_beginning (le_of_add_le_left room)) _).trans (law_bijective (φ (k N)).symm.bijective))
    ((beginning_injective (le_of_add_le_right room)).comp (ψ (k N)).injective) (A N)

/-- Any efficient function between spaces of bit strings will do, if the attackers cannot invert it. -/
theorem oneWayFunctionsExist (hard : 𝒜.CannotInvert f) (hf : Efficient f) (hX : PSpace enc X) (hY : PSpace enc Y) :
    OneWayFunctionsExist 𝒜 := by
  cases 𝒜
  · exact hard.machines hf hX hY
  · exact OneWayFunctionExists.of_oneWay (L := Polynomially) hf (hard.circuits hX hY) hX hY

end Attackers.CannotInvert

end ApproximateObfuscation
