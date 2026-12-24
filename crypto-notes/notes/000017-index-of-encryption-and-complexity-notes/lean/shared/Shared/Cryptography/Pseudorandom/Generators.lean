import Shared.Complexity.PolyTime.Bits.Renaming
import Shared.Cryptography.Efficient
import Shared.Cryptography.Pseudorandom.Stream

/-!
# Efficient generators

Any efficient generator that gains at least one bit gives one with a seed of exactly `n` bits and any polynomial number of
output bits.
-/

noncomputable section
namespace Cryptography
open Complexity Filter

variable {L : Level} [L.IsStandard] {P Q : ℕ → ℕ → ℝ → Prop}

/-- A reduction whose size and loss are polynomial in the security parameter `n` and the attacker's size `S`. -/
theorem Reduces.of_polynomial_loss (size loss : ℕ → ℕ → ℕ)
    (r : ∀ᶠ n in atTop, ∀ S, ∀ ε > 0, P n (size n S) ε → Q n S (loss n S * ε))
    (poly : PBound (ext enc fun _ : ℕ => ℕ) fun p => size p.1 p.2 + loss p.1 p.2) (hP : Monotonic P := by monotonic)
    (hQ : Monotonic Q := by monotonic) : Reduces P Q := by
  obtain ⟨c, hc⟩ := poly
  refine .intro hP hQ (2 * c + 1) ?_
  filter_upwards [r, eventually_ge_atTop 5] with n r large S hS secure
  have bound : size n S + loss n S ≤ S ^ (2 * c) := by
    refine (hc ⟨n, S⟩).trans ?_
    rw [pow_mul]
    refine Nat.pow_le_pow_left ?_ c
    show (enc n).size + (enc S).size + 1 + 1 ≤ _
    rw [size_enc_nat, size_enc_nat]
    nlinarith
  have pos : (0 : ℝ) < S := Nat.cast_pos.2 (by omega)
  refine hQ (r S _ (by positivity) (hP secure ?_ le_rfl)) le_rfl ?_
  · exact le_trans (by omega) (Nat.pow_le_pow_right (by omega) (2 * c).le_succ)
  · have : (loss n S : ℝ) ≤ (S : ℝ) ^ (2 * c) := by exact_mod_cast (by omega : loss n S ≤ S ^ (2 * c))
    rw [mul_one_div, div_le_div_iff₀ (by positivity) pos, pow_succ, one_mul]
    gcongr

/-- A size bound that can itself be computed. -/
theorem PolySize.exists_ptime {X Y : ℕ → Type} [∀ n, Bits (X n)] [∀ n, Bits (Y n)] {f : ∀ n, X n → Y n} (h : PolySize f) :
    ∃ c : ℕ → ℕ, PTime enc c ∧ ∀ n, HasCirc (f n) (c n) :=
  let ⟨_, ⟨d, le⟩, circ⟩ := h
  ⟨fun n => n ^ d + d, by ptime, fun n => (circ n).mono (le n)⟩

/-- A smaller security parameter `k n = n ^ Ω(1)` at which the length `a` is at most `n`. -/
theorem exists_smaller_parameter {a : ℕ → ℕ} (ha : PBound enc a) :
    ∃ (k : ℕ → ℕ) (c : ℕ), PTime enc k ∧ ∀ᶠ n in atTop, a (k n) ≤ n ∧ n ≤ k n ^ c := by
  obtain ⟨d, hd⟩ := ha
  obtain ⟨n₀, root⟩ := PTime.exists_root.{0} (k := 2 * d + 1) (by omega) 3
  obtain ⟨k, hk, spec⟩ := root (e := (enc : ℕ → Tree)) (t := fun n => max n n₀) (by ptime) fun _ => le_max_right _ _
  refine ⟨k, 2 * (2 * d + 1), hk, ?_⟩
  filter_upwards [eventually_ge_atTop n₀] with n large
  obtain ⟨three, below, above⟩ := spec n
  rw [max_eq_left large] at below above
  refine ⟨le_trans ?_ ((Nat.pow_le_pow_right (by omega) (2 * d).le_succ).trans below), above⟩
  rw [pow_mul]
  exact (hd _).trans (Nat.pow_le_pow_left (by rw [size_enc_nat]; nlinarith) d)

/-- Iterate the generator at a smaller security parameter, taking one bit from each step. -/
private theorem exists_on_strings {a b m : ℕ → ℕ} {G : ∀ n, Str (a n) → Str (b n)} (ha : PTime enc a) (hb : PTime enc b)
    (hm : PTime enc m) (eff : Efficient G) (secure : L fun n => Pseudorandom (law (G n)))
    (longer : ∀ᶠ n in atTop, a n < b n) :
    ∃ G' : ∀ n, Str n → Str (m n), Efficient G' ∧ L fun n => Pseudorandom (law (G' n)) := by
  let first {i : ℕ} (j : ℕ) (x : Str i) : Str j := fun p => if h : p.val < i then x ⟨p, h⟩ else 0
  have eq {i j : ℕ} (le : j ≤ i) : first (i := i) j = fun x p => x (p.castLE le) :=
    funext fun _ => funext fun p => dite_eq_left _
  have uniform {i j : ℕ} (le : j ≤ i) : law (first (i := i) j) = unif _ := eq le ▸ law_restrict (Fin.castLE_injective le)
  let split {i : ℕ} (y : Str (i + 1)) : Str i × F2 := (fun p => y p.succ, y ⟨0, i.succ_pos⟩)
  obtain ⟨step, eff', secure'⟩ : ∃ step : ∀ n, Str (a n) → Str (a n) × F2, Efficient step ∧
      L fun n => Pseudorandom (law (step n)) := by
    refine ⟨fun n x => split (first (a n + 1) (G n x)), ?_, Level.imp secure (by monotonic) (longer.mono fun n lt S ε h => ?_)⟩
    · simp only [split, first, Fin.val_succ]
      efficient [eff.call]
    · exact (h.map_proj (f := first (a n + 1)) (by rw [eq lt]; fun_prop) (uniform lt)).map_proj (f := split)
        (by unfold split; fun_prop) (law_bijective ((Fin.consEquiv fun _ => F2).symm.trans (Equiv.prodComm _ _)).bijective)
  obtain ⟨c, hc, circ⟩ := eff'.polySize.exists_ptime
  obtain ⟨k, d, hk, fits⟩ := exists_smaller_parameter ha.pbound
  refine ⟨fun n x => stream (step (k n)) (m n) (first (a (k n)) x), ?_, ?_⟩
  · have length : PTime enc fun n => a (k n) := ha.pull k hk
    have time : PTime (ext enc fun n => Str (a (k n))) fun p => step (k p.1) p.2 := eff'.call hk.weaken PTime.var
    unfold stream
    simp only [first]
    efficient
  · have size : PTime enc fun n => c (k n) := hc.pull k hk
    refine Level.IsStandard.of_reduces (Level.IsStandard.comp secure' (by monotonic) (fits.mono fun _ h => h.2))
      (.of_polynomial_loss (fun n S => S + m n * c (k n)) (fun n _ => m n) (fits.mono fun n fits S ε _ h => ?_) (by ptime))
    rw [law_comp (uniform fits.1)]
    exact Pseudorandom.stream h (circ _) le_rfl

variable {X Y : ℕ → Type} [∀ n, Bits (X n)] [∀ n, Coded (X n)] [∀ n, Coded (Idx (X n))] [∀ n, AddCommGroup (X n)]
  [∀ n, LinearBits (X n)] [∀ n, Finite (X n)] [∀ n, Bits (Y n)] [∀ n, Coded (Y n)] [∀ n, Coded (Idx (Y n))]
  [∀ n, AddCommGroup (Y n)] [∀ n, LinearBits (Y n)] [∀ n, Finite (Y n)]

/-- **Any stretch gives every polynomial stretch,** with a seed of exactly `n` bits. -/
theorem exists_generator {G : ∀ n, X n → Y n} (eff : Efficient G) (secure : L fun n => Pseudorandom (law (G n)))
    (longer : ∀ᶠ n in atTop, len (X n) < len (Y n)) (Z : ℕ → Type) [∀ n, Bits (Z n)] [∀ n, Coded (Z n)]
    [∀ n, Coded (Idx (Z n))] [∀ n, AddCommGroup (Z n)] [∀ n, LinearBits (Z n)] [∀ n, Finite (Z n)]
    (hX : PSpace enc X := by ptime) (hY : PSpace enc Y := by ptime) (hZ : PSpace enc Z := by ptime) :
    ∃ G' : ∀ n, Str n → Z n, Efficient G' ∧ L fun n => Pseudorandom (law (G' n)) := by
  obtain ⟨a, φ, ha, hφ⟩ := hX.exists_rename
  obtain ⟨b, ψ, hb, hψ⟩ := hY.exists_rename
  obtain ⟨m, χ, hm, hχ⟩ := hZ.exists_rename
  obtain ⟨G', eff', secure'⟩ := exists_on_strings (L := L) (G := fun n x => ψ n (G n ((φ n).symm x))) ha hb hm
    (efficient_iff.2 (hψ.ptime (eff.call PTime.self.weaken hφ.bwd)))
    (Level.imp secure (by monotonic) (.of_forall fun n S ε h => by
      rw [law_equiv (φ n).symm fun x => ψ n (G n x)]
      exact h.map_proj (hψ.isRenaming n).proj (law_bijective (ψ n).bijective)))
    (longer.mono fun n lt => by simpa [← (hφ.isRenaming n).len_eq, ← (hψ.isRenaming n).len_eq] using lt)
  exact ⟨fun n x => (χ n).symm (G' n x), efficient_iff.2 (hχ.symm.ptime (efficient_iff.1 eff')),
    Level.imp secure' (by monotonic) (.of_forall fun n S ε h =>
      h.map_proj (hχ.isRenaming n).proj_symm (law_bijective (χ n).symm.bijective))⟩

/-- Any efficient generator that gains at least one bit gives one that doubles a seed of `n` bits. -/
theorem GeneratorExists.of_generator {G : ∀ n, X n → Y n} (eff : Efficient G) (secure : L fun n => Pseudorandom (law (G n)))
    (longer : ∀ᶠ n in atTop, len (X n) < len (Y n)) (hX : PSpace enc X := by ptime) (hY : PSpace enc Y := by ptime) :
    GeneratorExists L := exists_generator eff secure longer (fun n => Str n × Str n) hX hY

/-- The same for a generator on strings. -/
theorem GeneratorExists.of_stretch {a b : ℕ → ℕ} {G : ∀ n, Str (a n) → Str (b n)} (ha : PolyTime a) (eff : Efficient G)
    (secure : L fun n => Pseudorandom (law (G n))) (longer : ∀ᶠ n in atTop, a n < b n) : GeneratorExists L := by
  rw [polyTime_iff_ptime] at ha
  have hb := eff.length (x := fun _ _ => 0) (by ptime)
  exact .of_generator eff secure (by simpa using longer)

/-- A generator into any space of strings of polynomial length. -/
theorem GeneratorExists.into (h : GeneratorExists L) (Y : ℕ → Type) [∀ n, Bits (Y n)] [∀ n, Coded (Y n)]
    [∀ n, Coded (Idx (Y n))] [∀ n, AddCommGroup (Y n)] [∀ n, LinearBits (Y n)] [∀ n, Finite (Y n)]
    (hY : PSpace enc Y := by ptime) : ∃ G : ∀ n, Str n → Y n, Efficient G ∧ L fun n => Pseudorandom (law (G n)) :=
  let ⟨_, eff, secure⟩ := h
  exists_generator eff secure ((eventually_gt_atTop 0).mono fun n pos => by simpa using pos) Y (hZ := hY)

/-- A generator with any polynomial number of output bits. -/
theorem GeneratorExists.stretch (h : GeneratorExists L) {m : ℕ → ℕ} (hm : PolyTime m) :
    ∃ G : ∀ n, Str n → Str (m n), Efficient G ∧ L fun n => Pseudorandom (law (G n)) :=
  h.into _ (.cube (polyTime_iff_ptime.1 hm))

/-- A generator that doubles its seed is a one-way function. -/
theorem GeneratorExists.oneWayFunctionExists (h : GeneratorExists L) : OneWayFunctionExists L := by
  obtain ⟨G, eff, secure⟩ := h.into fun n => Str (n + n)
  obtain ⟨c, hc, circ⟩ := eff.polySize.exists_ptime
  have both := Level.IsStandard.and secure (Level.of_le_inv_two_pow (L := L) (δ := fun n => 1 / 2 ^ n)
    (.of_forall fun _ => le_rfl)) (by monotonic) (by monotonic)
  refine ⟨_, G, eff, Level.IsStandard.of_reduces both (.of_polynomial_loss (fun n S => c n + S + 2 * (n + n))
    (fun _ _ => 2) (.of_forall fun n S ε _ h => ?_) (by ptime))⟩
  refine (Pseudorandom.oneWay (S' := S) h.1 (circ n) (by simp)).mono le_rfl ?_
  have : (Nat.card (Str n) / Nat.card (Str (n + n)) : ℝ) = 1 / 2 ^ n := by
    simp [pow_add]
  push_cast
  linarith [h.2]

end Cryptography
