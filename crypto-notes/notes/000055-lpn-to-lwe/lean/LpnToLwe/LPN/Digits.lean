import LpnToLwe.Basic.Instances
import LpnToLwe.Garbling.Hiding
import Shared.Complexity.Bits.Binary

/-!
# One noisy codeword for each binary digit

The lifting argument of Liu, Wang, Yang and Yu. If `z = H g + e` looks random modulo 2, then `z₀ + 2 z₁ + 4 z₂ + …`,
with independent `g` and `e` in each term, looks random modulo `2 ^ J`. The last term masks the top digit and the
carries that arrive there, the term before it masks the next digit, and so on.
-/

noncomputable section
namespace LpnToLwe
open Complexity Cryptography Matrix Finset

variable {ι κ R : Type} [Fintype ι] [Fintype κ] [CommRing R] {S J : ℕ} {ε : ℝ}

/-- A binary vector, read as a vector of zeros and ones. -/
def lift (x : κ → F2) : κ → R := fun c => (x c).val

section
variable [Finite R] {ρ ρ' : Law ((κ → R) × (ι → R))}

/-- An independent secret and error can be added to a system. -/
theorem system_add (h : system ρ ≋[S, ε] system ρ') (π : Law ((κ → R) × (ι → R))) :
    system (π + ρ) ≋[S, ε] system (π + ρ') := by
  refine (AffIndist.bind π fun p => h.map fun q => (q.1, q.1 *ᵥ p.1 + p.2 + q.2)).congr ?_ ?_ <;>
    (ext; simp [system, mulVec_add, add_add_add_comm _ (_ *ᵥ _)])

/-- The right-hand side of a system can be multiplied by a constant. -/
theorem system_smul (h : system ρ ≋[S, ε] system ρ') (c : R) :
    system (ρ.map (c • ·)) ≋[S, ε] system (ρ'.map (c • ·)) := by
  refine (h.map fun q => (q.1, c • q.2)).congr ?_ ?_ <;> (ext; simp [system, mulVec_smul])

/-- With a uniform error, a system is uniform. -/
theorem system_uniform_error : system (law fun u : ι → R => ((0 : κ → R), u)) = unif _ := by
  rw [← law_id, law_prod' fun q : Matrix ι κ R × (ι → R) => q]
  simp [system]

/-- Adding `c` times a uniform pair to a system is the same as adding `c` times a uniform vector to its error, because
the matrix is uniform already. -/
theorem system_add_multiple (ρ : Law ((κ → R) × (ι → R))) (c : R) :
    system ρ + law (fun q : Matrix ι κ R × (ι → R) => c • q) = system (ρ + law fun u : ι → R => (0, c • u)) := by
  let X := Matrix ι κ R × (ι → R)
  rw [system, system, add_law ρ, Law.bind_bind, bind_add_law]
  refine ρ.bind_congr fun ⟨x, e⟩ => ?_
  ext φ
  simp only [ex_add_law, ex_law, Law.ex_bind, Law.ex_map]
  let ψ (q : X) := φ (q.1, q.1 *ᵥ x + c • q.2 + e)
  have onto := ex_unif_comp (law_of_surjective (Ω := Matrix ι κ R × X) (Ω' := X)
    (.mk' (fun q => (q.1 + c • q.2.1, q.2.2 - q.2.1 *ᵥ x)) fun a b => by
      apply Prod.ext <;> simp [X, add_mulVec] <;> abel) fun q => ⟨(q.1, 0, q.2), by simp⟩) ψ
  rw [ex_unif_pair, ex_unif_pair ψ, Law.ex_comm _ (unif (ι → R))] at onto
  refine .trans ?_ (onto.trans (Law.ex_congr _ fun u => Law.ex_congr _ fun A => congrArg φ (Prod.ext rfl ?_)))
  · refine Law.ex_congr _ fun A => Law.ex_congr _ fun q => congrArg φ (Prod.ext rfl ?_)
    show A *ᵥ x + e + c • q.2 = (A + c • q.1) *ᵥ x + c • (q.2 - q.1 *ᵥ x) + e
    rw [add_mulVec, smul_mulVec, smul_sub]; abel
  · show A *ᵥ x + c • u + e = A *ᵥ (x + 0) + (e + c • u)
    rw [add_zero]; abel

end

/-- The lowest digits look random, once a uniform summand hides the higher ones. -/
theorem lowest_digit {ρ : Law ((κ → F2) × (ι → F2))} (h : BitsLookUniform S ε (system ρ)) (hJ : J ≠ 0) :
    system (ρ.map (fun p => (lift p.1, lift p.2)) + law fun u : ι → ZMod (2 ^ J) => (0, (2 : ZMod (2 ^ J)) • u))
      ≋[S, ε] unif _ := by
  let parity : ZMod (2 ^ J) →+* F2 := ZMod.castHom (dvd_pow_self 2 hJ) F2
  have parity_lift (b : F2) : parity (b.val : ℕ) = b := by rw [map_natCast, ZMod.natCast_zmod_val]
  have half (x : ZMod (2 ^ J)) : 2 * ((x.val / 2 : ℕ) : ZMod (2 ^ J)) = x - ((parity x).val : ℕ) := by
    conv_rhs => rw [← ZMod.natCast_zmod_val x, map_natCast, ZMod.val_natCast]
    exact eq_sub_of_add_eq (by exact_mod_cast congrArg (Nat.cast (R := ZMod (2 ^ J))) (Nat.div_add_mod x.val 2))
  let X := Matrix ι κ (ZMod (2 ^ J)) × (ι → ZMod (2 ^ J))
  let reduceMatrix : Matrix ι κ (ZMod (2 ^ J)) →+ Matrix ι κ F2 := parity.toAddMonoidHom.mapMatrix
  let reduce : X →+ Matrix ι κ F2 × (ι → F2) := reduceMatrix.prodMap (parity.toAddMonoidHom.compLeft ι)
  let up (q : Matrix ι κ F2 × (ι → F2)) : X := (fun i => lift (q.1 i), lift q.2)
  have reduce_up (q) : reduce (up q) = q := by ext <;> exact parity_lift _
  let double : X →+ X := DistribSMul.toAddMonoidHom X (2 : ZMod (2 ^ J))
  -- After adding twice a uniform pair, only the residues modulo 2 matter.
  have only_parity (μ : Law X) : law double + μ = law double + (μ.map reduce).map up := by
    refine absorb (law double) μ (fun q => q) (fun q => up (reduce q)) fun q => ?_
    convert mem_absorbed_law double (fun i c => ((q.1 i c).val / 2 : ℕ), fun i => ((q.2 i).val / 2 : ℕ)) using 1
    exact Prod.ext (funext₂ fun _ _ => (half _).symm) (funext fun _ => (half _).symm)
  have real : (system (ρ.map fun p => (lift p.1, lift p.2))).map reduce = system ρ := by
    simp only [system, Law.map_bind, Law.bind_map, law_map]
    refine ρ.bind_congr fun p => ?_
    refine .trans (law_congr fun A => ?_) (law_comp (law_of_surjective reduceMatrix
      fun A => ⟨_, congrArg Prod.fst (reduce_up (A, 0))⟩) fun A => (A, A *ᵥ p.1 + p.2))
    refine Prod.ext rfl (funext fun i => ?_)
    show parity (∑ c, A i c * ((p.1 c).val : ℕ) + ((p.2 i).val : ℕ)) = ∑ c, parity (A i c) * p.1 c + p.2 i
    simp only [map_add, map_sum, map_mul, parity_lift]
  have entry (i : Idx (Matrix ι κ F2 × (ι → F2))) :=
    affineIn.of_bit (Set.mem_range_self (f := bit) i) fun b => ((b.val : ℕ) : ZMod (2 ^ J))
  have affine : up ∈ affineIn (Set.range bit) X := affineIn.prodMk
    (affineIn.pi (A := fun _ : ι => κ → ZMod (2 ^ J)) fun i => affineIn.pi fun c =>
      entry (.inl ⟨i, c, ()⟩))
    (affineIn.pi fun i => entry (.inr ⟨i, ()⟩))
  refine ((h X up affine).add_left (law double)).congr ?_ ?_
  · rw [← real, ← only_parity, add_comm]
    exact system_add_multiple _ 2
  · rw [← unif_map up, ← law_of_surjective reduce fun q => ⟨_, reduce_up q⟩, ← unif_map reduce, ← only_parity, add_unif]

/-- **Lemma 7.2.** A system that is pseudorandom modulo 2 gives one that is pseudorandom modulo `2 ^ J`, with an
independent secret and error for each binary digit. -/
theorem system_digits {ρ : Law ((κ → F2) × (ι → F2))} (h : BitsLookUniform S ε (system ρ)) (J : ℕ) :
    system (∑ p ∈ range J, ρ.map fun z => (2 : ZMod (2 ^ J)) ^ p • ((lift z.1 : κ → ZMod (2 ^ J)), lift z.2))
      ≋[S, J * ε] unif (Matrix ι κ (ZMod (2 ^ J)) × (ι → ZMod (2 ^ J))) := by
  let digit (p : ℕ) : Law ((κ → ZMod (2 ^ J)) × (ι → ZMod (2 ^ J))) :=
    ρ.map fun z => (2 : ZMod (2 ^ J)) ^ p • (lift z.1, lift z.2)
  let rest (p : ℕ) := law fun u : ι → ZMod (2 ^ J) => ((0 : κ → ZMod (2 ^ J)), (2 : ZMod (2 ^ J)) ^ p • u)
  have hybrid (t : ℕ) (ht : t ≤ J) : system ((∑ p ∈ range t, digit p) + rest t) ≋[S, t * ε] unif _ := by
    induction t with
    | zero => simpa [rest, system_uniform_error] using .refl _
    | succ t ih =>
      have step : system (digit t + rest (t + 1)) ≋[S, ε] system (rest t) := by
        refine (system_smul ((lowest_digit (J := J) h (by omega)).congr rfl system_uniform_error.symm) (2 ^ t)).congr
          (congrArg _ ?_) (congrArg _ ?_) <;> ext <;> simp [digit, rest, smul_smul, pow_succ]
      rw [sum_range_succ, add_assoc]
      exact ((system_add step _).trans (ih (by omega))).le (by push_cast; linarith)
  have top : (2 : ZMod (2 ^ J)) ^ J = 0 := by exact_mod_cast ZMod.natCast_self (2 ^ J)
  have last : rest J = 0 := by ext; simp [rest, top, Prod.mk_zero_zero]
  simpa only [last, add_zero] using hybrid J le_rfl

/-- The error `e₀ + 2 e₁ + 4 e₂ + …`. It is rare, but as likely to be large as to be small. -/
def digitSum {Q : ℕ} (e : Fin J → ι → F2) : ι → ZMod Q := ∑ p : Fin J, (2 : ZMod Q) ^ p.val • lift (e p)

/-- Uniform digits make a uniform vector. -/
theorem law_digitSum : law (digitSum (Q := 2 ^ J) : (Fin J → ι → F2) → _) = unif _ := by
  classical
  refine law_bijective ((Fintype.bijective_iff_surjective_and_card _).2
    ⟨fun x => ⟨fun p c => bin J (x c).val p, funext fun c => ?_⟩, by simp [← pow_mul, mul_comm]⟩)
  conv_rhs => rw [← ZMod.natCast_zmod_val (x c), ← num_bin (x c).val_lt]
  simp only [digitSum, num, lift, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Nat.cast_sum, Nat.cast_mul,
    Nat.cast_pow, Nat.cast_ofNat, mul_comm]

/-- LPN modulo `2 ^ J`: the secret is uniform, and each binary digit of the error is LPN noise. -/
theorem HardLPN.digits {k m : ℕ} {η : ℝ} (h : HardLPN S ε k m η) (hι : Fintype.card ι ≤ m) (J : ℕ) :
    system ((unif (Fin k → ZMod (2 ^ J))).prod (((bernoulliBits ι η).iid (Fin J)).map digitSum))
      ≋[S, J * ε] unif _ := by
  refine (system_digits (h ι hι) J).congr (congrArg _ ?_) rfl
  rw [Finset.sum_range, ← pi_map_sum, Law.pi_prod, ← unif_pi, ← law_digitSum, law, Law.map_prod_map, Law.map_map]
  exact Law.map_congr _ fun z => Prod.ext Prod.fst_sum Prod.snd_sum

end LpnToLwe
