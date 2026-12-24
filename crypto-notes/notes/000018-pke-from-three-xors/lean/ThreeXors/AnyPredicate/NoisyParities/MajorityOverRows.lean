import ThreeXors.AnyPredicate.NoisyParities.DepthOfSymmetricPolynomials
import ThreeXors.AnyPredicate.NoisyParities.SumOfCopiesHides
import ThreeXors.Background.Arithmetic.MajorityAsSymmetricPolynomial

/-! # Correcting errors by majority votes

Let a function φ of a public part and a secret compute a pseudorandom table up to rare errors. Mask one uniform table r
with each of 2J + 1 independent copies of that table. Then r is hidden, but whoever knows the secrets can remove the
masks and usually recover all of r by majority. The sum of many such majorities is pseudorandom even with its failures.

This sum is the weak pseudorandom function (`sumOfMajorities`). Its input holds the secrets, masked by the key.

This belongs to step 6 of the plan in `NoisySamplesAndSteps`. The main theorem does not need it. -/

open scoped Classical

noncomputable section
set_option synthInstance.maxSize 1024
namespace NoisyTools.DecP
open Pke Pke.Keys Finset

/-- The public part may also use a secret x masked by an independent uniform key, since that is just a uniform
string. -/
theorem hides_with_masked_secret {Ω K α α' β : Type} [Finite Ω] [Nonempty Ω] [AddGroup K] [Finite K] [Bits α] [Bits α']
    [Bits β] [Finite β] [Nonempty β] {s : ℕ} {ε : ℝ} {P : Ω → α} {Y : Ω → β} (h : Hides s ε P Y) (x : Ω → K)
    {f : K → α → α'} (shift : ∀ k, IsShift (f k)) :
    Hides s ε (fun p : Ω × K => f (x p.1 + p.2) (P p.1)) fun p => Y p.1 := by
  have one (k : K) := h.pub_shift (shift k)
  have mixed := Hides.mix' (P := fun (ω : Ω) (k : K) => f k (P ω)) (Y := fun ω _ => Y ω) one
  have u := law_pair_unif (X := fun ω : Ω => ω) (Y := fun ω (k : K) => x ω + k) law_id fun ω => law_add_left (x ω)
  have := mixed.comp_key u
  exact this

end NoisyTools.DecP

set_option synthInstance.maxSize 4096
namespace NoisyParity
open Pke Pke.Keys Pke.Split Finset NoisyTools NoisyTools.DecP

/-! ## One majority -/

section
variable {A R : Type} [Fintype A] [Bits R] {ζ s J : ℕ} {ε : ℝ} {Ω : Type} [Finite Ω] [Nonempty Ω] {ψ : Ω → A → R}
    {T e : Ω → A → F2}

/-- The coins of one majority: a uniform table r on the addresses A, and the coins of 2J + 1 pseudorandom tables. -/
abbrev DcOne (A Ω : Type) (J : ℕ) : Type := (A → F2) × (Fin (2 * J + 1) → Ω)

/-- What is public about vote j at the address a: the public part ψ of copy j, and the bit of r masked by the entry of
that copy's table T. -/
def maskedVotes (ψ : Ω → A → R) (T : Ω → A → F2) (ω : DcOne A Ω J) (a : A) (j : Fin (2 * J + 1)) : R × F2 :=
  (ψ (ω.2 j) a, ω.1 a + T (ω.2 j) a)

/-- The masked votes hide the table r. -/
theorem maskedVotes_hide [Finite R] [Nonempty R] (h : Hides s ε ψ T) :
    Hides s ((2 * J + 1 : ℕ) * ε + (2 * J + 1 : ℕ) * ε) (maskedVotes (J := J) ψ T) fun ω => ω.1 := by
  -- Replace the tables of all the copies by uniform ones.
  have all := h.pi (Fin (2 * J + 1))
  rw [Fintype.card_fin] at all
  let Φ (r : A → F2) (y : (Fin (2 * J + 1) → A → R) × (Fin (2 * J + 1) → A → F2)) :
      (A → Fin (2 * J + 1) → R × F2) × (A → F2) := (fun a j => (y.1 j a, r a + y.2 j a), r)
  have shift (r) : IsShift (Φ r) := .prodMk (.pi fun a => .pi fun j => .prodMk
    ((IsShift.apply a).comp ((IsShift.apply j).comp IsShift.id.fst))
    (.const_add _ ((IsShift.apply a).comp ((IsShift.apply j).comp IsShift.id.snd)))) (.const _)
  have main := Indist.shift_advice all shift
  -- Uniform masks make the votes independent of r.
  refine Hides.of_prod (μ := law fun (y : (Fin (2 * J + 1) → Ω) × (Fin (2 * J + 1) → A → F2)) a j =>
    (ψ (y.1 j) a, y.2 j a)) (indist_congr main rfl ?_)
  rw [← law_id (Ω := A → F2), ← law_pair, ← law_equiv (Equiv.prodComm ..)
    (fun p : ((Fin (2 * J + 1) → Ω) × (Fin (2 * J + 1) → A → F2)) × (A → F2) =>
      (fun a j => (ψ (p.1.1 j) a, p.1.2 j a), p.2))]
  refine law_prod_congr fun r => ?_
  exact law_comp_snd (Ξ := Fin (2 * J + 1) → Ω) (fun _ => law_add_left (fun _ : Fin (2 * J + 1) => r))
    fun p => (fun a j => (ψ (p.1 j) a, p.2 j a), r)

/-- The probability that the majority is wrong at some address, when each vote is wrong with probability at most 2^-ζ.
It is a union bound over the addresses and the sets of J + 1 votes. -/
theorem dc_rare (thin : Thin (1 / 2 ^ ζ) e) :
    ((unif (DcOne A Ω J)).pr fun ω => (fun a => majority fun j => ω.1 a + e (ω.2 j) a) ≠ ω.1) ≤
      Fintype.card A * (4 / 2 ^ ζ : ℝ) ^ (J + 1) := by
  classical
  have count : Fintype.card {T : Finset (Fin (2 * J + 1)) // #T = J + 1} ≤ 4 ^ (J + 1) :=
    (Fintype.card_subtype_le _).trans (by simp [pow_succ, pow_mul])
  -- A fixed set of J + 1 votes is wrong at a fixed address with probability at most 2^(-ζ(J + 1)).
  have one (p : A × {T : Finset (Fin (2 * J + 1)) // #T = J + 1}) :
      ((unif (DcOne A Ω J)).pr fun ω => ∀ j ∈ p.2.1, e (ω.2 j) p.1 = 1) ≤ (1 / 2 ^ ζ) ^ (J + 1) := by
    rw [pr_unif_snd (E := fun ω : Fin (2 * J + 1) → Ω => ∀ j ∈ p.2.1, e (ω j) p.1 = 1),
      pr_unif_forall_mem (Ω := fun _ => Ω) (E := fun _ ω => e ω p.1 = 1)]
    exact (prod_le_prod₀ (fun _ _ => Law.pr_nonneg ..) fun _ _ => thin _).trans_eq
      ((prod_const _).trans (congrArg _ p.2.2))
  -- A wrong majority contains such a set.
  refine (Law.pr_mono _ fun ω bad => ?_).trans ((Law.pr_exists_le_card_mul_const _ one).trans ?_)
  · obtain ⟨a, ha⟩ := Function.ne_iff.1 bad
    have many : J < #{j | e (ω.2 j) a = 1} := lt_of_not_ge fun few => ha (Obf.majority_add_of_few few _)
    obtain ⟨T, sub, card⟩ := exists_subset_card_eq (Nat.succ_le_of_lt many)
    exact ⟨(a, ⟨T, card⟩), fun j hj => (mem_filter.1 (sub hj)).2⟩
  · rw [Fintype.card_prod, Nat.cast_mul, mul_assoc, div_eq_mul_one_div 4, mul_pow]
    gcongr
    exact_mod_cast count
end

/-! ## The sum of the majorities -/

section
variable {A H L R B : Type} [Fintype A] [Fintype H] [Fintype L] [Bits R] [Bits B] [AddCommGroup B] [LinearBits B]

/-- The weak pseudorandom function, with key k and input p. For each vote, p holds a public part, a secret masked by the
key, and a masked bit. The function unmasks the secret, unmasks the bit with φ, takes the majority over L, and sums over
H. -/
def sumOfMajorities (φ : R → B → F2) (k : H → L → B) (p : H → L → (R × B) × F2) : F2 :=
  ∑ h, majority fun j => (p h j).2 + φ (p h j).1.1 ((p h j).1.2 + k h j)

/-- The function's input at the address a, put together from the masked secrets `hd` and the masked votes y. -/
def inputAtAddress (hd : H → L → B) (y : H → A → L → R × F2) (a : A) : H → L → (R × B) × F2 :=
  fun h j => (((y h a j).1, hd h j), (y h a j).2)

/-- For fixed masked secrets, the inputs come from the votes without any gates. -/
theorem isShift_inputAtAddress_votes (hd : H → L → B) : IsShift (inputAtAddress (A := A) (R := R) hd) :=
  have one (a : A) (h : H) (j : L) : IsShift fun y : H → A → L → R × F2 => y h a j :=
    (IsShift.apply j).comp ((IsShift.apply a).comp (IsShift.apply h))
  .pi fun a => .pi fun h => .pi fun j => .prodMk (.prodMk (one a h j).fst (.const _)) (one a h j).snd

/-- For fixed secrets and votes, each bit of an input is a constant, or a key bit plus a constant. -/
theorem isShift_inputAtAddress_key (x : H → L → B) (y : H → A → L → R × F2) :
    IsShift fun k : H → L → B => inputAtAddress (x + k) y :=
  .pi fun a => .pi fun h => .pi fun j => .prodMk (.prodMk (.const _)
    (.const_add (x h j) ((IsShift.apply j).comp (IsShift.apply h)))) (.const _)

/-- The key cancels its own mask, so the function applies φ to the true secrets x. -/
theorem sumOfMajorities_inputAtAddress (φ : R → B → F2) (x k : H → L → B) (y : H → A → L → R × F2) (a : A) :
    sumOfMajorities φ k (inputAtAddress (x + k) y a) = ∑ h, majority fun j => (y h a j).2 + φ (y h a j).1 (x h j) := by
  refine sum_congr rfl fun h _ => congrArg majority (funext fun j => ?_)
  simp only [inputAtAddress, Pi.add_apply, LinearBits.add_add_cancel_right]

/-- The function takes a + 3 more layers than φ, if the majority is the elementary symmetric polynomial of degree
2^a. -/
theorem hasTower_sumOfMajorities {φ : R → B → F2} {D S a : ℕ} (tw : HasTower (fun p : R × B => φ p.1 p.2) D S)
    (S1 : 1 ≤ S) (maj : ∀ x : L → F2, majority x = ∑ T ∈ univ.powersetCard (2 ^ a), ∏ i ∈ T, x i) :
    HasTower (fun p : (H → L → B) × (H → L → (R × B) × F2) => sumOfMajorities φ p.1 p.2) (D + a + 3)
      (Fintype.card H * Fintype.card L * (2 * S + 1) + (Fintype.card H * 2 ^ Fintype.card L + 1)) := by
  -- Unmasking a secret is affine, so a vote takes the layers of φ and one more.
  have pt (h : H) (j : L) : IsAffine fun p : (H → L → B) × (H → L → (R × B) × F2) => p.2 h j :=
    (IsAffine.apply j).comp ((IsAffine.apply h).comp IsAffine.id.snd)
  have key (h : H) (j : L) : IsAffine fun p : (H → L → B) × (H → L → (R × B) × F2) => p.1 h j :=
    (IsAffine.apply j).comp ((IsAffine.apply h).comp IsAffine.id.fst)
  have plus : HasTower (fun y : F2 × F2 => y.1 + y.2) 0 1 := IsAffine.hasTower (IsAffine.id.fst.add IsAffine.id.snd)
  have forms : HasTowers
      (fun (p : (H → L → B) × (H → L → (R × B) × F2)) h j => (p.2 h j).2 + φ (p.2 h j).1.1 ((p.2 h j).1.2 + p.1 h j))
      (D + 1) (2 * S + 1) := by
    rintro ⟨h, j, ⟨⟩⟩
    have r : HasTowers
        (fun p : (H → L → B) × (H → L → (R × B) × F2) => φ (p.2 h j).1.1 ((p.2 h j).1.2 + p.1 h j)) D S :=
      fun _ => tw.comp_affine ((pt h j).fst.fst.prodMk ((pt h j).fst.snd.add (key h j)))
    have := plus.subst ((IsAffine.hasTowers (pt h j).snd S1).prodMk r)
    rw [len_prod, len_F2] at this
    exact this
  -- Apply the sum of symmetric polynomials to the votes.
  have all := (hasTower_sum_of_symmetric (H := H) (L := L) a).subst forms
  simp only [len_fun, len_F2, mul_one] at all
  have e : (fun p : (H → L → B) × (H → L → (R × B) × F2) => sumOfMajorities φ p.1 p.2) =
      fun p => ∑ h, ∑ T ∈ univ.powersetCard (2 ^ a),
        ∏ j ∈ T, ((p.2 h j).2 + φ (p.2 h j).1.1 ((p.2 h j).1.2 + p.1 h j)) :=
    funext fun p => sum_congr rfl fun h _ => maj _
  rw [e]
  exact all.mono (by omega) le_rfl

/-- If one majority is right at all addresses with probability 3/4, then the sum of t majorities is pseudorandom given
its inputs. -/
theorem sumOfMajorities_pseudorandom [Finite R] [Nonempty R] [Finite B] {Ω : Type} [Finite Ω] [Nonempty Ω]
    {ψ : Ω → A → R} {T : Ω → A → F2} {x : Ω → B} {φ : R → B → F2} {s ζ J : ℕ} {ε : ℝ} (sec : Hides s ε ψ T)
    (thin : Thin (1 / 2 ^ ζ) fun ω a => T ω a + φ (ψ ω a) (x ω))
    (few : Fintype.card A * (4 / 2 ^ ζ : ℝ) ^ (J + 1) ≤ 1 / 4) (t : ℕ) :
    ∃ (Ω : Type) (_ : Finite Ω) (_ : Nonempty Ω)
      (P : Ω → (Fin t → Fin (2 * J + 1) → B) → A → Fin t → Fin (2 * J + 1) → (R × B) × F2),
      (∀ ω, IsShift (P ω)) ∧ Hides s (4 * (2 * J + 1 : ℕ) * ε + 1 / 2 ^ t)
        (fun p : Ω × (Fin t → Fin (2 * J + 1) → B) => P p.1 p.2) fun p a => sumOfMajorities φ p.2 (P p.1 p.2 a) := by
  -- Each majority usually equals its hidden table r, so the sum of t of them is hidden.
  have xo := hides_xor
    (π := fun (ω : DcOne A Ω J) a => majority fun j => ω.1 a + (T (ω.2 j) a + φ (ψ (ω.2 j) a) (x (ω.2 j))))
    (maskedVotes_hide sec) ((dc_rare thin).trans few) t
  -- The secrets may be published too, masked by the key.
  have main := hides_with_masked_secret xo (fun ω h j => x ((ω h).2 j))
      (f := inputAtAddress (A := A)) isShift_inputAtAddress_votes
  refine ⟨Fin t → DcOne A Ω J, inferInstance, inferInstance,
    fun ω k => inputAtAddress ((fun h j => x ((ω h).2 j)) + k) fun h => maskedVotes ψ T (ω h),
    fun ω => isShift_inputAtAddress_key _ _, ?_⟩
  -- On these inputs the function computes that sum.
  refine (main.congr (fun _ => rfl) fun p => funext fun a => ?_).mono le_rfl (le_of_eq (by ring))
  rw [sumOfMajorities_inputAtAddress, Finset.sum_apply]
  refine sum_congr rfl fun h _ => congrArg majority (funext fun j => ?_)
  simp only [maskedVotes]
  rw [add_assoc]
end

end NoisyParity
