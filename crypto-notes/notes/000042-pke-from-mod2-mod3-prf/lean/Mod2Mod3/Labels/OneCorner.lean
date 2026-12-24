import Mod2Mod3.Labels.Disclosure
import Mod2Mod3.Labels.SampleSize
import Mod2Mod3.Polarization.Main

/-! # One corner is enough

We never have the values on a whole cube, but every example is one corner of a cube. Decide at random which corner it is,
publish the cube, and keep back the corner and the value. Our bit records whether the value is zero. The key holder can
compute the pattern of the bits that all corners would give us, but she does not know which corner is ours. How uncertain
this leaves her depends on whether the directions are zero-sum (`entropy_gap`), and a code turns the difference into all or
nothing (`polarization`). The result is one bit of a label, which we call a `Disclosure`.

The cube has the a directions z, and b says which of the two labels we are making. We repeat the experiment at each position
of the code C. Each time we combine R cubes under a public mask, to make the values uniform (`Labels.Sample`). The function has
r terms, and B bounds all sizes.

The definitions below describe the experiment as the key holder sees it: first the cubes, and then our corners. That we can
run it from examples, without the key, is `OneCorner.law_make`. -/

noncomputable section
namespace Mod2Mod3
open Complexity Cryptography Finset

namespace OneCorner
variable {n a R B r : ℕ} {η : ℝ} (C : Code (Str a)) (z : Fin a → Str n) (b : F2)

/-! ## The experiment -/

variable (n R) in
/-- For each position of the code: the places of R cubes, a mask, and our corner. -/
abbrev Coins : Type := (C.Pos → Fin R → Str n) × (C.Pos → Mask R a) × (C.Pos → Str a)

variable (n R) in
/-- We publish the places, the masks, and the parity checks of our bits. -/
abbrev Public : Type := (C.Pos → Fin R → Str n) × (C.Pos → Mask R a) × (C.Check → F2)

/-- At each position, our bit is the entry of the pattern at our corner. -/
def ourBits (f : Str n → F3) (ω : Coins n R C) (p : C.Pos) : F2 := pattern b (cubeValues f z (ω.1 p) (ω.2.1 p)) (ω.2.2 p)

/-- The public string. -/
def pub (f : Str n → F3) (ω : Coins n R C) : Public n R C := (ω.1, ω.2.1, C.checks (ourBits C z b f ω))

/-- The bit of the label is the hash of our bits. -/
def secret (f : Str n → F3) (ω : Coins n R C) : F2 := C.hash (ourBits C z b f ω)

/-- The key holder computes the patterns and decodes. -/
def recover (f : Str n → F3) (w : Public n R C) : F2 :=
  C.decode (fun p => pattern b (cubeValues f z (w.1 p) (w.2.1 p)), w.2.2)

/-! ## All or nothing -/

/-- The probability that the cubes at some position do not show the answer. -/
def atypical (R : ℕ) (f : Str n → F3) : ℝ := (unif (C.Pos → Fin R → Str n)).pr fun x => ∃ p, ¬Typical f z (x p)

/-- This is rare if we take many cubes. -/
theorem atypical_le {f : Str n → F3} (sparse : Sparse r f) (r_pos : 0 < r) (R_pos : 0 < R) :
    atypical C z R f ≤ Fintype.card C.Pos * (r / R) := by
  refine Law.pr_exists_le_card_mul_const _ fun p => ?_
  have rare := pr_not_typical (z := z) sparse r_pos R_pos
  rwa [← law_apply (K := fun _ : C.Pos => Fin R → Str n) p, pr_law] at rare

/-- If the code reveals its hash for the ideal pattern, then the key holder recovers the secret. -/
theorem reveals {f : Str n → F3} (nonneg : 0 ≤ η) (h : C.Reveals (idealPattern a (answer f z) b) η) :
    ((unif (Coins n R C)).pr fun ω => recover C z b f (pub C z b f ω) ≠ secret C z b f ω) ≤ η + atypical C z R f := by
  rw [pr_unif_prod]
  exact Law.ex_le_add_pr _ nonneg (fun _ => Law.pr_le_one ..) fun x typical =>
    h _ (fun p μ => pattern b (cubeValues f z (x p) μ)) fun p => (not_exists_not.1 typical p).law_pattern b

/-- If the code hides its hash for the ideal pattern, then the secret is uniform given the public string. -/
theorem hides {f : Str n → F3} (nonneg : 0 ≤ η) (h : C.Hides (idealPattern a (answer f z) b) η) :
    Close (η + atypical C z R f) (law fun ω : Coins n R C => (pub C z b f ω, secret C z b f ω))
      (law fun ω : Coins n R C × F2 => (pub C z b f ω.1, ω.2)) := by
  rw [← law_equiv (Equiv.prodAssoc ..).symm fun ω : Coins n R C × F2 => (pub C z b f ω.1, ω.2), law_prod,
    law_prod (Ξ := C.Pos → Fin R → Str n)]
  refine Close.bind_of_bad _ nonneg fun x typical => ?_
  have close := h _ (fun p μ => pattern b (cubeValues f z (x p) μ)) fun p => (not_exists_not.1 typical p).law_pattern b
  exact close.map fun out => (((x, out.1) : Public n R C), out.2)

/-! ## No key is needed -/

/-- Our bits, from the masks and corners c and from R examples e for each position. -/
def bitsOfExamples (c : (C.Pos → Mask R a) × (C.Pos → Str a)) (e : C.Pos × Fin R → Str n × F3) (p : C.Pos) : F2 :=
  pattern b (masked (c.1 p) fun i => (e (p, i)).2) (c.2 p)

/-- The public string and the secret, from examples. We place each cube so that an example lies at our corner. -/
def make (c : (C.Pos → Mask R a) × (C.Pos → Str a)) (e : C.Pos × Fin R → Str n × F3) : Public n R C × F2 :=
  ((fun p i => (e (p, i)).1 + corner z (c.2 p), c.1, C.checks (bitsOfExamples C b c e)), C.hash (bitsOfExamples C b c e))

/-- **This is the same experiment.** The input of an example is uniform, so the place of its cube is uniform and independent of our
corner. And our bit depends only on the values at our corner, which are those of the examples. -/
theorem law_make (f : Str n → F3) :
    (law fun ω : _ × (C.Pos × Fin R → Str n) => make C z b ω.1 (examplesAt f ω.2)) =
      law fun ω : Coins n R C => (pub C z b f ω, secret C z b f ω) := by
  let place : ((C.Pos → Mask R a) × (C.Pos → Str a)) × (C.Pos × Fin R → Str n) ≃ Coins n R C :=
    { toFun ω := (fun p i => ω.2 (p, i) + corner z (ω.1.2 p), ω.1)
      invFun ω := (ω.2, fun q => ω.1 q.1 q.2 + corner z (ω.2.2 q.1))
      left_inv _ := by simp only [LinearBits.add_add_cancel_right]
      right_inv _ := by simp only [LinearBits.add_add_cancel_right] }
  rw [← law_equiv place]
  refine law_congr fun ω => ?_
  have same : bitsOfExamples C b ω.1 (examplesAt f ω.2) = ourBits C z b f (place ω) := funext fun p => by
    simp only [ourBits, place, Equiv.coe_fn_mk, pattern_cubeValues, LinearBits.add_add_cancel_right, bitsOfExamples, examplesAt]
  rw [make, same]
  rfl

/-! ## The costs -/

/-- The experiment takes polynomially many examples and gates. -/
theorem fromExamples {K : Type} (F : K → Str n → F3) (small : C.Small B) (two : 2 ≤ B) (short : n ≤ B) (cubes : R ≤ B)
    (corners : Fintype.card (Str a) ≤ B) :
    FromExamples F (fun k (ω : Coins n R C) => (pub C z b (F k) ω, secret C z b (F k) ω)) (B ^ 17) := by
  have positions := small.card_pos
  refine ⟨C.Pos × Fin R, _, inferInstance, inferInstance, inferInstance, make C z b, ?_, fun c => ?_,
    fun k => law_make C z b (F k)⟩
  · rw [Fintype.card_prod, Fintype.card_fin]
    monomial_bound two
  have bits : HasCirc (bitsOfExamples (n := n) C b c) _ := .pi_const fun p =>
    hasCirc_pattern (s := 0) (IsProj.const (c.1 p)) (y := fun (e : C.Pos × Fin R → Str n × F3) i => (e (p, i)).2)
      (fun i => IsProj.hasCirc (by fun_prop)) two cubes corners b (c.2 p)
  have places : IsShift fun (e : C.Pos × Fin R → Str n × F3) p i => (e (p, i)).1 + corner z (c.2 p) := by fun_prop
  refine ((places.hasCirc.prodMk (((IsProj.const c.1).hasCirc (s := 0)).prodMk (small.checks.comp bits))).prodMk
    (small.hash.comp bits)).mono ?_
  simp only [len_fun, len_F2, Fintype.card_fin]
  monomial_bound two

/-- The public string has polynomial length. -/
theorem len_public (small : C.Small B) (two : 2 ≤ B) (short : n ≤ B) (cubes : R ≤ B) (corners : Fintype.card (Str a) ≤ B) :
    len (Public n R C) ≤ B ^ 17 := by
  have positions := small.card_pos
  have checks := small.card_check
  simp only [len_prod, len_fun, len_F2, len_F3, Fintype.card_fin]
  generalize Fintype.card (Str a) = J at *
  monomial_bound two

/-- Recovery takes polynomially many evaluations of the function. -/
theorem cheap {W : Type} [Bits W] {E : W × Str n → F3} {S : ℕ} (size : HasCirc E S) (small : C.Small B) (two : 2 ≤ B)
    (short : n ≤ B) (cubes : R ≤ B) (corners : Fintype.card (Str a) ≤ B) :
    HasCirc (fun w : W × Public n R C => recover C z b (fun x => E (w.1, x)) w.2) (B ^ 17 * (S + 1)) := by
  have positions := small.card_pos
  have value (p u i) : HasCirc (fun w : W × Public n R C => E (w.1, w.2.1 p i + corner z u)) (S + n) :=
    (size.comp ((IsProj.id.fst.hasCirc (s := 0)).prodMk
      ((IsProj.isShift (f := fun w : W × Public n R C => w.2.1 p i) (by fun_prop)).add_const _).hasCirc)).mono (by simp)
  have patterns : HasCirc (fun (w : W × Public n R C) p =>
      pattern b (cubeValues (fun x => E (w.1, x)) z (w.2.1 p) (w.2.2.1 p))) _ :=
    .pi_const fun p => .pi_const fun u => (hasCirc_pattern (μ := fun w : W × Public n R C => w.2.2.1 p) (by fun_prop)
      (value p u) two cubes corners b u).congr fun w => pattern_cubeValues b _ _ u
  refine (small.decode.comp (patterns.prodMk (t := 0) IsProj.id.snd.snd.snd.hasCirc)).mono ?_
  generalize Fintype.card (Str a) = J at *
  monomial_bound two

end OneCorner

/-! ## One bit of a label -/

/-- **Encrypting an answer that we don't know.** For sparse functions, and for any directions z, the statement that the
answer for z is b has a disclosure with error 2/T. Its costs are polynomial in T, where T must exceed 18^J for a cube with
J corners. -/
theorem one_corner_is_enough : ∃ c, ∀ {K : Type} {n a r T : ℕ} (F : K → Str n → F3) (z : Fin a → Str n) (b : F2),
    (∀ k, Sparse r (F k)) → 0 < r → 0 < a → n ≤ T → r ≤ T → 18 ^ 2 ^ a ≤ T →
    Nonempty (Disclosure F (fun k => answer (F k) z = b) (T ^ c) (2 / T)) := by
  obtain ⟨c, code⟩ := polarization
  refine ⟨(c + 2) * 17, fun {K n a r T} F z b sparse r_pos a_pos short few large => ?_⟩
  have corners : 2 ^ a ≤ T := (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by decide) _)).trans large
  have two : 2 ≤ T := (Nat.le_self_pow a_pos.ne' 2).trans corners
  have pos : (0 : ℝ) < T := Nat.cast_pos.2 (by omega)
  replace corners : Fintype.card (Str a) ≤ T := by simpa using corners
  -- The gap is at least 1/T, so some code reveals its hash if the answer is b, and hides it otherwise.
  obtain ⟨C, small, hides, reveals⟩ := code (idealPattern a (b + 1) b) (idealPattern a b b) T two corners
    ((one_div_le_one_div_of_le (by positivity) (by exact_mod_cast large)).trans (entropy_gap a_pos b))
  -- With T^(c + 2) cubes at each position, all positions are typical except with probability 1/T.
  have more : T ≤ T ^ (c + 2) := Nat.le_self_pow (by omega) T
  have rare (k) : 1 / (T : ℝ) + OneCorner.atypical C z (T ^ (c + 2)) (F k) ≤ 2 / T := by
    grw [OneCorner.atypical_le C z (sparse k) r_pos (by omega), small.card_pos, few]
    exact le_of_eq (by push_cast; field)
  have le : T ^ c ≤ T ^ (c + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  replace small : C.Small (T ^ (c + 2)) := ⟨small.card_pos.trans le, small.card_check.trans le, small.checks.mono le,
    small.hash.mono le, small.decode.mono le⟩
  rw [pow_mul]
  generalize T ^ (c + 2) = B at *
  replace two := two.trans more
  replace short := short.trans more
  replace corners := corners.trans more
  exact ⟨{
    Coins := OneCorner.Coins n B C
    Public := OneCorner.Public n B C
    pub k := OneCorner.pub C z b (F k)
    secret k := OneCorner.secret C z b (F k)
    recover := OneCorner.recover C z b
    reveals k yes := (OneCorner.reveals C z b (by positivity) (by rwa [yes])).trans (rare k)
    hides k no := (OneCorner.hides C z b (by positivity) (by rwa [← F2.add_one_eq_of_ne no])).mono (rare k)
    fromExamples := OneCorner.fromExamples C z b F small two short le_rfl corners
    short := OneCorner.len_public C small two short le_rfl corners
    cheap size := OneCorner.cheap C z b size small two short le_rfl corners }⟩

end Mod2Mod3
