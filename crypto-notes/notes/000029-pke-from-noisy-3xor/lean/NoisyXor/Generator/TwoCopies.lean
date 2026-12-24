import NoisyXor.Generator.Given
import NoisyXor.Levels
import Shared.Cryptography.ExtraGates.NextBit
import Shared.Cryptography.Spaces
import Shared.Probability.Fourier.Bias
import Shared.Probability.Part

/-! # The constant in the advantage does not matter

Section 6 needs a noisy local generator with the advantage `1 / (e log n)`, for a large constant `e`. The sum of two
independent copies of a generator is again a noisy local generator, and its advantage is about the square of the old one.
So any advantage `O(1 / log n)` will do. The paper does without this step, and names `e` in Theorem 5.7. -/

noncomputable section
namespace NoisyXor
open Complexity Cryptography Filter

variable {G : GateSet} {X Y I J : Type} {k s t d M : ℕ} {μ ε : ℝ}

/-! ## Two copies square the advantage -/

/-- An attacker who cannot tell two laws apart cannot guess a uniform bit that chooses between them. -/
theorem uncorrelated_of_indist [Bits X] {real ideal : Law X} (h : real ≈[G; s, ε] ideal) :
    UncorrelatedWith G s ε (joint (unif F2) fun b => if b = 0 then real else ideal) Prod.snd Prod.fst := fun C hC => by
  have close := abs_le.1 (h.abs_ex_bitSign_sub_le hC)
  simp only [joint, Law.ex_bind, Law.ex_map, ex_unif_F2, bitSign_add, Law.ex_mul_const, bitSign_zero, bitSign_one,
    ite_true, ite_eq_right (one_ne_zero (α := F2))]
  exact abs_le.2 ⟨by linarith [close.1], by linarith [close.2]⟩

/-- Let `f` combine two samples so that the result is perfect as soon as one of them is ideal. A test for the result then
guesses the sum of the two bits that say which samples are ideal, and the XOR lemma applies. -/
theorem indist_of_combiner [Bits X] [Bits Y] {real ideal : Law X} {perfect : Law Y} {f : X × X → Y}
    (h : real ≈[G; M ^ 2 * (s + t + 1) + (M ^ 2 + 2) ^ 3, ε] ideal) (hM : 0 < M) (circ : HasCirc f t)
    (first : (ideal.prod real).map f = perfect) (second : (real.prod ideal).map f = perfect)
    (both : (ideal.prod ideal).map f = perfect) :
    (real.prod real).map f ≈[G; s, 2 * (ε * ε + 1 / M)] perfect := fun D hD => by
  have hard := uncorrelated_of_indist h
  have smaller := Nat.le_mul_of_pos_left (s + t + 1) (Nat.pow_pos (n := 2) hM)
  have sum := abs_le.1 (hard.xor_pair hM (hard.mono (by omega) le_rfl) (fun x => D (f x)) (hD.comp circ.with))
  have accepts (μ ν : Law X) :
      (μ.ex fun x => ν.ex fun y => bitSign (D (f (x, y)))) = 1 - 2 * ((μ.prod ν).map f).pr (D · = 1) := by
    change (((μ.prod ν).map f).ex fun y => bitSign (D y)) = _
    simp only [bitSign_zmod, Law.ex_ite]
    ring
  simp only [joint, Law.ex_prod, Law.ex_bind, Law.ex_map, ex_unif_F2, bitSign_add, Law.ex_mul_const, Law.ex_div_const,
    Law.ex_add, bitSign_zero, bitSign_one, ite_true, ite_eq_right (one_ne_zero (α := F2)), accepts, first, second, both] at sum
  exact abs_le.2 ⟨by linarith [sum.1], by linarith [sum.2]⟩

/-! ## The sum of two noisy local maps -/

/-- The law of the sum of two independent samples. -/
def sumOf [Add Y] (p q : Law Y) : Law Y := p.bind fun x => q.map (x + ·)

theorem sumOf_unif [AddGroup Y] [Finite Y] (p : Law Y) : sumOf p (unif Y) = unif Y :=
  (p.bind_congr fun x => law_add_left x).trans (p.bind_const _)

theorem unif_sumOf [AddGroup Y] [Finite Y] (p : Law Y) : sumOf (unif Y) p = unif Y :=
  (Law.bind_comm (unif Y) p fun x y => .pure (x + y)).trans ((p.bind_congr fun y => law_add_right y).trans (p.bind_const _))

/-- One output of a local map. -/
abbrev Output (k : ℕ) (X : Type) : Type := (Fin k → X) × (Str k → F2)

/-- The sum of two outputs, whose keys lie side by side in a key with the positions `Y`. -/
def addOutputs (place : X ⊕ X → Y) (o : Output k X × Output k X) : Output (k + k) Y :=
  (Fin.addCases (fun j => place (.inl (o.1.1 j))) fun j => place (.inr (o.2.1 j)),
    fun z => (o.1.2 fun j => z (j.castAdd k)) + o.2.2 fun j => z (j.natAdd k))

theorem sumOf_noisyOutputs [Finite X] [Finite Y] [Finite I] (h0 : 0 ≤ μ) (h1 : μ ≤ 1) (place : X ⊕ X ↪ Y)
    (f g : LocalMap k X I) : sumOf (noisyOutputs μ f) (noisyOutputs μ g) =
      noisyOutputs (2 * μ * (1 - μ)) fun i => addOutputs place (f i, g i) := by
  have bits (a b : F2) : sumOf ((bernoulliBit μ).map (a + ·)) ((bernoulliBit μ).map (b + ·)) =
      (bernoulliBit (2 * μ * (1 - μ))).map (a + b + ·) := by
    rw [show 2 * μ * (1 - μ) = μ * (1 - μ) + (1 - μ) * μ by ring, bernoulliBit_add h0 h1 h0 h1]
    exact (bernoulliBit μ).bind_congr fun e => (bernoulliBit μ).map_congr fun e' =>
      show a + e + (b + e') = a + b + (e' + e) by ring
  have strings (p q : I → Law F2) : (Law.pi fun i => sumOf (p i) (q i)) = sumOf (Law.pi p) (Law.pi q) :=
    (Law.pi_bind p fun i x => (q i).map (x + ·)).trans (Law.bind_congr _ fun x => Law.pi_map q fun i => (x i + ·))
  have keys : (law fun x : Y → F2 => (fun a => x (place (.inl a)), fun a => x (place (.inr a)))) =
      (unif (X → F2)).prod (unif (X → F2)) := by
    rw [unif_prod_unif]
    exact (law_comp (law_restrict (Ω := F2) place.injective) (Equiv.sumArrowEquivProdArrow X X F2)).trans
      (law_bijective (Equiv.bijective _))
  let outputs (f : LocalMap k X I) (x : X → F2) := Law.pi fun i => (bernoulliBit μ).map ((f i).2 (x ∘ (f i).1) + ·)
  calc _ = ((unif (X → F2)).prod (unif (X → F2))).bind fun x => sumOf (outputs f x.1) (outputs g x.2) :=
        (unif (X → F2)).bind_congr fun x => Law.bind_comm (outputs f x) (unif (X → F2)) fun y x' => (outputs g x').map (y + ·)
    _ = _ := by
      rw [← keys, law_bind]
      simp only [outputs, ← strings, bits, noisyOutputs, withNoise, addOutputs, Function.comp_def, Fin.addCases_left,
        Fin.addCases_right]

namespace LooksUniformGiven
variable [Bits X] [Fintype X] [Fintype I] {F : Law (LocalMap k X I)}

theorem fewer_outputs [Fintype J] (secure : LooksUniformGiven G s ε F (noisyOutputs μ)) (pick : J ↪ I) :
    LooksUniformGiven G s ε (F.map fun f j => f (pick j)) (noisyOutputs μ) := by
  have dropped := (secure.map (by fun_prop) (law_restrict pick.injective)).congr
    (out' := fun f : LocalMap k X I => noisyOutputs μ fun j => f (pick j)) fun f => (unif (X → F2)).bind_congr fun x =>
      (Law.pi_map_comp (fun i => withNoise μ (f i).2 (x ∘ (f i).1)) pick.injective).symm
  exact IndistWith.map_proj dropped (f := fun p => (fun j => p.1 (pick j), p.2)) (by fun_prop)

theorem two_copies [Faithful X] [Bits Y] [Finite Y] (h0 : 0 ≤ μ) (h1 : μ ≤ 1) (place : X ⊕ X ↪ Y) (hM : 0 < M)
    (cost : Fintype.card I * (tableSize (Output k X × Output k X) (Output (k + k) Y) + 1) ≤ t)
    (secure : LooksUniformGiven G (M ^ 2 * (s + t + 1) + (M ^ 2 + 2) ^ 3) ε F (noisyOutputs μ)) :
    ∃ F' : Law (LocalMap (k + k) Y I), LooksUniformGiven G s (2 * (ε * ε + 1 / M)) F' (noisyOutputs (2 * μ * (1 - μ))) := by
  let Copy := LocalMap k X I × (I → F2)
  let add (p : Copy × Copy) := (fun i => addOutputs place (p.1.1 i, p.2.1 i), p.1.2 + p.2.2)
  have maps : HasCirc (fun p => (add p).1) (Fintype.card I * tableSize (Output k X × Output k X) (Output (k + k) Y)) :=
    .pi_const fun i => (HasCirc.table (addOutputs place)).comp_proj (f := fun p : Copy × Copy => (p.1.1 i, p.2.1 i))
      (by simp only [Copy]; fun_prop)
  have outputs := (IsProj.hasCirc (s := 0) (IsProj.id (α := Copy × Copy)).fst.snd).add
    (IsProj.hasCirc (s := 0) (IsProj.id (α := Copy × Copy)).snd.snd)
  have circ : HasCirc add t := (maps.prodMk outputs).mono (le_trans (by simp [len_fun, mul_add]) cost)
  have added (out out' : LocalMap k X I → Law (I → F2)) : ((joint F out).prod (joint F out')).map add =
      (F.prod F).bind fun f => (sumOf (out f.1) (out' f.2)).map (fun i => addOutputs place (f.1 i, f.2 i), ·) :=
    F.bind_congr fun f => Law.bind_comm (out f) F fun y g => (out' g).map fun y' => add ((f, y), g, y')
  have sum := indist_of_combiner (real := joint F (noisyOutputs μ)) (ideal := joint F fun _ => unif _) secure hM circ
    (by rw [added, added]; simp only [unif_sumOf]) (by rw [added, added]; simp only [sumOf_unif]) rfl
  simp only [added, sumOf_unif, sumOf_noisyOutputs h0 h1 place] at sum
  exact ⟨(F.prod F).map fun f i => addOutputs place (f.1 i, f.2 i), sum⟩

end LooksUniformGiven

/-! ## The numbers -/

/-- `NoisyGenerator` with the larger advantage `2 / log n`. -/
def WeakGenerator (G : GateSet) (k : ℕ) (μ : ℝ) (d v L : ℕ) : Prop :=
  ∃ F : Law (LocalMap k (Fin (2 ^ v)) (Fin (stretch d v))), LooksUniformGiven G (2 ^ L) (2 / v) F (noisyOutputs μ)

theorem cost_of_adding {u : ℕ} (large : 2 ^ (k + k) + 2 * k ≤ u) : Fintype.card (Fin (stretch d (u + 1))) *
    (tableSize (Output k (Fin (2 ^ u)) × Output k (Fin (2 ^ u))) (Output (k + k) (Fin (2 ^ (u + 1)))) + 1) ≤
      2 ^ (4 * (k * u) + 11 * u) := by
  have := two_pow_le (k.le_add_right k)
  have := k.two_pow_pos
  have length (k v : ℕ) : len (Output k (Fin (2 ^ v))) = k * v + 2 ^ k := by simp [len_prod, len_fun, len_positions]
  refine (mul_le_two_pow ((Fintype.card_fin _).trans_le (stretch_le _ _)) (add_le_two_pow (b := 0)
    (tableSize_le (a := 2 * (k * u) + 2 * u) ?_ ?_) le_rfl)).trans (two_pow_le (by omega))
  · rw [len_prod, length]
    omega
  · rw [length]
    linarith

theorem generator_of_weak (hd : 0 < d) (h0 : 0 ≤ μ) (h1 : μ ≤ 1) {e : ℕ} (he : 0 < e) :
    Gives (WeakGenerator G k μ d) (NoisyGenerator G (k + k) (2 * μ * (1 - μ)) (2 * d) e) := by
  refine ⟨4 * k + 36, by omega, ?_⟩
  filter_upwards [eventually_gt_atTop (2 ^ (k + k) + 2 * k), eventually_gt_atTop (20 * e), eventually_ge_atTop (2 * (2 * d))]
    with v long large larger L _ weak
  obtain ⟨u, rfl⟩ : ∃ u, v = u + 1 := ⟨v - 1, by omega⟩
  have pos : 0 < u := by omega
  obtain ⟨F, secure⟩ := weak u (Nat.div_le_of_le_mul (by nlinarith)) (L + 4 * (k * u) + 36 * u)
    (by nlinarith [Nat.zero_le (k * L)])
  obtain ⟨pick⟩ : Nonempty (Fin (stretch (2 * d) (u + 1)) ↪ Fin (stretch d u)) :=
    Function.Embedding.nonempty_of_card_le (by simpa using stretch_add_le hd (κ := 1) (by omega))
  obtain ⟨place⟩ : Nonempty (Fin (2 ^ u) ⊕ Fin (2 ^ u) ↪ Fin (2 ^ (u + 1))) :=
    Function.Embedding.nonempty_of_card_le (by simp; omega)
  have samples : (u ^ 2) ^ 2 ≤ 2 ^ (4 * u) :=
    (Nat.pow_le_pow_left (Nat.pow_le_pow_left Nat.lt_two_pow_self.le 2) 2).trans_eq (by ring)
  refine (LooksUniformGiven.two_copies (s := 2 ^ L) h0 h1 place (Nat.pow_pos (n := 2) pos)
    (cost_of_adding (Nat.le_of_lt_succ long)) ((secure.fewer_outputs pick).mono ?size le_rfl)).imp
    fun _ sum => sum.mono le_rfl ?advantage
  case size =>
    exact (add_le_two_pow (mul_le_two_pow samples (add_le_two_pow (b := 0) (add_le_two_pow le_rfl le_rfl) le_rfl))
      ((Nat.pow_le_pow_left (add_le_two_pow (b := 1) samples le_rfl) 3).trans (pow_mul ..).ge)).trans (two_pow_le (by omega))
  case advantage =>
    calc _ = (10 / u ^ 2 : ℝ) := by push_cast; field_simp; norm_num
      _ ≤ _ := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        exact_mod_cast show 10 * (e * (u + 1)) ≤ 1 * u ^ 2 by nlinarith

end NoisyXor
