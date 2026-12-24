import DecodingToLWE.Preliminaries.Reductions.SeveralProblems

/-! # From bits to residues (Lemma 7.5)

The value of a sum modulo 2 does not determine its value modulo 4. The missing bit is a carry, which depends on the secret.
The reduction need not compute it. In hybrid `j`, the digits from `j` upwards are uniform, and these absorb every carry that
reaches them. So hybrid `j + 1` depends on the vector `y j` only modulo 2, and if those bits are replaced by uniform ones, it
becomes hybrid `j`. -/

noncomputable section
namespace DecodingToLWE
open Classical Matrix
local prefix:max "#" => Fintype.card

namespace Carries
variable {J : ℕ} {n C : Type} [Fintype n]

/-- If there is a digit at all, then taking the lowest one is a ring homomorphism. -/
theorem low_eq (p : Fin J) : ∃ φ : ZMod (2 ^ J) →+* ZMod 2, ∀ x, (x.val : ZMod 2) = φ x :=
  ⟨ZMod.castHom (dvd_pow_self 2 p.pos.ne') _, ZMod.natCast_val⟩

theorem map_bit {q : ℕ} (φ : ZMod q →+* ZMod 2) (b : ZMod 2) : φ (bit q b) = b := by
  rw [bit, map_natCast, ZMod.natCast_zmod_val]

/-- **Uniform higher digits absorb the carry**: after twice a uniform vector is added, only the lowest digit of `w` matters. -/
theorem ex_carry (w : n → ZMod (2 ^ J)) (F : (n → ZMod (2 ^ J)) → ℝ) :
    ((unif (n → ZMod (2 ^ J))).ex fun u => F fun i => bit _ ((w i).val : ZMod 2) + 2 * u i) =
      (unif (n → ZMod (2 ^ J))).ex fun u => F fun i => w i + 2 * u i := by
  rw [← ex_add_unif (fun i => (((w i).val / 2 : ℕ) : ZMod (2 ^ J)))]
  refine ex_congr fun u => congrArg F (funext fun i => ?_)
  have := congrArg (Nat.cast : ℕ → ZMod (2 ^ J)) (Nat.mod_add_div (w i).val 2)
  rw [ZMod.natCast_zmod_val, Nat.cast_add, Nat.cast_mul] at this
  rw [bit, ZMod.val_natCast, Pi.add_apply, mul_add, ← add_assoc]
  exact congrArg (· + _) this

/-- A uniform lowest digit under uniform higher digits gives a uniform vector. -/
theorem ex_fill (p : Fin J) (F : (n → ZMod (2 ^ J)) → ℝ) :
    ((unif (n → ZMod 2)).ex fun b => (unif (n → ZMod (2 ^ J))).ex fun u => F fun i => bit _ (b i) + 2 * u i) =
      (unif _).ex F := by
  obtain ⟨φ, h⟩ := low_eq p
  rw [← ex_unif_onto (fun (w : n → ZMod (2 ^ J)) i => ((w i).val : ZMod 2)) (fun x y => funext fun i => by simp [h])
    fun b => ⟨fun i => bit _ (b i), funext fun i => (h _).trans (map_bit φ _)⟩]
  refine (ex_congr fun w => ex_carry w F).trans ((ex_comm _ _ _).trans ((ex_congr fun u => ?_).trans (ex_const _ _)))
  exact ex_unif_add (fun i => 2 * u i) F

/-- The first `j` of the vectors `v p`, with the weights `2 ^ p`, plus `u` with the weight `2 ^ j`. -/
def mix (j : ℕ) (v : Fin J → n → ZMod (2 ^ J)) (u : n → ZMod (2 ^ J)) : n → ZMod (2 ^ J) :=
  fun i => ∑ p : Fin J, (if p.val < j then 2 ^ p.val else 0) * v p i + 2 ^ j * u i

variable (𝒞 : Law C) (y : Fin J → C → Law (n → ZMod (2 ^ J)))

/-- Hybrid `j`, together with the side information. -/
def hybrid (j : ℕ) := joint 𝒞 fun x => do
  let v ← pi fun p => y p x
  let u ← unif _
  pure (mix j v u)

/-- The reduction for digit `j`. It puts its challenge in that digit, over real vectors and under uniform digits. -/
def step (j : Fin J) (z : C × (n → ZMod 2)) : Law (C × (n → ZMod (2 ^ J))) := do
  let v ← pi fun p => y p z.1
  let u ← unif (n → ZMod (2 ^ J))
  pure (z.1, mix j v fun i => bit _ (z.2 i) + 2 * u i)

theorem mix_succ (j : Fin J) (v : Fin J → n → ZMod (2 ^ J)) (w u : n → ZMod (2 ^ J)) :
    mix (j + 1) (fun p => if p = j then w else v p) u = mix j v fun i => w i + 2 * u i := funext fun i => by
  have : ∀ p : Fin J, (if p.val < j + 1 then (2 : ZMod (2 ^ J)) ^ p.val else 0) * (if p = j then w else v p) i =
      (if p.val < j then 2 ^ p.val else 0) * v p i + if p = j then 2 ^ j.val * w i else 0 := fun p => by
    by_cases h : p = j
    · simp [h]
    · have : p.val ≠ j := fun e => h (Fin.ext e)
      rw [ite_eq_right h, ite_eq_right h, add_zero, if_congr (show p.val < j + 1 ↔ p.val < j by omega) rfl rfl]
  simp only [mix, this, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  ring

/-- The first hybrid is uniform. -/
theorem hybrid_zero (κ : C → Law (n → ZMod (2 ^ J))) : hybrid 𝒞 y 0 = (given 𝒞 κ).random := ext_ex fun F => by
  have : ∀ v u : _, mix (J := J) (n := n) 0 v u = u := fun v u => funext fun i => by simp [mix]
  simp only [given, hybrid, joint, ex_bind, ex_pure, this, ex_const]

/-- The last hybrid is the weighted sum, because `2 ^ J` is zero. -/
theorem hybrid_top :
    hybrid 𝒞 y J = (given 𝒞 fun x => total fun p : Fin J => (2 ^ p.val • ·) <$> y p x).real := ext_ex fun F => by
  have top : (2 : ZMod (2 ^ J)) ^ J = 0 := by exact_mod_cast ZMod.natCast_self (2 ^ J)
  simp only [given, hybrid, joint, total, ex_bind, ex_pure, ex_map]
  refine ex_congr fun x => ?_
  rw [pi_map (fun p => y p x) fun p v => 2 ^ p.val • v, ex_map]
  refine ex_congr fun v => (ex_congr fun u => congrArg (fun z => F (x, z)) (funext fun i => ?_)).trans (ex_const _ _)
  simp [mix, top, Finset.sum_apply]

/-- The problem of telling `y j` modulo 2 from uniform bits. -/
abbrev digit (j : Fin J) := given 𝒞 fun x => (fun v i => ((v i).val : ZMod 2)) <$> y j x

/-- A real challenge gives hybrid `j + 1`, although it lacks the carries. -/
theorem step_real (j : Fin J) : (digit 𝒞 y j).real >>= step y j = hybrid 𝒞 y (j + 1) := ext_ex fun F => by
  simp only [given, hybrid, step, joint, ex_bind, ex_pure, ex_map]
  refine ex_congr fun x => Eq.symm ((ex_pi_again _ j _).trans (ex_congr fun w => ex_congr fun v => ?_))
  refine Eq.trans (ex_congr fun u => ?_) (ex_carry w fun z => F (x, mix j v z)).symm
  rw [← mix_succ]; congr; funext i; congr

/-- A uniform challenge gives hybrid `j`. -/
theorem step_random (j : Fin J) : (digit 𝒞 y j).random >>= step y j = hybrid 𝒞 y j := ext_ex fun F => by
  simp only [given, hybrid, step, joint, ex_bind, ex_pure]
  exact ex_congr fun x => (ex_comm _ _ _).trans (ex_congr fun v => ex_fill j fun z => F (x, mix j v z))

end Carries

open Carries in
/-- **Lemma 7.5.** If each vector `y p` is pseudorandom modulo 2 given `x`, then ∑ 2 ^ p · y p is pseudorandom modulo `2 ^ J`
given `x`. There is one reduction for each digit, and the advantages add up. -/
theorem carries (B : Prims) (J : ℕ) [Arith B (ZMod (2 ^ J))] (C n : Type) [Layout C] [Fintype n]
    (𝒞 : Law C) (y : Fin J → C → Law (n → ZMod (2 ^ J))) (c : ℕ) (hy : ∀ p, Prog B (y p) c) :
    ReducesFrom B (fun p : Fin J => ⟨(given 𝒞 fun x => (fun v i => ((v i).val : ZMod 2)) <$> y p x).adv⟩)
      (given 𝒞 fun x => total fun p : Fin J => (2 ^ p.val • ·) <$> y p x).adv
      (20 * (J + 1) ^ 2 * (c + #n + 1)) fun ε => ∑ p, ε p := by
  have lift : Fn B (fun b => bit (2 ^ J) b) 4 := (Fn.tableCell _).le (by simp)
  have efficient (j) : Prog B (step y j) (20 * (J + 1) ^ 2 * (c + #n + 1)) := by unfold step mix; wire [hy, lift]; cost
  have chain := ReducesFrom.hybrid (O := digit 𝒞 y) (H := hybrid 𝒞 y) efficient (step_real 𝒞 y) (step_random 𝒞 y)
  rwa [hybrid_top, hybrid_zero 𝒞 y fun x => total fun p : Fin J => (2 ^ p.val • ·) <$> y p x] at chain

end DecodingToLWE
