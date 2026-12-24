import PlantedClique.Security.Tame
import PlantedClique.Signs.OperatorNorm

/-!
# Noise and signals are tame (Step 2 in the proof of Lemma 11.5)

A random matrix turns any product of hidden sets into noise, and a random permutation turns it into the secret set of a
signal. Noise of dimension `d` has length about √d, but its norm as a readout is only about the fourth root of `d`,
because the indicator of the product already has that length.
-/

noncomputable section

namespace PlantedClique

open CliqueToHypergraph Finset Function Matrix

variable {I J E : Type} [Fintype I] [Fintype J] [Fintype E] {j t K N : ℕ} {Λ : ℝ}

/-- A normalized sum of columns of noise is noise that is made of more signs. -/
theorem noise_map_sum (T : Finset J) (K : ℕ) :
    ((noise K (I × J)).map fun G i => ∑ x ∈ T, (√(#T))⁻¹ * G (i, x)) = noise (#T * K) I := by
  let e : Fin (#T * K) ≃ T × Fin K := Fintype.equivOfCardEq (by simp)
  have distinct : Injective fun q : I × Fin (#T * K) => ((q.1, (e q.2).1.1), (e q.2).2) := fun q q' same => by
    simp only [Prod.mk.injEq] at same
    exact Prod.ext same.1.1 (e.injective (Prod.ext (Subtype.ext same.1.2) same.2))
  rw [noise, noise, ← signs_zero, ← signs_zero, ← signs_map_comp (fun _ => 0) distinct, Law.map_map, Law.map_map]
  refine Law.map_congr _ fun y => funext fun i => ?_
  simp only [rowSum, e.sum_comp fun q => sgn (y ((i, q.1), q.2)), Fintype.sum_prod_type, Fintype.card_fin,
    sum_coe_sort T fun x => ∑ r, sgn (y ((i, x), r))]
  rw [← mul_sum, ← sum_div, Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg _)]
  ring

namespace Params

variable (L : Params)

/-- By Lemma 13.5, a matrix of noise with at most `N` rows and columns rarely has a norm above ν √N. -/
theorem pr_noise_opNorm_gt {μ : Law (I × J → ℝ)} {v : ℝ} (h : Around μ 0 v) (hv : v ≤ 2 ^ 2)
    (rows : Fintype.card I ≤ N) (columns : Fintype.card J ≤ N) :
    (μ.pr fun G => L.ν * √N < (mat G).opNorm) ≤ L.tiny := by
  have tail := (h.mono hv).pr_opNorm_gt_le (t := L.ν / 2) two_pos (by linarith [L.ν_large]) rows columns
  rw [show mat (0 : I × J → ℝ) = 0 from rfl, opNorm_zero, zero_add, div_mul_cancel₀ _ two_ne_zero] at tail
  grw [tail, ← le_of_abs_le L.abs_exp_le_tiny, Real.exp_le_exp]
  linarith [sq_nonneg (L.ν : ℝ)]

/-- Noise of dimension `n ^ t` is tame, with norm `n ^ (t / 4)`. Draw a square matrix of noise, and add up the columns
that belong to a product of `t` hidden sets. -/
theorem tame_noise (divides : L.s₀ ^ t ∣ K) : L.Tame (t + 1) (√(√L.n) ^ t) (noise K (L.Dim t)) := by
  obtain ⟨K, rfl⟩ := divides
  let columnSum (G : L.Dim t × (Fin t → Fin L.n) → ℝ) (S i) := ∑ x ∈ L.box t S, (√(L.s₀ ^ t : ℕ))⁻¹ * G (i, x)
  -- The matrix nearly always has a norm of about √(n ^ t), and we divide it by √(s₀ ^ t).
  have readout (G) (short : (mat G).opNorm ≤ L.ν * √(L.n ^ t : ℕ)) : L.Readout (t + 1) (√(√L.n) ^ t) (columnSum G) := by
    refine .spare ⟨(√(L.s₀ ^ t : ℕ))⁻¹ • mat G, ?_, fun _ _ => rfl⟩ 1 le_rfl
    grw [opNorm_real_smul, abs_of_pos (by positivity), inv_mul_le_iff₀ (by positivity), short, L.sqrt_dim_le t]
    exact le_of_eq (by ring)
  refine .of_readouts ((noise K _).map columnSum) ?_ fun S => ?_
  · calc _ ≤ (noise K _).pr fun G => L.ν * √(L.n ^ t : ℕ) < (mat G).opNorm :=
          (noise K _).pr_mono fun G fails => not_le.1 (mt (readout G) fails)
      _ ≤ L.tiny := L.pr_noise_opNorm_gt around_noise (by norm_num) (by simp) (by simp)
      _ ≤ _ := le_mul_of_one_le_left L.tiny_pos.le (by simp)
  · simp only [Law.map_map, columnSum, ← L.card_box t S, noise_map_sum]

/-- This applies to the noise that the parties use, which is made of `K` or `K'` signs. -/
theorem tame_noise_of_power (ht : t ≤ L.R + 1) (e : ℕ) (power : K = L.m ^ (e + 2)) :
    L.Tame (t + 1) (√(√L.n) ^ t) (noise K (L.Dim t)) :=
  L.tame_noise <|
    calc L.s₀ ^ t ∣ L.n ^ t := pow_dvd_pow_of_dvd L.s₀_dvd_n t
      _ ∣ L.m ^ 2 := L.n_pow_R_add_one ▸ pow_dvd_pow _ ht
      _ ∣ K := power ▸ pow_dvd_pow _ (Nat.le_add_left 2 e)

/-- The indicator of a secret set is tame: it is a product of `p` hidden sets, with its points shuffled. -/
theorem tame_secretSet : L.Tame L.p 1 (law fun (π : Equiv.Perm (Fin L.m)) i => if (π i).val < L.s then 1 else 0) := by
  classical
  let tuple : Fin L.m ≃ (Fin L.p → Fin L.n) := Fintype.equivOfCardEq (by simp [m])
  let shuffled (π : Equiv.Perm (Fin L.m)) (S i) : ℝ := if tuple (π i) ∈ L.box L.p S then 1 else 0
  have indicator : L.Readout L.p 1 fun S x => if x ∈ L.box L.p S then 1 else 0 :=
    ⟨1, opNorm_one_le.trans (by simpa using one_le_pow₀ L.one_le_ν), by simp [Matrix.one_apply]⟩
  have always : ((law shuffled).pr fun g => ¬ L.Readout L.p 1 g) = 0 :=
    (unif _).pr_eq_zero fun π : Equiv.Perm (Fin L.m) => not_not.2 (indicator.select (π.trans tuple).injective)
  refine .of_readouts (law shuffled) (always.trans_le (by positivity)) fun S => ?_
  -- The product has `s` points. So some permutation τ puts the first `s` points there, and τ π is as uniform as π.
  obtain ⟨τ, moves⟩ := Equiv.Perm.exists_map_finset_eq (secretSet L.s (.refl _))
    ((L.box L.p S).map tuple.symm.toEmbedding) (by rw [card_secretSet, card_map, card_box, min_eq_right L.s_le_m, s])
  have inside (i : Fin L.m) : tuple (τ i) ∈ L.box L.p S ↔ i.val < L.s := by simpa using congrArg (τ i ∈ ·) moves.symm
  rw [law_map, ← law_comp (law_mul_left τ) (shuffled · S)]
  simp only [shuffled, Equiv.Perm.mul_apply, inside]

/-- A signal is tame. Given its signs, each of its entries is a product of entries of two secret sets. -/
theorem tame_signal {v : ℕ} (H : Pattern v) : L.Tame ((v + 1) * (L.p + 1)) 1 ((H.signal L.m L.s).map uncurry) := by
  -- The cell (a, b) of the edge (u, w) takes the entry `a` of the node `u` and the entry `b` of the node `w`.
  let pick (q : H.edges × L.Cell) (u : Fin (v + 1)) : Option (Fin L.m) :=
    if u = q.1.1.1 then some q.2.1 else if u = q.1.1.2 then some q.2.2 else none
  have distinct : Injective pick := by
    rintro ⟨⟨⟨u, w⟩, edge⟩, a, b⟩ ⟨⟨⟨u', w'⟩, edge'⟩, a', b'⟩ same
    have increasing := And.intro (H.increasing _ edge) (H.increasing _ edge')
    have first := And.intro (congrFun same u) (congrFun same w)
    have second := And.intro (congrFun same u') (congrFun same w')
    grind
  have sets := Tame.monomials (fun _ => L.tame_secretSet) distinct
  rw [← law_pi_eq_pi, Fintype.card_fin] at sets
  -- Fix the signs σ, and multiply each of these products by its two signs.
  rw [Pattern.signal, law_map, law_prod', ← one_mul (1 : ℝ)]
  refine .mix _ fun σ => ?_
  have signed := sets.scale (w := fun q => legSign H.ends σ (q.1, false) q.2.1 * legSign H.ends σ (q.1, true) q.2.2)
    zero_le_one (by simp [abs_mul])
  simp only [law_map] at signed
  refine signed.congr (law_congr fun π => funext fun q => ?_)
  have apart := (H.increasing _ q.1.2).ne
  rw [Fintype.prod_eq_mul _ _ apart fun u other => by simp [pick, other]]
  simp only [uncurry, Pattern.signalOf, pick, apart.symm, ite_true, ite_false, Option.elim, ite_zero_mul_ite_zero]
  simp

/-- Independent tame vectors are jointly tame. Scale them to the norm 1, take the products that have a single factor,
and scale back. -/
theorem Tame.pi {L : Params} {μ : E → Law (I → ℝ)} (pos : 0 < Λ) (h : ∀ e, L.Tame j Λ (μ e)) :
    L.Tame (Fintype.card E * (j + 1)) Λ ((Law.pi μ).map uncurry) := by
  classical
  have unit (e : E) := (h e).scale (w := fun _ => Λ⁻¹) (inv_pos.2 pos).le fun _ => (abs_of_pos (inv_pos.2 pos)).le
  rw [inv_mul_cancel₀ pos.ne'] at unit
  have entries := Tame.monomials unit (pick := fun (q : E × I) e => if e = q.1 then some q.2 else none)
    fun q q' same => by have := congrFun same q.1; grind
  refine ((entries.scale (w := fun _ => Λ) pos.le fun _ => (abs_of_pos pos).le).mono le_rfl (mul_one Λ).le).congr ?_
  rw [Law.pi_map μ fun _ x i => Λ⁻¹ * x i, Law.map_map, Law.map_map]
  refine Law.map_congr _ fun x => funext fun q => ?_
  dsimp only
  rw [Fintype.prod_eq_single q.1 fun e other => by simp [other]]
  simp [uncurry, pos.ne']

end Params

end PlantedClique
