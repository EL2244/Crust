import ThreeXors.AnyPredicate.ToParities.ProjectingOneSample
import ThreeXors.ThreeObjects.InvertingToDistinguishing.CheckingCandidateKeys
import ThreeXors.ThreeObjects.InvertingToDistinguishing.ReadingKeysAndSamples
import ThreeXors.ThreeObjects.InvertingToDistinguishing.VotingForKeyBits

/-! # Noisy parities from samples of the predicate

Samples of the predicate are turned into noisy parities by rejection sampling. So a circuit that computes a list
containing the key from noisy parities gives one that does so from samples of the predicate, for every key that is
balanced on a given dense set of positions (`projSt`).

The main theorem does not need this file. -/

set_option synthInstance.maxSize 4096
noncomputable section
namespace NoisyPredicate
open Pke KeySearch Finset Classical
open AnyPredicate (Hyperedge)

/-- Each parity is the first accepted trial among 2^(j k) B samples. A trial is accepted with probability at least
2^(-j k), so the result is within 2^-B of a true noisy parity. -/
theorem projSt : ListsTransferToPredicate :=
  ⟨10, fun u k r j B M M' s τ T T' N L _ _ _ _ _ _ _ P e g ν H δ hP hH hu hk hM hG hB ⟨C, _, _, F, hF, hL⟩ => by
  -- All trials of a group are rejected with probability at most 2^-B.
  have pw : ∀ p : ℝ, 1 / 2 ^ (j * k) ≤ p → p ≤ 1 → (1 - p) ^ (2 ^ (j * k) * B) ≤ 1 / 2 ^ B := fun p l l1 => by
    rw [← one_div_pow]
    refine Prediction.miss_pow_le_half_pow l1 ?_
    rw [div_le_iff₀ (by positivity)] at l
    have b0 : (0 : ℝ) ≤ B := Nat.cast_nonneg B
    have := mul_le_mul_of_nonneg_left l b0
    push_cast
    linarith
  -- Divide the samples into M' groups of G.
  generalize 2 ^ (j * k) * B = G at hG pw
  obtain ⟨em⟩ : Nonempty (Fin M' × Fin G ↪ Fin M) := Function.Embedding.nonempty_of_card_le (by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]; exact hG)
  have rk : r + 1 ≤ k := by
    have := Fintype.card_le_of_injective e e.injective; rwa [Fintype.card_fin, Fintype.card_fin] at this
  let un : (Fin M' → Hyperedge u (r + 1) × F2) → View u (r + 1) M' := fun p => (fun i => (p i).1, fun i => (p i).2)
  have pun : IsProj fun p : Fin M' → Hyperedge u (r + 1) × F2 =>
      ((fun i => (p i).1, fun i => (p i).2) : View u (r + 1) M') := by fun_prop
  -- The new decoder takes the first accepted trial of each group, and runs the decoder F on these parities.
  refine ⟨C × (Fin M' × Fin G → T'), inferInstance, inferInstance,
    fun c w => F c.1 (un fun i => pj_first (fun _ => 0, 0) G fun b =>
    projectSample e g H (c.2 (i, b)) (w.1 (em (i, b))) (w.2 (em (i, b)))),
    fun c => ?_, fun x hx => ?_⟩
  -- The trials and the selection have polynomial size.
  · have c1 (i : Fin M') := HasCirc.pi_const (α := View u k M) (δ := fun _ : Fin G => F2 × Hyperedge u (r + 1) × F2)
      (f := fun w b => projectSample e g H (c.2 (i, b)) (w.1 (em (i, b))) (w.2 (em (i, b)))) fun b =>
        hasCirc_projectSample e g H (c.2 (i, b)) (a := fun w : View u k M => w.1 (em (i, b)))
          (y := fun w : View u k M => w.2 (em (i, b))) (by fun_prop) (by fun_prop)
    have c2 := HasCirc.pi_const (α := View u k M) (δ := fun _ : Fin M' => Hyperedge u (r + 1) × F2)
      (f := fun w i => pj_first (fun _ => 0, 0) G fun b =>
        projectSample e g H (c.2 (i, b)) (w.1 (em (i, b))) (w.2 (em (i, b)))) fun i =>
        (hasCirc_first_accepted _ G).comp (c1 i)
    have n1 : len (Hyperedge u (r + 1)) = (r + 1) * u := by simp
    rw [len_prod, len_F2, n1, Fintype.card_fin, Fintype.card_fin, ← Nat.mul_add, ← Nat.mul_assoc] at c2
    refine ((hF c.1).comp (pun.comp_circ c2)).mono (Nat.add_le_add_left ?_ s)
    have p0 := Nat.two_pow_pos τ
    have u2 : u + 2 ≤ 2 ^ (2 + τ) := absorb_factor 2 (c := 4) (by have := le_two_pow_of_le hu; omega)
    have a0 := mul_le_two_pow_add (Nat.pow_le_pow_right two_pos hu) u2
    have p1 := Nat.two_pow_pos (τ + (2 + τ))
    have a1 : 2 ^ u * (u + 2) + 1 ≤ 2 ^ (1 + (τ + (2 + τ))) := absorb_factor 1 (c := 2) (by omega)
    have a2 := raise_exponent (3 * τ + 3) (mul_le_two_pow_add (le_two_pow_of_le hk) a1)
    have a3 := raise_exponent (3 * τ + 3) (mul_le_two_pow_add (le_two_pow_of_le (rk.trans hk)) (le_two_pow_of_le hu))
    have p2 := Nat.two_pow_pos (3 * τ + 3)
    have a4 : 3 * ((r + 1) * u + 1) + (k * (2 ^ u * (u + 2) + 1) + 1) ≤ 2 ^ (3 + (3 * τ + 3)) :=
      absorb_factor 3 (c := 8) (by omega)
    exact raise_exponent _ (mul_le_two_pow_add (hG.trans hM) a4)
  -- A trial is accepted with probability at least 2^(-j k).
  · have mk : ((unif (Hyperedge u k × T × T')).pr fun ω =>
          (projectSample e g H ω.2.2 ω.1 (P (fun l => x (ω.1 l)) ω.2.1)).1 = 1) =
        (unif (Hyperedge u k)).pr fun a => ∀ i, (∃ j, e j = i) ∨ H (a i) := by
      simp only [projectSample_accepts_iff]
      exact pr_unif_fst fun a : Hyperedge u k => ∀ i, (∃ j, e j = i) ∨ H (a i)
    have lo : 1 / 2 ^ (j * k) ≤ (unif (Hyperedge u k)).pr fun a => ∀ i, (∃ j, e j = i) ∨ H (a i) := by
      refine le_trans ?_ (Law.pr_mono (unif (Fin k → V u)) (E := fun a => ∀ i, H (a i)) fun a h i => .inr (h i))
      rw [pr_unif_forall H, Fintype.card_fin, pow_mul, ← one_div_pow]
      exact pow_le_pow_left₀ (by positivity) hH k
    -- So the M' results are within distance M' 2^-B of true noisy parities.
    have cl := (pj_close (fun _ => 0, 0)
      (fun ω : Hyperedge u k × T × T' => projectSample e g H ω.2.2 ω.1 (P (fun l => x (ω.1 l)) ω.2.1)) _ _ mk
      (projectSample_is_parity hP hx) G).mono (pw _ lo (Law.pr_le_one _ _))
    have cp := Close.pi (ι := Fin M') (K := fun _ => Fin G → Hyperedge u k × T × T')
      (K' := fun _ => Hyperedge u (r + 1) × N) (A := fun _ => Hyperedge u (r + 1) × F2)
      (e := fun _ => 1 / 2 ^ B) fun _ => cl
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one_div] at cp
    let E : (Fin M' × Fin G → T') × (Fin M' × Fin G → Hyperedge u k × T) ≃ (Fin M' → Fin G → Hyperedge u k × T × T') :=
      ⟨fun p i b => ((p.2 (i, b)).1, (p.2 (i, b)).2, p.1 (i, b)),
        fun w => (fun c => (w c.1 c.2).2.2, fun c => ((w c.1 c.2).1, (w c.1 c.2).2.1)),
        fun _ => rfl, fun _ => rfl⟩
    have l : (law fun p : (Fin M' × Fin G → T') × (Fin M → Hyperedge u k × T) =>
        E (p.1, fun c => p.2 (em c))) = unif _ :=
      (law_comp_snd (e := fun (_ : Fin M' × Fin G → T') (z : Fin M → Hyperedge u k × T) c => z (em c))
        (fun _ => law_restrict em.injective) E).trans (law_bijective E.bijective)
    rw [← law_comp l] at cp
    -- Hence, for each choice of its coins, F succeeds almost as often as on true noisy parities.
    have w := hL x trivial
    rw [pr_unif_prod] at w
    rw [pr_unif_prod, ex_unif_pair]
    have z : (1 : ℝ) - (δ + M' / 2 ^ B) = 1 - δ - (unif C).ex fun _ => M' / 2 ^ B := by rw [Law.ex_const]; ring
    rw [z]
    refine (sub_le_sub_right w _).trans ?_
    rw [← Law.ex_sub]
    refine Law.ex_mono _ fun c => ?_
    have q := (abs_le.1 (cp fun p => ∃ l, F c (un p) l = x)).1
    rw [pr_law, pr_law, pr_unif_prod] at q
    exact (show ∀ a b d : ℝ, -d ≤ a - b → b - d ≤ a from fun a b d h => by linarith) _ _ _ q⟩

end NoisyPredicate
