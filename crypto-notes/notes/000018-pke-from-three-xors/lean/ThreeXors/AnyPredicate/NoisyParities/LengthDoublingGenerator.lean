import ThreeXors.AnyPredicate.NoisyParities.NoisySamplesAndSteps
import ThreeXors.Background.Circuits.AffineMapsOfGroups
import ThreeXors.Background.Probability.XorLemmaForGenerators
import ThreeXors.Background.RandomizedEncodings.PolynomialTimeLocalEncoding
import ThreeXors.ThreeObjects.InvertingToDistinguishing.CheckingCandidateKeys

/-! # A length-doubling generator

Pseudorandom noisy samples give a length-doubling generator, whose public index consists of hypergraphs (`genSt`). The
seed is too short to hold coins for the sampler, so the sampler is replaced by the value that it almost always takes.
Summing independent copies then lowers the advantage, by the XOR lemma.

This belongs to step 7 of the plan in `NoisySamplesAndSteps`. The main theorem does not need it. -/

set_option synthInstance.maxSize 4096
noncomputable section
namespace NoisyParity
open Pke Finset Pke.Keys Pke.WeakPrfs.Lin Classical
open KeySearch

/-- Changing a generator on an event of probability δ raises the advantage by at most δ. -/
theorem pseudorandom_of_rarely_different {Ω β : Type} [Finite Ω] [Nonempty Ω] [Bits β] [Finite β] [Nonempty β] {s : ℕ}
    {ε δ : ℝ} {G G' : Ω → β} (h : Pseudorandom s ε G) {bad : Ω → Prop} (rare : (unif Ω).pr bad ≤ δ)
    (e : ∀ ω, ¬bad ω → G' ω = G ω) : Pseudorandom s (ε + δ) G' := by
  have c : Close ((unif Ω).pr bad) (law G') (law G) :=
    Close.of_bad (unif Ω) (f := fun ω => .pure (G' ω)) (g := fun ω => .pure (G ω)) fun ω hω => by rw [e ω hω]
  exact (((c.mono rare).indist (s := s)).trans h).mono le_rfl (add_comm ..).le

/-- The M outputs of one copy, from its hypergraph, its key words and one more word. Each applies the predicate bit by
bit, and then the function D that the sampler almost always agrees with. -/
def derandomizedOutputs {k u h M : ℕ} (P : V k → F2) (D : V h → V 1) (ω : (Fin M → Fin k → V u) × (V u → V h) × V h) :
    V M :=
  fun i => D (mix P ω.2.2 fun j => ω.2.1 (ω.1 i j)) 0

/-- Replacing the sampler by D in all M outputs raises the advantage by at most Mδ. -/
theorem derandomizedOutputs_pseudorandom {k u h M s : ℕ} {ε δ : ℝ} {Θ : Type} [Finite Θ] [Nonempty Θ] (P : V k → F2)
    {draw : V h → Θ → V 1} {D : V h → V 1} (hD : ((unif (V h × Θ)).pr fun q => draw q.1 q.2 ≠ D q.1) ≤ δ)
    (H : Pseudorandom s ε fun ω : (Fin M → Fin k → V u) × (V u → V h) × V h × (Fin M → Θ) =>
      (ω.1, fun i => draw (mix P ω.2.2.1 fun j => ω.2.1 (ω.1 i j)) (ω.2.2.2 i))) :
    Pseudorandom s (ε + M * δ) fun ω : (Fin M → Fin k → V u) × (V u → V h) × V h =>
      (ω.1, derandomizedOutputs P D ω) := by
  -- Each input of the sampler is uniform, so some output differs from D with probability at most Mδ.
  have rare : ((unif ((Fin M → Fin k → V u) × (V u → V h) × V h × (Fin M → Θ))).pr fun ω =>
        ∃ i, draw (mix P ω.2.2.1 fun j => ω.2.1 (ω.1 i j)) (ω.2.2.2 i) ≠ D (mix P ω.2.2.1 fun j => ω.2.1 (ω.1 i j))) ≤
      Fintype.card (Fin M) * δ := by
    refine Law.pr_exists_le_card_mul_const _ fun i => (pr_unif_prod _).trans_le (Law.ex_le_const _ fun w =>
      (pr_unif_prod _).trans_le (Law.ex_le_const _ fun x => ?_))
    have l : (law fun q : V h × (Fin M → Θ) => ((mix P q.1 fun j => x (w i j), q.2 i) : V h × Θ)) = unif _ :=
      law_pair_unif (X := fun a : V h => mix P a fun j => x (w i j)) (Y := fun _ (y : Fin M → Θ) => y i)
        (law_add_right fun t => P fun j => x (w i j) t) fun _ => law_apply (K := fun _ : Fin M => Θ) i
    rw [← l, pr_law] at hD
    exact hD
  rw [Fintype.card_fin] at rare
  -- Outside that event, D can take the sampler's place.
  have a := pseudorandom_of_rarely_different
      (G' := fun ω => (ω.1, fun i => D (mix P ω.2.2.1 fun j => ω.2.1 (ω.1 i j)))) H rare fun ω n =>
    Prod.ext rfl (funext fun i => (not_not.1 (not_exists.1 n i)).symm)
  -- Write each word of one bit as a bit, and drop the sampler's coins.
  have l1 : (law fun q : (Fin M → Fin k → V u) × (Fin M → V 1) =>
      ((q.1, fun i => q.2 i 0) : (Fin M → Fin k → V u) × V M)) = unif _ :=
    law_bijective (Function.bijective_iff_has_inverse.2 ⟨fun q => (q.1, fun i _ => q.2 i),
      fun q => Prod.ext rfl (funext fun i => funext fun t => congrArg (q.2 i) (Subsingleton.elim _ _)), fun q => rfl⟩)
  have b := a.map_proj (by fun_prop) l1
  have l2 : (law fun ω : (Fin M → Fin k → V u) × (V u → V h) × V h × (Fin M → Θ) =>
      ((ω.1, ω.2.1, ω.2.2.1) : (Fin M → Fin k → V u) × (V u → V h) × V h)) = unif _ :=
    law_pair_unif (X := fun a : Fin M → Fin k → V u => a)
      (Y := fun _ (q : (V u → V h) × V h × (Fin M → Θ)) => ((q.1, q.2.1) : (V u → V h) × V h)) law_id fun _ =>
      law_pair_unif (X := fun a : V u → V h => a) (Y := fun _ (y : V h × (Fin M → Θ)) => y.1) law_id
        fun _ => (law_fst fun a : V h => a).trans law_id
  unfold Pseudorandom
  rw [← law_comp l2]
  exact b

/-- The size of one copy, with the predicate and D computed by their truth tables. -/
theorem hasCirc_derandomizedOutputs {k u h M : ℕ} (P : V k → F2) (D : V h → V 1) :
    HasCirc (derandomizedOutputs (u := u) (M := M) P D)
      (M * (2 ^ h * (h + 2) + h * (2 ^ k * (k + 2) + k * (2 ^ u * (u + 2)) + 1))) := by
  have tq : HasCirc P (2 ^ k * (k + 2)) := (HasCirc.table P).mono (by simp)
  have tD : HasCirc (fun v => D v 0) (2 ^ h * (h + 2)) := (HasCirc.table _).mono (by simp)
  -- One bit of one lookup, then one bit of the input of D, and then one output.
  have look (i : Fin M) (j : Fin k) (t : Fin h) :
      HasCirc (fun ω : (Fin M → Fin k → V u) × (V u → V h) × V h => ω.2.1 (ω.1 i j) t) (2 ^ u * (u + 2)) :=
    (HasCirc.lookup (s := 0) (t := 0) (T := fun (ω : (Fin M → Fin k → V u) × (V u → V h) × V h) a => ω.2.1 a t)
      (a := fun ω => ω.1 i j) (IsProj.hasCirc (by fun_prop)) (IsProj.hasCirc (by fun_prop))).mono (by simp)
  have bit (i : Fin M) (t : Fin h) :
      HasCirc (fun ω : (Fin M → Fin k → V u) × (V u → V h) × V h => mix P ω.2.2 (fun j => ω.2.1 (ω.1 i j)) t)
        (2 ^ k * (k + 2) + k * (2 ^ u * (u + 2)) + 1) := by
    have l := HasCirc.pi_const (δ := fun _ : Fin k => F2)
      (f := fun (ω : (Fin M → Fin k → V u) × (V u → V h) × V h) j => ω.2.1 (ω.1 i j) t) fun j => look i j t
    rw [Fintype.card_fin] at l
    exact (HasCirc.op (· + ·)
      (IsProj.hasCirc (s := 0) (f := fun ω : (Fin M → Fin k → V u) × (V u → V h) × V h => ω.2.2 t) (by fun_prop))
      (tq.comp l)).mono (by omega)
  have one (i : Fin M) : HasCirc (fun ω => derandomizedOutputs (u := u) P D ω i)
      (2 ^ h * (h + 2) + h * (2 ^ k * (k + 2) + k * (2 ^ u * (u + 2)) + 1)) := by
    have l := HasCirc.pi_const (δ := fun _ : Fin h => F2)
      (f := fun ω : (Fin M → Fin k → V u) × (V u → V h) × V h => mix P ω.2.2 fun j => ω.2.1 (ω.1 i j)) (bit i)
    rw [Fintype.card_fin] at l
    exact tD.comp l
  have all := HasCirc.pi_const (δ := fun _ : Fin M => F2) (f := derandomizedOutputs (u := u) P D) one
  rwa [Fintype.card_fin] at all

/-- The input of copy i: its hypergraph, from the public index, and its words, which e cuts out of the seed. -/
def inputOfCopy {k u h ν l M : ℕ} (e : Fin ν × Fin h × Option (V u) ≃ Fin l) (ω : (Fin ν → Fin M → Fin k → V u) × V l)
    (i : Fin ν) : (Fin M → Fin k → V u) × (V u → V h) × V h :=
  (ω.1 i, fun a t => ω.2 (e (i, t, some a)), fun t => ω.2 (e (i, t, none)))

/-- The copies get independent uniform inputs. -/
theorem inputOfCopy_uniform {k u h ν l M : ℕ} (e : Fin ν × Fin h × Option (V u) ≃ Fin l) :
    law (inputOfCopy (k := k) (M := M) e) = unif _ := by
  refine law_bijective (Function.bijective_iff_has_inverse.2
    ⟨fun z => (fun i => (z i).1, fun j => (e.symm j).2.2.elim (z (e.symm j).1).2.2 (z (e.symm j).1).2.1 (e.symm j).2.1),
      fun ω => Prod.ext rfl (funext fun j => ?_), fun z => funext fun i => Prod.ext rfl
        (Prod.ext (funext fun a => funext fun t => ?_) (funext fun t => ?_))⟩)
  · obtain ⟨⟨i, t, o⟩, rfl⟩ := e.surjective j
    show (e.symm (e _)).2.2.elim (inputOfCopy e ω (e.symm (e _)).1).2.2 (inputOfCopy e ω (e.symm (e _)).1).2.1
      (e.symm (e _)).2.1 = _
    rw [e.symm_apply_apply]
    cases o <;> rfl
  · show (e.symm (e _)).2.2.elim (z (e.symm (e _)).1).2.2 (z (e.symm (e _)).1).2.1 (e.symm (e _)).2.1 = _
    rw [e.symm_apply_apply]; rfl
  · show (e.symm (e _)).2.2.elim (z (e.symm (e _)).1).2.2 (z (e.symm (e _)).1).2.1 (e.symm (e _)).2.1 = _
    rw [e.symm_apply_apply]; rfl

/-- The errors of the sampler on all M outputs cost an advantage of at most 1/8. -/
theorem sampler_errors_le_eighth {M μ z : ℕ} (hM : M ≤ 2 ^ μ) (hz : μ + 3 ≤ z) : (M : ℝ) * (1 / 2 ^ z) ≤ 1 / 8 := by
  have a : 8 * M ≤ 2 ^ z := raise_exponent z (absorb_factor 3 (c := 8) (Nat.mul_le_mul_left 8 hM))
  have b : (8 : ℝ) * M ≤ 2 ^ z := by exact_mod_cast a
  rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith

/-- One copy has advantage at most 1/4, half for the hybrid argument and half for the sampler's errors. The generator is
the sum of ν copies. -/
theorem genSt : NoisySamplesGiveGenerator := by
  refine ⟨32, fun k P a b u h z ν l μ τ E K K' ε hl hM hz hμ hu hk h1 hh hE hK he ⟨Θ, _, _, draw, D, hD, lev⟩ U => ?_⟩
  have hν : ν ≤ 2 ^ μ := by
    have : ν ≤ ν * (h * (2 ^ u + 1)) := Nat.le_mul_of_pos_right ν (Nat.mul_pos h1 (Nat.succ_pos (2 ^ u)))
    omega
  -- Cut the seed into the words of ν copies. Each copy has M = 2l outputs.
  obtain ⟨e⟩ : Nonempty (Fin ν × Fin h × Option (V u) ≃ Fin l) := ⟨Fintype.equivFinOfCardEq (by rw [hl]; simp)⟩
  have hM' : 2 * l ≤ 2 ^ τ := raise_exponent τ hM
  have hν' : ν ≤ 2 ^ τ := raise_exponent τ hν
  replace U : Uni P a b u (Fin (2 * l)) (2 ^ K) ε := U
  generalize 2 * l = M at *
  obtain ⟨K, rfl⟩ : ∃ j, K = j + 1 := ⟨K - 1, by omega⟩
  -- One copy is pseudorandom with the sampler, and so with D.
  have sampled := lev k u P _ (Fin M) (fun w => w) (2 ^ (K + 1)) (2 ^ K) 0 τ ε IsProj.id.hasCirc
    (by rwa [Fintype.card_fin]) hu hk hh (by omega)
    (by have := Nat.pow_le_pow_right two_pos (show 8 * τ + 8 ≤ K by omega); rw [pow_succ 2 K]; omega) U
  have oneCopy := (derandomizedOutputs_pseudorandom P hD sampled).mono le_rfl
      (show _ ≤ (1 / 4 : ℝ) by have := sampler_errors_le_eighth hM hz; linarith)
  -- The XOR lemma lowers the advantage of the sum to 2^-E.
  have lA : (law fun ω : (Fin M → Fin k → V u) × (V u → V h) × V h => ω.1) = unif _ :=
    (law_fst fun a : Fin M → Fin k → V u => a).trans law_id
  have secure :=
    (Pke.LocalGenerators.xor_lemma_for_generators _ _ M ν μ E K K' _ _ hM hν hE (by omega) lA oneCopy).comp_key
      (inputOfCopy_uniform e)
  -- The sum has a circuit of at most 2^(32τ + 32) gates.
  have one (i : Fin ν) := (hasCirc_derandomizedOutputs (u := u) (M := M) P D).comp_proj
      (f := fun ω => inputOfCopy (k := k) (M := M) e ω i) (by unfold inputOfCopy; fun_prop)
  have sm := HasCirc.sum (β := V M) (univ : Finset (Fin ν)) fun i _ => one i
  have lM : len (V M) = M := by simp
  rw [card_univ, Fintype.card_fin, lM] at sm
  have p0 := Nat.two_pow_pos τ
  have k2 : k + 2 ≤ 2 ^ (2 + τ) := absorb_factor 2 (c := 4) (by have := le_two_pow_of_le hk; omega)
  have u2 : u + 2 ≤ 2 ^ (2 + τ) := absorb_factor 2 (c := 4) (by have := le_two_pow_of_le hu; omega)
  have h2 : h + 2 ≤ 2 ^ (2 + τ) := absorb_factor 2 (c := 4) (by have := le_two_pow_of_le hh; omega)
  have a1 := raise_exponent (3 * τ + 2) (mul_le_two_pow_add (Nat.pow_le_pow_right two_pos hk) k2)
  have a2 := raise_exponent (3 * τ + 2)
    (mul_le_two_pow_add (le_two_pow_of_le hk) (mul_le_two_pow_add (Nat.pow_le_pow_right two_pos hu) u2))
  have q1 := Nat.two_pow_pos (3 * τ + 2)
  have a3 : 2 ^ k * (k + 2) + k * (2 ^ u * (u + 2)) + 1 ≤ 2 ^ (2 + (3 * τ + 2)) := absorb_factor 2 (c := 4) (by omega)
  have b1 := raise_exponent (4 * τ + 4) (mul_le_two_pow_add (Nat.pow_le_pow_right two_pos hh) h2)
  have b2 := raise_exponent (4 * τ + 4) (mul_le_two_pow_add (le_two_pow_of_le hh) a3)
  have q2 := Nat.two_pow_pos (4 * τ + 4)
  have a4 : 2 ^ h * (h + 2) + h * (2 ^ k * (k + 2) + k * (2 ^ u * (u + 2)) + 1) + 1 ≤ 2 ^ (2 + (4 * τ + 4)) :=
    absorb_factor 2 (c := 4) (by omega)
  have a5 := raise_exponent (32 * τ + 32) (mul_le_two_pow_add hν' (mul_le_two_pow_add hM' a4))
  rw [mul_add M _ 1, mul_one] at a5
  -- The same bound holds for the length of the public index.
  have a6 := raise_exponent (32 * τ + 32)
    (mul_le_two_pow_add hν' (mul_le_two_pow_add hM' (mul_le_two_pow_add (le_two_pow_of_le hk) (le_two_pow_of_le hu))))
  have ln : len (Fin ν → Fin M → Fin k → V u) = ν * (M * (k * u)) := by
    simp only [len_fun, len_prod, len_F2, Fintype.card_fin, mul_one]
  rw [← ln] at a6
  exact ⟨_, _, inferInstance, inferInstance, fun ω => ∑ i, derandomizedOutputs P D (inputOfCopy e ω i), a6,
    sm.mono a5, secure⟩

end NoisyParity
