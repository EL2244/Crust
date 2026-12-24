import NoisyXor.Parities.BestCandidate
import NoisyXor.Parities.Lists
import NoisyXor.Parities.WrongKeys

/-! # Checking keys (Lemma 9.7)

Given a short list that contains the key, we take fresh samples and pick the candidate of least squared error. It is the
key, up to equivalence. To distinguish, we ask whether this candidate fits the samples much better than independent bits
would. So the squared error serves for both problems, where the paper uses a second statistic. -/

noncomputable section
namespace NoisyXor.Parities
open Complexity Cryptography

namespace Checking
variable {G : GateSet} {k u m N B s t : ℕ} {P : Predicate k} {tuple : Law (Fin k → Fin (2 ^ u))} {ι : Type} {γ δ δ' ε : ℝ}

/-- Compute a list from the first `m` samples, and keep the others. -/
def withFresh {Y : Type} (R : Samples k u m → Law Y) (seen : Samples k u (m + N)) : Law (Y × Samples k u N) :=
  (R fun j => seen (j.castAdd N)).map fun list => (list, fun j => seen (j.natAdd m))

theorem bind_withFresh {Y : Type} (R : Samples k u m → Law Y) (μ : Law ((Fin k → Fin (2 ^ u)) × F2)) :
    (μ.iid (Fin (m + N))).bind (withFresh R) = ((μ.iid (Fin m)).bind R).prod (μ.iid (Fin N)) := by
  rw [Law.iid, ← Law.pi_map_comp (fun _ => μ) (finSumFinEquiv (m := m) (n := N)).symm.injective, Law.pi_sumElim]
  simp only [Law.bind_map, Law.bind_bind, Law.map_bind, withFresh, finSumFinEquiv_symm_apply_castAdd,
    finSumFinEquiv_symm_apply_natAdd, Sum.elim_inl, Sum.elim_inr, Law.prod]
  exact Law.bind_congr _ fun first => Law.bind_comm _ (R first) fun fresh list => .pure (list, fresh)

variable [Fintype ι]

theorem hasProbCirc_withFresh {R : Samples k u m → Law (ι → Str (2 ^ u))} (h : HasProbCirc G R s) :
    HasProbCirc G (withFresh (N := N) R) s :=
  have first : IsProj fun (seen : Samples k u (m + N)) (j : Fin m) => seen (j.castAdd N) := by fun_prop
  have rest : IsProj fun p : Samples k u (m + N) × (ι → Str (2 ^ u)) => (p.2, fun j : Fin N => p.1 (j.natAdd m)) := by
    fun_prop
  (h.comp_proj first).map_proj
    (g := fun (seen : Samples k u (m + N)) (list : ι → Str (2 ^ u)) => (list, fun j : Fin N => seen (j.natAdd m))) rest

omit [Fintype ι] in
/-- A check fails only if the key is unusual, or is not on the list, or the fresh samples are misleading. -/
theorem pr_fails_le {R : Samples k u m → Law (ι → Str (2 ^ u))} {usual : Str (2 ^ u) → Prop}
    {fails : Str (2 ^ u) → (ι → Str (2 ^ u)) × Samples k u N → Prop} (nonneg : 0 ≤ ε)
    (h : ∀ (list : ι → Str (2 ^ u)) i, usual (list i) →
      (((sample tuple P (list i)).iid (Fin N)).pr fun seen => fails (list i) (list, seen)) ≤ ε) :
    ((unif _).ex fun x => (((sample tuple P x).iid (Fin (m + N))).bind (withFresh R)).pr (fails x)) ≤
      ε + (unif _).pr (¬usual ·) +
        (unif _).ex fun x => (((sample tuple P x).iid (Fin m)).bind R).pr fun list => ∀ i, list i ≠ x := by
  classical
  rw [Law.pr_eq, ← (unif (Str (2 ^ u))).ex_const ε, ← Law.ex_add, ← Law.ex_add]
  refine Law.ex_mono _ fun x => ?_
  by_cases hx : usual x
  · rw [ite_eq_right (not_not.2 hx), add_zero, bind_withFresh, Law.pr_prod]
    refine Law.ex_le_add_pr _ nonneg (fun _ => Law.pr_le_one _ _) fun list listed => ?_
    obtain ⟨i, rfl⟩ : ∃ i, list i = x := by simpa using listed
    exact h list i hx
  · rw [ite_eq_left hx]
    exact (Law.pr_le_one _ _).trans (le_add_of_le_of_nonneg (by linarith) (Law.pr_nonneg _ _))

variable {best : (ι → Str (2 ^ u)) × Samples k u N → Str (2 ^ u)}

/-- The best candidate is almost always the key. -/
theorem finds_key (lists : ListsKey G tuple P ι m s δ) (usual : ((unif _).pr fun x => ¬StandsOut tuple P γ x) ≤ δ')
    (enough : 16 * B ≤ N * γ) (picks : PicksBest P best) (small : HasCirc best t) {η : ℝ}
    (hidden : KeyHiddenWith G tuple P (m + N) (s + t) (1 - η)) : η ≤ Fintype.card ι * (1 / 2 ^ B) + δ' + δ := by
  obtain ⟨R, circuit, listed⟩ := lists
  have fails := pr_fails_le (R := R) (tuple := tuple) (P := P) (usual := StandsOut tuple P γ)
    (fails := fun x q => ¬SameKey P (best q) x) (ε := Fintype.card ι * (1 / 2 ^ B)) (by positivity) fun list i usual => by
      refine le_trans (Law.pr_mono _ fun seen wrong => ?_) (Law.pr_exists_le_card_mul_const _
        (E := fun i' seen => ¬SameKey P (list i') (list i) ∧ keyError P (list i') seen + 0 ≤ keyError P (list i) seen)
        fun i' => ?_)
      · obtain ⟨i', eq⟩ := picks.listed list seen
        exact ⟨i', eq ▸ ⟨wrong, (add_zero _).trans_le (picks.least list seen i)⟩⟩
      by_cases same : SameKey P (list i') (list i)
      · exact (Law.pr_eq_zero _ fun _ h => h.1 same).trans_le (by positivity)
      · exact (Law.pr_mono _ fun _ h => h.2).trans <| pr_beats_truth tuple _ _ <| by
          linarith [mul_le_mul_of_nonneg_left (usual.from_keys _ same) (N.cast_nonneg (α := ℝ))]
  classical
  obtain ⟨A, size, wins⟩ := ((hasProbCirc_withFresh circuit).map small.with).exists_best
    (joint (unif _) fun x => (sample tuple P x).iid (Fin (m + N))) Prod.snd fun ω x' => if SameKey P x' ω.1 then 1 else 0
  have bound := hidden A size
  simp only [Law.pr_not, Law.ex_sub, Law.ex_const] at fails usual
  simp only [joint, Law.ex_bind, Law.ex_map, ← Law.pr_eq] at wins
  simp only [Law.pr_bind] at fails listed
  linarith

/-- The best candidate beats the hypothesis of independent outputs by a wide margin, unless that hypothesis is true. -/
theorem distinguishes (lists : ListsKey G tuple P ι m s δ) (usual : ((unif _).pr fun x => ¬StandsOut tuple P γ x) ≤ δ')
    (enough : 32 * B ≤ N * γ) (picks : PicksBest P best) {ν : Law F2} {η : ℝ}
    (small : HasCirc (fun q => if keyError P (best q) q.2 + 8 * B ≤ squaredError (fun _ => ν) q.2 then (1 : F2) else 0) t)
    (hidden : LooksIndependentWith G tuple P (m + N) (s + t) ν (1 - η)) :
    η ≤ Fintype.card ι * (1 / 2 ^ B) + 1 / 2 ^ B + δ' + δ := by
  obtain ⟨R, circuit, listed⟩ := lists
  let Accepts (q : (ι → Str (2 ^ u)) × Samples k u N) := keyError P (best q) q.2 + 8 * B ≤ squaredError (fun _ => ν) q.2
  have real := pr_fails_le (R := R) (tuple := tuple) (P := P) (usual := StandsOut tuple P γ)
    (fails := fun _ q => ¬Accepts q) (ε := 1 / 2 ^ B) (by positivity) fun list i usual => by
      refine le_trans (Law.pr_mono _ fun seen rejects => ?_)
        (pr_beats_truth tuple (fun a => P (list i ∘ a)) (fun _ => ν) (c := -(8 * B)) ?_)
      · have least : _ ≤ squaredError _ seen := picks.least list seen i
        linarith [not_le.1 rejects]
      · linarith [mul_le_mul_of_nonneg_left (usual.from_noise ν) (N.cast_nonneg (α := ℝ))]
  have independent : (((tuple.prod ν).iid (Fin (m + N))).bind (withFresh R)).pr Accepts ≤ Fintype.card ι * (1 / 2 ^ B) := by
    rw [bind_withFresh, Law.pr_prod]
    refine Law.ex_le_const _ fun list => le_trans (Law.pr_mono _ fun seen accepts => ?_)
      (Law.pr_exists_le_card_mul_const _ fun i =>
        pr_beats_truth tuple (fun _ => ν) (fun a => P (list i ∘ a)) (c := 8 * B) ?_)
    · obtain ⟨i, eq⟩ := picks.listed list seen
      exact ⟨i, eq ▸ accepts⟩
    · exact le_add_of_le_of_nonneg (by linarith) (mul_nonneg N.cast_nonneg (Law.ex_nonneg _ _ fun _ => sq_nonneg _))
  have bound := (le_abs_self _).trans <|
    IndistWith.bind_circ hidden (hasProbCirc_withFresh circuit) (add_comm t s).le _ small.with
  simp only [ite_eq_left_iff, zero_ne_one, imp_false, not_not] at bound
  rw [Law.bind_bind, Law.pr_bind] at bound
  simp only [Law.pr_not, Law.ex_sub, Law.ex_const] at real usual
  linarith

end Checking

open Checking in
/-- **A short list that contains the key breaks both forms of the assumption.** For a key of `n = 2 ^ u` bits, it takes
`O(n (τ + J))` further samples to check `2 ^ τ` candidates with the error `2 ^ -J`. -/
theorem not_hard_of_list {k : ℕ} {P : Predicate k} (varies : ∃ z z', P z ≠ P z') :
    ∃ C : ℕ, ∀ (G : GateSet) (model : Positions) (ι : Type) [Fintype ι] (u τ J m m' s : ℕ),
      u ≤ τ → Fintype.card ι ≤ 2 ^ τ → m' ≤ 2 ^ τ → C * (J + 1) ≤ 2 ^ u → m + C * 2 ^ u * (τ + J) ≤ m' →
      ListsKey G (model.tuple k (Fin (2 ^ u))) P ι m s (1 / 2 ^ (J + 2)) →
      ¬HardWith G (model.tuple k (Fin (2 ^ u))) P m' (s + 2 ^ (C * τ)) (1 / 2 ^ J) := by
  obtain ⟨γ, pos, stands_out⟩ := mixed_stands_out varies
  obtain ⟨C, far, hC⟩ : ∃ C : ℕ, 128 / γ ≤ C ∧ 4 * 2 ^ (2 * k + 1) + 16 * k + 64 ≤ C :=
    ⟨max ⌈128 / γ⌉₊ _, Nat.ceil_le.1 (le_max_left ..), le_max_right ..⟩
  refine ⟨C, fun G model ι _ u τ J m m' s hu few hm long many lists hard => ?_⟩
  obtain ⟨N, rfl⟩ : ∃ N, m' = m + N := ⟨m' - m, by omega⟩
  have large : C ≤ 2 ^ u := (Nat.le_mul_of_pos_right C J.succ_pos).trans long
  have arity : 2 * k + 1 ≤ u := (Nat.pow_le_pow_iff_right one_lt_two).1 (by omega)
  have fits : Fits k u N τ := ⟨by omega, hu, by omega⟩
  have unit : (1 / 2 ^ J : ℝ) = 8 * (1 / 2 ^ (J + 3)) ∧ (1 / 2 ^ (J + 2) : ℝ) = 2 * (1 / 2 ^ (J + 3)) := by
    constructor <;> simp only [pow_add] <;> field_simp <;> norm_num
  have unit_pos : (0 : ℝ) < 1 / 2 ^ (J + 3) := by positivity
  have : Nonempty ι := by
    obtain ⟨R, -, listed⟩ := lists
    by_contra empty
    simp only [Law.pr_eq_one _ fun _ (i : ι) _ => empty ⟨i⟩, Law.ex_const] at listed
    linarith [(div_le_one (by positivity)).2 (one_le_pow₀ (one_le_two (α := ℝ)) (n := J))]
  have usual : ((unif _).pr fun x => ¬StandsOut (model.tuple k (Fin (2 ^ u))) P (γ / 2 ^ u) x) ≤ 1 / 2 ^ (J + 3) := by
    have := Nat.mul_le_mul_right (J + 1) (show 32 ≤ C by omega)
    refine le_trans (Law.pr_mono _ (E' := fun x => ¬Mixed x) fun x unusual mixed => unusual ?_)
      (pr_not_mixed (X := Fin (2 ^ u)) (B := J + 3) (by rw [Fintype.card_fin]; omega))
    simpa using stands_out (Fin (2 ^ u)) model (by rw [Fintype.card_fin]; omega) x mixed
  have enough : 32 * (τ + (J + 3) : ℕ) ≤ N * (γ / 2 ^ u) := by
    have many : (C * 2 ^ u * (τ + J) : ℝ) ≤ N := by exact_mod_cast (by omega : C * 2 ^ u * (τ + J) ≤ N)
    calc _ ≤ (128 * (τ + J) : ℝ) := by exact_mod_cast (by omega : 32 * (τ + (J + 3)) ≤ 128 * (τ + J))
      _ = 128 / γ * 2 ^ u * (τ + J) * (γ / 2 ^ u) := by field_simp
      _ ≤ C * 2 ^ u * (τ + J) * (γ / 2 ^ u) := by gcongr
      _ ≤ _ := mul_le_mul_of_nonneg_right many (by positivity)
  have union {c : ℕ} (hc : c ≤ 2 ^ τ) : c * (1 / 2 ^ (τ + (J + 3)) : ℝ) ≤ 1 / 2 ^ (J + 3) :=
    (mul_le_mul_of_nonneg_right (show (c : ℝ) ≤ 2 ^ τ by exact_mod_cast hc) (by positivity)).trans_eq
      (by rw [pow_add 2 τ]; field_simp)
  obtain ⟨best, small, picks⟩ := exists_picksBest fits P ι few
  have size : 2 ^ cost k τ + 2 ^ (cost k τ + 3 * τ + 4) ≤ 2 ^ (C * τ) :=
      (add_le_two_pow le_rfl le_rfl).trans <| two_pow_le <| by
    have one : 1 ≤ τ := by omega
    unfold cost
    linarith [Nat.mul_le_mul_right τ hC, Nat.mul_le_mul_right (2 ^ (2 * k + 1)) one, (k * τ).zero_le]
  rcases hard with hidden | ⟨ν, hidden⟩
  · have := finds_key lists usual (B := τ + (J + 3)) (le_trans (by gcongr; norm_num) enough) picks
      (small.mono ((Nat.le_add_left _ _).trans size)) hidden
    linarith [union few]
  · have test := (hasCirc_beats fits P (fun _ => ν) (8 * (τ + (J + 3) : ℕ))).comp
      (small.prodMk (((IsProj.const 0).prodMk IsProj.id.snd).hasCirc (s := 0)))
    have := distinguishes lists usual enough picks (test.mono size) hidden
    have one := union (Nat.one_le_two_pow)
    rw [Nat.cast_one, one_mul] at one
    linarith [union few]

end NoisyXor.Parities
