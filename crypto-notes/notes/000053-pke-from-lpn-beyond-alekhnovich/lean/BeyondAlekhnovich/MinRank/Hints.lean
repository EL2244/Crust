import BeyondAlekhnovich.Garbling.Circular
import BeyondAlekhnovich.MinRank.Scales
import BeyondAlekhnovich.MinRank.Zeros
import PlainMinRank.Definitions.Primitives

/-!
# Object (iii): hinting circuits

The circuit of Lemma 10.2 can encrypt a bit `τ` and the labels that its own key selects. It remains to write it in the
format of note 000068 on MinRank.
-/

set_option synthInstance.maxSize 2000

noncomputable section
namespace BeyondAlekhnovich.MinRank
open Complexity Cryptography Filter Shared
open PlainMinRank (Circuits.classical XorAndCircuit)

variable {M s K g k v S : ℕ} {ε : ℝ}

/-- The outputs of the circuit: `τ`, and `K` bits for each input. -/
abbrev Outputs (M K : ℕ) : Type := Unit ⊕ Fin M × Fin K

/-- An affine function of the wires, as a form in the inputs and the first `v` gates. -/
def toForm (v : ℕ) (a : Wire (Fin M) s → F2) : PlainMinRank.Form M v :=
  (a none, fun i => a (some (.inl i)), fun w => withZeros (fun w => a (some (.inr w))) w)

theorem eval_toForm {a z : Wire (Fin M) s → F2} {c : Str M} (one : z none = 1) (input : ∀ i, z (some (.inl i)) = c i)
    (earlier : ∀ w : Fin s, v ≤ w → a (some (.inr w)) = 0) :
    (toForm v a).eval c (fun w => withZeros (fun w => z (some (.inr w))) w) = a ⬝ᵥ z := by
  have gates := sum_withZeros (fun w => a (some (.inr w))) (fun w => z (some (.inr w))) earlier
  simp only [smul_eq_mul] at gates
  simp only [PlainMinRank.Form.eval, toForm, dotProduct, gates, Fintype.sum_option, Fintype.sum_sum_type, one, input, mul_one,
    add_assoc]

theorem isProj_toForm : IsProj (toForm (M := M) (s := s) v) :=
  .prodMk (by fun_prop) (.prodMk (by fun_prop) (.pi fun w => isProj_withZeros (by fun_prop) w))

/-- The circuit is padded to `g` gates, and only the first `k` bits of each label are kept. -/
def toHinting (g : ℕ) (hk : k ≤ K) (C : AndCircuit (Fin M) s (Outputs M K)) : XorAndCircuit M g k where
  gate w := (toForm w (withZeros C.1 w), toForm w (withZeros C.2.1 w))
  hidden := toForm g (C.2.2 (.inl ()))
  label i e := toForm g (C.2.2 (.inr (i, e.castLE hk)))

theorem isProj_toHinting (hk : k ≤ K) : IsProj (toHinting (M := M) (s := s) g hk) :=
  show IsProj fun C : AndCircuit (Fin M) s (Outputs M K) =>
    (fun w : Fin g => (toForm w (withZeros C.1 w), toForm w (withZeros C.2.1 w)), toForm g (C.2.2 (.inl ())),
      fun (i : Fin M) (e : Fin k) => toForm g (C.2.2 (.inr (i, e.castLE hk)))) from
  .prodMk (.pi fun _ => .prodMk (isProj_toForm.comp (isProj_withZeros IsProj.id.fst _))
      (isProj_toForm.comp (isProj_withZeros IsProj.id.snd.fst _)))
    (.prodMk (isProj_toForm.comp (by fun_prop)) (.pi fun _ => .pi fun _ => isProj_toForm.comp (by fun_prop)))

/-- The outputs are unchanged. -/
theorem output_toHinting {C : AndCircuit (Fin M) s (Outputs M K)} {c : Str M} {m : Outputs M K → F2} {z : Wire (Fin M) s → F2}
    (hg : s ≤ g) (hk : k ≤ K) (ordered : ReadsEarlier C) (run : IsRun C c m z) (o : Outputs M K) :
    (toForm g (C.2.2 o)).eval c ((toHinting g hk C).value c) = m o := by
  have wires (w : ℕ) : ∀ lt : w < g, (toHinting g hk C).value c ⟨w, lt⟩ = withZeros (fun w => z (some (.inr w))) w := by
    induction w using Nat.strong_induction_on with | _ w ih =>
    intro lt
    have earlier (w' : Fin w) := ih w' w'.2 (w'.2.trans lt)
    rw [PlainMinRank.XorAndCircuit.value]
    simp only [earlier]
    show (toForm w (withZeros C.1 w)).eval c _ * (toForm w (withZeros C.2.1 w)).eval c _ = _
    rcases lt_or_ge w s with real | extra
    · rw [withZeros_of_lt _ real, withZeros_of_lt _ real, withZeros_of_lt _ real, run.gate,
        eval_toForm run.one run.input fun w' h => (ordered ⟨w, real⟩ w' h).1,
        eval_toForm run.one run.input fun w' h => (ordered ⟨w, real⟩ w' h).2]
    · rw [withZeros_of_le _ extra, withZeros_of_le _ extra, withZeros_of_le _ extra,
        eval_toForm (a := 0) run.one run.input fun _ _ => rfl, zero_dotProduct, zero_mul]
  rw [← run.output, ← eval_toForm (v := g) run.one run.input fun w _ => by omega]
  exact congrArg _ (funext fun w => wires w w.2)

/-- A table of labels is uniform if the selected labels and the others are. -/
theorem law_labels (c : Str M) :
    (law fun (x : (Fin M → Str k) × (Fin M → Str k)) i β e => if β = c i then x.1 i e else x.2 i e) =
      unif (Fin M → F2 → Str k) := by
  refine law_bijective (Function.bijective_iff_has_inverse.2 ⟨fun L => (fun i => L i (c i), fun i => L i (c i + 1)),
    fun x => by simp, fun L => funext₃ fun i β e => ?_⟩)
  by_cases h : β = c i
  · simp [h]
  · simp [h, F2.add_one_eq_of_ne h]

theorem hasHintingCircuit_of_encryption {χ : ℕ} (hg : s ≤ (M * k) ^ χ / 2) (hk : k ≤ K)
    (encrypt : Str M → (Outputs M K → F2) → Law (AndCircuit (Fin M) s (Outputs M K)))
    (ordered : ∀ c m, ∀ C ∈ (encrypt c m).support, ReadsEarlier C)
    (runs : ∀ c m, ∀ C ∈ (encrypt c m).support, ∃ z, IsRun C c m z)
    (circular : ∀ f f' : Pairs (Fin M) (Outputs M K), ((unif (Str M)).bind fun c => encrypt c (combine f.1 c + f.2)) ≈[S, ε]
      (unif (Str M)).bind fun c => encrypt c (combine f'.1 c + f'.2)) :
    Circuits.classical.HasHintingCircuit χ M k S ε := by
  let message (τ : F2) (selected : Fin M → Str k) : Outputs M K → F2 :=
    Sum.elim (fun _ => τ) fun p => withZeros (selected p.1) p.2
  let convert := toHinting (M := M) (s := s) ((M * k) ^ χ / 2) hk
  let P (τ : F2) := (unif (Str M)).bind fun c => (unif (Fin M → Str k)).bind fun selected =>
    (encrypt c (message τ selected)).map fun C => (c, convert C)
  -- The whole table of labels may be drawn first.
  have view (τ : F2) : ((P τ).bind fun x => x.2.withLabels x.1) = (unif (Fin M → F2 → Str k)).bind fun L =>
      ((unif (Str M)).bind fun c => encrypt c (message τ fun i => L i (c i))).map fun C => (convert C, L) := by
    refine Law.ext' fun φ => ?_
    simp only [P, Law.ex_bind, Law.ex_map, PlainMinRank.XorAndCircuit.withLabels, ex_law]
    refine (Law.ex_congr _ fun c => ?_).trans (Law.ex_comm ..)
    rw [← law_labels c, ex_law, ex_unif_pair]
    refine Law.ex_congr _ fun selected => ?_
    simp only [ite_true]
    refine (Law.ex_congr_support _ fun C hC => Law.ex_congr _ fun others => ?_).trans (Law.ex_comm ..)
    obtain ⟨z, run⟩ := runs _ _ C hC
    refine congrArg φ (Prod.ext rfl (funext₃ fun i β e => ite_congr rfl (fun _ => ?_) fun _ => rfl))
    exact (output_toHinting hg hk (ordered _ _ C hC) run _).trans (withZeros_val (selected i) e)
  -- Once it is fixed, the message is an affine function of the key.
  have affine (τ : F2) (L : Fin M → F2 → Str k) :
      ∃ f : Pairs (Fin M) (Outputs M K), ∀ c, (message τ fun i => L i (c i)) = combine f.1 c + f.2 := by
    refine ⟨(fun i => Sum.elim 0 fun p => if i = p.1 then withZeros (L p.1 0) p.2 + withZeros (L p.1 1) p.2 else 0,
      message τ fun i => L i 0), fun c => funext ?_⟩
    rintro (_ | p)
    · simp [message, combine]
    · refine (F2.apply_eq (fun β => withZeros (L p.1 β) p.2) (c p.1)).trans ?_
      rw [add_comm, mul_comm]
      simp [message, combine]
  refine ⟨P, fun τ c C h => ?_, ?_⟩
  · simp only [P, Law.mem_support_bind, Law.mem_support_map, Prod.mk.injEq] at h
    obtain ⟨c, -, selected, -, C, hC, rfl, rfl⟩ := h
    obtain ⟨z, run⟩ := runs _ _ C hC
    exact output_toHinting hg hk (ordered _ _ C hC) run (.inl ())
  · show ((P 0).bind fun x => x.2.withLabels x.1) ≈[S, ε] (P 1).bind fun x => x.2.withLabels x.1
    rw [view, view]
    refine Indist.bind _ fun L => Indist.map_proj ?_ ((isProj_toHinting hk).prodMk (.const L))
    obtain ⟨f, hf⟩ := affine 0 L
    obtain ⟨f', hf'⟩ := affine 1 L
    simpa only [hf, hf'] using circular f f'

theorem hinting_circuits (hard : Assumption) {B : ℕ} (hB : 0 < B) :
    OnLogScale fun N S ε => ∃ M ≤ 2 ^ (N / B), Circuits.classical.HasHintingCircuits 6 M N S ε := by
  obtain ⟨σ, hσ, scheme⟩ := circular_security hard
  have one (i : ℕ) : OnLogScale fun ℓ S ε => ∀ k, (2 ^ ℓ) ^ i ≤ k → k ≤ (2 ^ ℓ) ^ (i + 1) →
      Circuits.classical.HasHintingCircuit 6 ((2 ^ ℓ) ^ σ) k S ε := by
    obtain ⟨encrypt, dummy, ordered, runs, hides⟩ := scheme (fun n => Outputs (n ^ σ) (n ^ (i + 1)))
      (fun n => n * (n * (1 + n ^ σ * n ^ (i + 1)))) (by fun_prop) (.of_forall fun n => by simp)
    have all := Indistinguishable.forall_of_seq (L := Polynomially)
      (A := fun n => F2 → Pairs (Fin (n ^ σ)) (Outputs (n ^ σ) (n ^ (i + 1))))
      (f := fun n f => (unif (Str (n ^ σ))).bind fun c => encrypt n c (combine (f 0).1 c + (f 0).2))
      (g := fun n f => (unif (Str (n ^ σ))).bind fun c => encrypt n c (combine (f 1).1 c + (f 1).2))
      fun f => (hides fun n => f n 0).trans (hides fun n => f n 1).symm
    refine .of_polynomially (Q := fun n S ε => ∀ k, n ^ i ≤ k → k ≤ n ^ (i + 1) →
      Circuits.classical.HasHintingCircuit 6 (n ^ σ) k S ε) all (fun _ _ _ _ _ h hS hε f => (h f).mono hS hε) ?_
    filter_upwards [runs, eventually_ge_atTop 2] with n runs hn S ε h k long short
    refine hasHintingCircuit_of_encryption ((Nat.le_div_iff_mul_le two_pos).2 ?_) short (encrypt n) (ordered n) runs
      fun f f' => by simpa using h fun b => if b = 0 then f else f'
    have hk : 0 < k := (Nat.pow_pos (by omega)).trans_le long
    have hM : n ≤ n ^ σ * k := (Nat.le_self_pow (by omega) n).trans (Nat.le_mul_of_pos_right _ hk)
    have outputs : n ^ σ * n ^ (i + 1) ≤ n ^ σ * k * (n ^ σ * k) := by
      rw [pow_succ, ← mul_assoc]
      exact Nat.mul_le_mul (Nat.mul_le_mul_left _ long) hM
    generalize n ^ σ * k = x at *
    have two := hn.trans hM
    have : 1 + n ^ σ * n ^ (i + 1) ≤ x * (x * x) := by linarith [Nat.mul_le_mul_right (x * x) two, Nat.mul_le_mul two two]
    exact (Nat.mul_le_mul (Nat.mul_le_mul hM (Nat.mul_le_mul hM this)) two).trans_eq (by ring)
  refine ((OnLogScale.forall_le one (B * σ * 2)).comparable (B * σ)).imp ?_
  filter_upwards [eventually_comparable (eventually_gt_atTop 0) (B * σ)] with N large S ε h
  obtain ⟨ℓ, below, above⟩ : ∃ ℓ, B * σ * ℓ ≤ N ∧ N < B * σ * (ℓ + 1) :=
    ⟨_, Nat.mul_div_le .., Nat.lt_mul_div_succ _ (Nat.mul_pos hB hσ)⟩
  have pos := large ℓ above.le
  have base : 1 < 2 ^ ℓ := Nat.one_lt_two_pow pos.ne'
  refine ⟨(2 ^ ℓ) ^ σ, ?_, Nat.one_lt_pow (by omega) base, fun k two hk => h ℓ above.le (Nat.log (2 ^ ℓ) k) ?_ k
    (Nat.pow_log_le_self _ (by omega)) (Nat.lt_pow_succ_log_self base k).le⟩
  · rw [← pow_mul]
    exact Nat.pow_le_pow_right two_pos ((Nat.le_div_iff_mul_le hB).2 (by linarith))
  · refine (Nat.pow_le_pow_iff_right base).1 (((Nat.pow_log_le_self _ (by omega)).trans hk).trans ?_)
    rw [← pow_mul]
    exact Nat.pow_le_pow_right two_pos (by linarith [Nat.le_mul_of_pos_right (B * σ) pos])

end BeyondAlekhnovich.MinRank
