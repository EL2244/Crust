import WhiteBox.Protocols.Batch

/-!
# Taking Alice's place (Lemma 6.1)

Any input that passes through Alice's addresses is as good as hers. So a generator can be secure only if such inputs are
hard to sample.
-/

set_option synthInstance.maxSize 1000

noncomputable section
namespace WhiteBox
open Complexity Cryptography Filter

section
variable {p : Params}

/-- A uniform input that is consistent with the addresses `c` and the entries `s`. -/
def consistentInput (P : Rounds p) (i : Target p) (c : Addresses p) (s : Entries p) : Law (Block p) :=
  (unif (Block p)).cond (sent P i.table s · = c)

namespace Generator
variable (G : Generator p)

/-- The input with which an eavesdropper stands in for Alice. -/
def standIn : G.Transcript → Law (Block p) := fun (W, r, c, s, _) => consistentInput (G.round W) (targetOf r) c s

/-- The eavesdropper `Eve*`. -/
def impostor (τ : G.Transcript) : Law F2 := (G.standIn τ).map (G.aliceOutput · τ)

/-- The addresses that Alice gets to announce. -/
def announced (x : G.Execution) : Addresses p := first ((targetOf x.1.2).table + 1) x.2

/-- In a real execution, the input of `Eve*` is drawn as Alice's is, given the addresses. -/
theorem standIn_execute (b : G.BobCoins) (v : Block p) : G.standIn (G.transcript (G.execute (b, v))) =
    (unif (Block p)).cond fun v' => G.announced (G.execute (b, v')) = G.announced (G.execute (b, v)) :=
  congrArg (unif _).cond (funext fun _ => propext (sent_eq_iff ..))

/-- **Lemma 6.1.** In a real execution, `Eve*` errs with probability at most `η`. -/
theorem impostor_errs : ((law G.execute).ex fun x => (G.impostor (G.transcript x)).pr (· ≠ G.bobOutput x)) ≤ G.error := by
  refine le_of_eq_of_le ?_ G.pr_outputs_differ
  rw [ex_law, ex_unif_pair, pr_unif_prod]
  refine Law.ex_congr _ fun b => ?_
  let addresses (v : Block p) : Addresses p := G.announced (G.execute (b, v))
  conv_rhs => rw [← (unif (Block p)).map_bind_cond addresses]
  refine (unif (Block p)).ex_congr fun v => ?_
  rw [impostor, standIn_execute, Law.pr_map]
  refine Law.pr_congr_support _ fun v' possible => ?_
  have consistent : addresses v' = addresses v :=
    ((Law.mem_support_cond (pr_unif_pos (E := (addresses · = addresses v)) ⟨v, rfl⟩)).1 possible).2
  simp only [addresses, announced, execute, first_eq_iff, Nat.lt_add_one_iff] at consistent ⊢
  rw [G.transcript_congr consistent, G.bobOutput_congr consistent, ne_comm]

end Generator
end

/-- **Section 6.1.** A generator is not secure if consistent inputs can be sampled to any inverse-polynomial precision. -/
theorem Generator.not_isSecure_of_sampler {s : Setting} {p : ℕ → Params} {G : ∀ t, Generator (p t)}
    (efficient : IsEfficient s G)
    (sampler : ∀ c : ℕ, ∃ S : ∀ t, (G t).Transcript → Law (Block (p t)),
      Sample (ext enc fun t => (G t).Transcript) (fun x => S x.1 x.2) s.hostile ∧ ∀ t > 0,
        ((law (G t).execute).ex fun x => statDist (S t ((G t).transcript x)) ((G t).standIn ((G t).transcript x))) ≤
          1 / t ^ c) :
    ¬IsSecure s G := by
  intro secure
  have hG := efficient.hostile
  obtain ⟨d, hard⟩ := secure.real_is_hard efficient
  obtain ⟨S, hS, close⟩ := sampler (d + 1)
  obtain ⟨t, bounded, correct, large⟩ := ((hard (fun t τ => (S t τ).map ((G t).aliceOutput · τ)) (by relative)).and
    ((secure.correct.abs_le_inv_pow (d + 1)).and (eventually_ge_atTop 3))).exists
  have errs := (law (G t).execute).ex_mono fun x =>
    ((close_statDist (S t ((G t).transcript x)) ((G t).standIn ((G t).transcript x))).map
      ((G t).aliceOutput · ((G t).transcript x))).pr_le (· ≠ (G t).bobOutput x)
  rw [Law.ex_add] at errs
  replace errs := errs.trans (add_le_add ((G t).impostor_errs.trans ((le_abs_self _).trans correct)) (close t (by omega)))
  simp only [Law.pr_not, Law.ex_sub, Law.ex_const] at errs
  have three : (3 : ℝ) ≤ t := by exact_mod_cast large
  have pos : (0 : ℝ) < 1 / t ^ d := by positivity
  have third : (1 / t ^ (d + 1) : ℝ) ≤ 1 / t ^ d / 3 := by rw [pow_succ, ← div_div]; gcongr
  rw [success, Law.ex_map, Nat.cast_pow] at bounded
  linarith

end WhiteBox
