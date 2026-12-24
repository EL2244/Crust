import EKEM.ChosenCiphertexts.Acceptance
import EKEM.ChosenCiphertexts.Embedding
import EKEM.ChosenCiphertexts.RandomKeys

/-! # With the real pads, the test reproduces the honest runs (Step 5, inequality (13.2))

An honest hash function is one in which a uniform code has been planted. The embedded key is then an honest key for that
code, and its challenges have the right law, because they do not show how the two lower codes were scrambled. -/

noncomputable section
namespace EKEM

variable {A : Program Query} {U T Q m : ℕ} (σ : Setup U) (i : Fin U)

theorem Setup.acceptance_move (M pk C₀ C₁) (g₀ g₁ : Mask n) (a : Isometries Block) :
    σ.acceptance A T m i uniformHalf ⟨M, pk, move g₀ a id C₀, move g₁ a id C₁⟩ =
      σ.acceptance A T m i uniformHalf ⟨M, pk, C₀, C₁⟩ := by
  simp only [acceptance, Embedded.source]
  rw [σ.keys_eq i M ⟨pk, C₀, C₁⟩]
  cases h : σ.keys i M ⟨pk, C₀, C₁⟩ with
  | none => rfl
  | some keys =>
    have same (j) : (if j = i then ⟨pk, move g₀ a id C₀, move g₁ a id C₁⟩ else keys j).pk = (keys j).pk ∧
        (if j = i then ⟨pk, move g₀ a id C₀, move g₁ a id C₁⟩ else keys j).challenge uniformHalf =
          (keys j).challenge uniformHalf := by
      split_ifs with eq
      · rw [eq, keys_self h]
        exact ⟨rfl, Source.challenge_move ..⟩
      · exact ⟨rfl, rfl⟩
    simp only [Option.map_some, Option.elim_some, simulations, same]

/-- Key generation with the mask `g` on a planted code. -/
theorem Setup.honest_le (asks : A.CostsAtMost queries Q) {M : FirstCode} (hM : Admissible M.1) (g : Mask n) :
    honestlyInterrupted A T m i σ.seed (Function.update σ.mask i g) (σ.hash i M) ≤
      (makeKey (σ.seed i) (graph M.1 M.2) g).elim 0 fun sk =>
        σ.acceptance A T m i uniformHalf ⟨M, sk.pk, graph M.1 M.2, graph sk.pk.T sk.pk.t⟩ := by
  rw [honestlyInterrupted]
  cases h : allSome fun j => honestSource (σ.hash i M) (σ.seed j) (Function.update σ.mask i g j) with
  | none => exact (elim_mem_unit _ fun _ => σ.acceptance_mem i asks ..).1
  | some keys =>
    rw [allSome_eq_some] at h
    have own := h i
    rw [honestSource, expand, Setup.hash, Function.update_self, Function.update_self, readMatrix_plant hM] at own
    obtain ⟨sk, made, eq⟩ : ∃ sk, makeKey (σ.seed i) (graph M.1 M.2) g = some sk ∧
        ⟨sk.pk, graph M.1 M.2, graph sk.pk.T sk.pk.t⟩ = keys i := by
      revert own
      cases readMatrix σ.pattern
      exacts [nofun, Option.map_eq_some_iff.1]
    have all : σ.keys i M ⟨sk.pk, graph M.1 M.2, graph sk.pk.T sk.pk.t⟩ = some keys := allSome_eq_some.2 fun j => by
      split_ifs with same
      · rw [same, eq]
      · rw [← h j, Function.update_of_ne same]
    simp only [made, Option.elim_some, acceptance, Embedded.source, all, le_rfl]

set_option exponentiation.threshold 1000 in
/-- **Inequality (13.2).** -/
theorem honest_le_test (hU : U ≤ 2 ^ 32) (asks : A.CostsAtMost queries Q) :
    (1 - 1 / 2 ^ 275) * (((randomString 512).iid (Fin U)).ex fun seed => (unif _).ex fun mask =>
      (randomOracle maxQuery).ex (honestlyInterrupted A T m i seed mask)) ≤
        ((hybrid 0).bind (test A T m i)).pr (· = true) + 1 / 2 ^ 900 := by
  have planted : (((randomString 512).iid (Fin U)).ex fun seed => (unif _).ex fun mask =>
      (randomOracle maxQuery).ex (honestlyInterrupted A T m i seed mask)) =
        (randomSetup U).ex fun σ => uniformFirst.ex fun M => (unif (Mask n)).ex fun g =>
          honestlyInterrupted A T m i σ.seed (Function.update σ.mask i g) (σ.hash i M) := by
    simp only [randomSetup, Law.ex_bind, Law.ex_map, Setup.hash, Law.ex_comm _ (unif (Mask n))]
    rw [Law.ex_comm (unif (Mask n))]
    refine Law.ex_congr _ fun seed => ?_
    rw [Law.ex_comm (unif (Mask n)), unif_pi, Law.ex_pi_update _ i]
    refine Law.ex_congr _ fun mask => Law.ex_congr _ fun g => ?_
    rw [ex_update (x := header 9 (seed i)) (by rw [length_header, maxQuery_def]; omega)]
    refine Law.ex_congr _ fun H => ?_
    rw [← ex_plant fun s =>
      honestlyInterrupted A T m i seed (Function.update mask i g) (Function.update H (header 9 (seed i)) s),
      randomValue, Law.ex_map]
  rw [planted, pr_test hU asks, ← sub_le_iff_le_add', ← Law.ex_const_mul, ← Law.ex_sub]
  refine Law.ex_le_const_support _ fun σ mem => ?_
  have length : (σ.seed i).length = 512 := by
    simp only [randomSetup, Law.mem_support_bind, Law.mem_support_map] at mem
    obtain ⟨seed, h, _, -, _, -, _, -, rfl⟩ := mem
    exact length_of_mem_randomString (Law.mem_support_pi.1 h i)
  have embedded := (uniformFirst.ex_mono_support fun M hM => (unif (Mask n)).ex_mono
    (σ.honest_le (T := T) (m := m) i asks (admissible_of_mem_uniformFirst hM))).trans
      (honest_le_embed_hybrid_zero length _ (fun e => (σ.acceptance_mem i asks _ e).1)
        (fun e => (σ.acceptance_mem i asks _ e).2) (σ.acceptance_move i))
  have sorted : (1 - 1 / 2 ^ 275) * (hybrid 0).ex (fun X =>
      (embed (σ.seed i) X).elim 0 (σ.acceptance A T m i uniformHalf)) ≤
      (hybrid 0).ex fun X => (embed (σ.seed i) X).elim 0 (σ.acceptance A T m i sortedHalf) := by
    rw [← Law.ex_const_mul]
    refine Law.ex_mono _ fun X => ?_
    obtain _ | e := embed (σ.seed i) X
    · exact (mul_zero _).le
    simp only [Option.elim_some, Setup.acceptance]
    obtain _ | keys := σ.keys i e.first e.source
    exacts [(mul_zero _).le, (simulations_inside hU keys _).ex fun S => (interrupted_mem asks i (.pure S)).1]
  linarith

end EKEM
