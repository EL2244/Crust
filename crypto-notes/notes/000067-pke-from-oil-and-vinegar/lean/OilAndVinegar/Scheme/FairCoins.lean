import OilAndVinegar.Scheme.Strings
import OilAndVinegar.Statements
import Shared.Cryptography.Approximate.Permutations
import Shared.Cryptography.PublicKey.Notions

/-!
# Encryption in the usual sense

The encryptions of both bits look uniform, so they look alike. And fair coins give field elements up to an exponentially
small error, which harms neither correctness nor security.
-/

noncomputable section
namespace OilAndVinegar
open Complexity Cryptography Filter

theorem hides_of_looksRandom {PK SK C : ℕ → Type} [∀ n, Bits (PK n)] [∀ n, Bits (C n)] [∀ n, Finite (PK n)]
    [∀ n, Nonempty (PK n)] [∀ n, Finite (C n)] [∀ n, Nonempty (C n)] {E : ∀ n, Encryption (PK n) (SK n) F2 (C n)}
    (random : ∀ b, LooksRandom fun n => (E n).view fun _ => b) : Polynomially fun n => (E n).Hides := by
  refine Polynomially.imp (Indistinguishable.trans (random 0) (Indistinguishable.symm (random 1)))
    (.of_forall fun n size ε alike b b' => ?_)
  have same (μ : Law (PK n × C n)) : μ ≈[size, ε] μ := (Indist.refl μ).mono le_rfl alike.nonneg
  rcases F2.eq_zero_or_one b with rfl | rfl <;> rcases F2.eq_zero_or_one b' with rfl | rfl
  exacts [same _, alike, alike.symm, same _]

theorem resists_chosen_plaintexts : ResistsChosenPlaintexts := fun _ _ _ _ _ _ _ _ _ _ random =>
  (hides_of_looksRandom random).of_reduces <| .linear (by monotonic) (by monotonic) (.const 2) (.const 1) (.const 2) <|
    .of_forall fun _ _ _ _ hides => by simpa using hides.cpa

/-- What can be drawn with field elements can be drawn to any precision with fair coins. -/
theorem PDraw.approx {α F : Type} {e : α → Tree} [Field F] [Fintype F] [Coded F] {Y : α → Type} [∀ a, Coded (Y a)]
    {μ : ∀ a, Law (Y a)} (h : PDraw e μ F) : PApprox e μ := by
  obtain ⟨coins, draw, _, _, eq⟩ := h
  obtain ⟨q, order⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_ne_zero (α := F))
  let element : Fin (q + 1) ≃ F := (Fintype.equivFinOfCardEq order).symm
  have letter : PUniform e fun _ => F := ⟨inferInstance, inferInstance,
    (PApprox.law (.fin (.const q)) (.of_finite element)).congr fun _ => (law_bijective element.bijective).symm⟩
  exact PApprox.congr (by ptime) eq

theorem fair_coins_suffice : FairCoinsSuffice := by
  rintro F _ _ _ _ _ ⟨p, s, c, E, uniform, correct, secure⟩
  obtain ⟨gen_drawn, enc_drawn, -⟩ := isUniform_iff.1 uniform
  -- The same scheme, with both distributions drawn from fair coins to within `1 / 2 ^ n`.
  obtain ⟨gen, gen_fair, gen_close⟩ := gen_drawn.approx.exists_sample (k := fun n => n) (by ptime)
  obtain ⟨encrypt, enc_fair, enc_close⟩ := enc_drawn.approx.exists_sample (k := fun input => input.1) (by ptime)
  let E' (n : ℕ) : Encryption _ _ F2 _ := ⟨gen n, fun key b => encrypt ⟨n, key, b⟩, (E n).dec⟩
  have close (n b) {Z : Type} (observe : _ → _ → Z) : Close (1 / 2 ^ n + 1 / 2 ^ n)
      ((E' n).gen.bind fun keys => ((E' n).enc keys.1 b).map (observe keys))
      ((E n).gen.bind fun keys => ((E n).enc keys.1 b).map (observe keys)) :=
    (gen_close n).bind_bind fun keys => (enc_close ⟨n, keys.1, b⟩).map _
  have tiny := (Negligible.inv_two_pow.add .inv_two_pow).polynomially
  have rarely_errs : Polynomially fun n _ ε => (E' n).Correct ε := tiny.imp <| .of_forall fun n _ ε le b => by
    have never : ((E n).gen.bind fun keys => ((E n).enc keys.1 b).map ((E n).dec keys.2)).pr (· ≠ some b) ≤ 0 :=
      (E n).gen.ex_le_const_support fun keys possible =>
        (Law.pr_eq_zero_iff.2 fun text encrypts => not_not.2 (correct n keys possible b text encrypts)).le
    exact ((close n b fun keys => (E n).dec keys.2).pr_le (· ≠ some b)).trans (by linarith)
  have hides : Polynomially fun n => (E' n).Hides := hides_of_looksRandom fun b =>
    (Indistinguishable.of_close tiny (.of_forall fun n => close n b fun keys text => (keys.1, text))).trans (secure b)
  -- The lengths of keys and ciphertexts are found by running the algorithms.
  obtain ⟨keys, some_keys, -⟩ := gen_fair.exists_ptime
  obtain ⟨text, some_text, -⟩ := (enc_fair.pull (fun n => ⟨n, (keys n).1, 0⟩)
    (PTime.ptree_ext (ι := fun n => (Fin (p n) → F) × F2) (some_keys.fst.pair (.const 0)))).exists_ptime
  have key_length : PTime enc p := .of_listed_fin some_keys.fst.listed
  have text_length : PTime enc c := .of_listed_fin some_text.listed
  exact .of_scheme (E := E') ⟨samplable_iff.2 gen_fair, ppt_iff.2 enc_fair, uniform.dec⟩ (rarely_errs.and hides)

end OilAndVinegar
