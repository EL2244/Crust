import ShallowCiphers.Imported.Eavesdropper
import ShallowCiphers.Oracle.BitFixing
import ShallowCiphers.Oracle.Helper
import ShallowCiphers.Oracle.RandomOracles
import ShallowCiphers.Oracle.SmallProtocols

/-! # Eavesdroppers for protocols that depend on the oracle

The theorem of Barak and Mahmoody is about one protocol, on average over the oracle. Our protocols are circuits that are
chosen after the oracle, so we need a union bound over all of them, and for that an exponentially small probability of
failure. Bit fixing provides it, if we allow one eavesdropper for each short list of answers of the oracle. The helper then
makes all these eavesdroppers small. -/

noncomputable section
namespace ShallowCiphers
open Complexity Cryptography Filter

/-- **One protocol.** For all but exponentially few oracles, the eavesdropper for some short list τ of answers leaves it an
advantage below 1/m. -/
theorem eavesdroppers_for_one {m n T : ℕ} {P : (Short m → F2) → Protocol (Str m) (Str m) (Str m) F2}
    (few : MakesFewQueries P n m) (pos : 0 < m) (enough : 42 * (n * m + m) ^ 2 * (2 * m) ≤ T) (j : ℕ) :
    ∃ eve : List (Short m × F2) → (Short m → F2) → List (Str m) → F2, (∀ τ seen, HasQueries (eve τ · seen) T) ∧
      (unif _).pr (fun ω => ∀ τ, τ.length ≤ j * (2 * T) → 1 / m ≤ advantageOver (P ω) (eve τ ω)) ≤
        (1 - 1 / (2 * m + 2)) ^ j := by
  have each (τ : List (Short m × F2)) : ∃ eve : (Short m → F2) → List (Str m) → F2,
      (∀ seen, HasQueries (eve · seen) T) ∧
        (Possible (unif _) τ → (given (unif _) τ).ex (fun ω => advantageOver (P ω) (eve ω)) ≤ 1 / (2 * m : ℕ)) := by
    by_cases possible : Possible (unif _) τ
    · obtain ⟨eve, queries, wins⟩ := barak_mahmoody few pos (k := 2 * m) (by omega) possible
      exact ⟨eve, fun seen => (queries seen).mono enough, fun _ => wins⟩
    · exact ⟨0, fun _ => .const 0, possible.elim⟩
  choose eve queries wins using each
  have honest : n * m + m ≤ T := le_trans (by nlinarith) ((Nat.le_mul_of_pos_right _ (by omega)).trans enough)
  refine ⟨eve, queries, bit_fixing (unif (Bool × Str m × Str m)) (T := 2 * T) (b := (1 + 1 / m) / 2)
    (sub_nonneg.2 (div_le_one_of_le₀ (by norm_cast; omega) (by positivity))) (by positivity) fun τ short possible => ?_⟩
  -- The test runs the protocol and tosses a coin. It then checks either that Bob is right or that Eve is wrong.
  let test (c : Bool × Str m × Str m) (ω : Short m → F2) : Prop :=
    cond c.1 (FindsKey (P ω) (P ω).keyB c.2) (¬FindsKey (P ω) (fun _ => eve τ ω) c.2)
  have accepts (ω) : (unif _).pr (test · ω) = (1 + advantageOver (P ω) (eve τ ω)) / 2 := by
    rw [pr_unif_prod, ex_unif_bool]
    simp only [test, Bool.cond_true, Bool.cond_false, Law.pr_not, advantageOver]
    ring
  refine ⟨test, ?_, fun ω bad => by grw [accepts, bad τ short], ?_⟩
  · rintro ⟨_ | _, s⟩
    exacts [((few.findsKey (fun _ => queries τ) s).map Not).mono (by omega), (few.findsKey few.keyB s).mono (by omega)]
  · simp only [accepts, Law.ex_div_const, Law.ex_add, Law.ex_const]
    grw [wins τ possible]
    exact le_of_eq (by push_cast; field)

namespace Oracle

/-- A short list is determined by its first N entries, some of which may be missing. -/
private theorem injective_entries (X : Type) (N : ℕ) :
    Function.Injective fun (τ : {τ : List X // τ.length ≤ N}) (i : Fin N) => τ.1[i.val]? := fun τ τ' same =>
  Subtype.ext (List.ext_getElem?' fun i lt => congrFun same ⟨i, lt.trans_le (max_le τ.2 τ'.2)⟩)

private theorem card_short (m : ℕ) : Nat.card (Short m) ≤ 2 ^ m := by
  simpa [Fin.sum_univ_eq_sum_range (2 ^ ·)] using (Nat.geomSum_lt le_rfl fun _ => Finset.mem_range.1).le

/-- **All protocols.** Whatever the helper H is, a list of 2^poly(m) eavesdroppers suffices: for all random parts but a
fraction 2^-m, every protocol of size m is broken by one of them. Only the short answers of H matter. -/
theorem eavesdroppers_for_all : ∀ᶠ m : ℕ in atTop, ∀ short : Short m → F2,
    ∃ (K : Type) (_ : Finite K) (eve : K → (Short m → F2) → List (Str m) → F2),
      Nat.card K ≤ 2 ^ m ^ 14 ∧ (∀ k seen, HasQueries (eve k · seen) (m ^ 6)) ∧ ∀ H : Oracle, H.below m = short →
        Rare (fun R => ∃ P : Protocol (Str m) (Str m) (Str m) F2,
          (join R H).Runs P ∧ ∀ k, 1 / m ≤ advantageOver P (eve k (R.below m))) (1 / 2 ^ m) := by
  have numbers : ∀ᶠ m : ℕ in atTop, 0 < m ∧ 42 * (m * m + m) ^ 2 * (2 * m) ≤ m ^ 6 ∧
      2 ^ m ^ 4 * (2 ^ m * 2 + 1) ^ (m ^ 6 * (2 * m ^ 6)) ≤ 2 ^ m ^ 14 ∧
      (2 ^ m ^ 4 : ℕ) * (1 - 1 / (2 * m + 2) : ℝ) ^ m ^ 6 ≤ 1 / 2 ^ m := by growth
  filter_upwards [numbers, SmallProtocol.card_le] with m ⟨pos, enough, lists, union⟩ protocols short
  choose eve queries rare using fun π : SmallProtocol m =>
    eavesdroppers_for_one (π.makesFewQueries (extend short)) pos (le_trans (by grw [π.1.is_le]) enough) (m ^ 6)
  have entries := injective_entries (Short m × F2) (m ^ 6 * (2 * m ^ 6))
  have := Finite.of_injective _ entries
  refine ⟨SmallProtocol m × {τ : List (Short m × F2) // τ.length ≤ m ^ 6 * (2 * m ^ 6)}, inferInstance,
    fun k => eve k.1 k.2, le_trans ?_ lists, fun k => queries k.1 k.2, ?_⟩
  · grw [Nat.card_prod, Nat.card_eq_fintype_card, protocols, Nat.card_le_card_of_injective _ entries, Nat.card_fun,
      Finite.card_option, Nat.card_prod, Nat.card_zmod, Nat.card_fin, card_short]
  rintro H rfl
  refine (Rare.of_below (Law.pr_exists_le_card_mul_const _ rare)).mono (fun R ⟨P, runs, secure⟩ => ?_) ?_
  · obtain ⟨π, same⟩ := runs.exists_smallProtocol
    exact ⟨π, fun τ short => by simpa only [join_below, same] using secure (π, ⟨τ, short⟩)⟩
  · exact le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 protocols)
      (pow_nonneg (sub_nonneg.2 (div_le_one_of_le₀ (by norm_cast; omega) (by positivity))) _)) union

/-- Some protocol of size m keeps an advantage of 1/m over every eavesdropper of size m^24. -/
def HasSecureProtocol (O : Oracle) (m : ℕ) : Prop := ∃ P : Protocol (Str m) (Str m) (Str m) F2, O.Runs P ∧
  ∀ eve, O.HasCirc (fun seen : Fin P.messages → Str m => eve (List.ofFn seen)) (m ^ 24) → 1 / m ≤ advantageOver P eve

theorem breaksAllProtocols_of {O : Oracle} (none : ∀ᶠ m in atTop, ¬O.HasSecureProtocol m) : O.BreaksAllProtocols := by
  refine ⟨24, none.mono fun m none P runs => ?_⟩
  by_contra! secure
  exact none ⟨P, runs, fun eve size => advantageOver_eq runs.coins eve ▸ le_sub_iff_add_le'.2 (secure _ size)⟩

end Oracle

/-- **Proposition 12.4(b).** With a suitable helper, it is rare that any protocol of size m is secure. -/
theorem protocols_are_rarely_secure :
    ∃ H, ∀ᶠ m in atTop, Oracle.Rare (fun R => (Oracle.join R H).HasSecureProtocol m) (1 / 2 ^ m) := by
  -- The parties may use the helper too, but only at lengths below m. Once these answers are fixed, one table at the
  -- length m^16 serves all their eavesdroppers.
  have one_size : ∀ᶠ m : ℕ in atTop, ∃ table : (Short m → F2) → Str (m ^ 16) → F2, ∀ H : Oracle,
      H.ask (m ^ 16) = table (H.below m) → Oracle.Rare (fun R => (Oracle.join R H).HasSecureProtocol m) (1 / 2 ^ m) := by
    filter_upwards [Oracle.eavesdroppers_for_all, Oracle.exists_helper_table] with m eavesdroppers helper
    choose K _ eve few queries rare using eavesdroppers
    choose table computes using fun short => helper (K short) (few short) (eve short) (queries short)
    exact ⟨table, fun H stored => (rare _ H rfl).mono
      (fun R ⟨P, runs, secure⟩ => ⟨P, runs, fun k => secure _ (computes _ R H stored k _ runs.short)⟩) le_rfl⟩
  obtain ⟨table, helps⟩ := skolem.1 one_size
  obtain ⟨H, stored⟩ := Oracle.exists_by_stages table (Nat.pow_left_strictMono (by decide))
  exact ⟨H, helps.mono fun m helps => helps H (stored m)⟩

end ShallowCiphers
