import Bridges.ThreeXors.Conclusions
import NashFromLpn.Assumptions.Companions
import Shared.Cryptography.Exponential
import ThreeXors.AnyPredicate
import ThreeXors.Pads
import ThreeXors.StandardLpn

/-!
# Lemma 10.4 and Theorem 10.5, from the Lean proof of Three XORs

That proof states its conclusion on encryption for each assumption. Its obfuscators with a common random string are built along
the way, so this file puts its steps together once more, with these obfuscators as the conclusion.

In this file, laws and polynomial time are the working versions of that proof, from the namespace `Pke`.
-/

set_option synthInstance.maxSize 4096
namespace NashFromLpn
open Pke Pke.GeneralProof Pke.Keys Pke.IndependentFactors Pke.WeakPrfs.Lin Pke.Schemes Unif

/-- The code from which the obfuscators at a scale `m > m₀` are computed in polynomial time. It has the length `O(2 ^ m)`. -/
noncomputable abbrev scaleCode (m₀ : ℕ) : {m // m₀ < m} → Unif.Tree := inp (m₀ < ·) ([·]) id

theorem ptime_scale {m₀ : ℕ} : PTime (scaleCode m₀) fun m => (m.1, 2 ^ m.1) := PTree.node PTree.self.fst.fst PTree.self.snd

/-- The obfuscators of Theorem 10.5(b), before they are turned into machines. -/
def ObfuscatorsAreComputed (Secure : ℕ → ℕ → Prop) : Prop := ∃ m₀, ObfI (scaleCode m₀) (·.1) (Secure ·.1)

theorem ObfuscatorsAreComputed.obfuscators {hardness : Hardness} {Secure : ℕ → ℕ → Prop} (h : ObfuscatorsAreComputed Secure)
    (secure : hardness.Holds Secure) : hardness.Obfuscators := by
  obtain ⟨m₀, computed⟩ := h
  obtain ⟨h, machines⟩ := obfuscates (Ok := (m₀ < ·)) (args := ([·])) (n := id) (m := id) (H := Secure) (k := 1)
    (fun m large => ⟨m₀.zero_le.trans_lt large, le_rfl, rfl, by simpa using m.lt_two_pow_self.le⟩) computed 0
  exact ⟨m₀, h, _, machines h le_rfl, secure.reduce (h + 1) 0 fun m _ β _ secure => secure m le_rfl _ (by grind)⟩

/-! ## LPN -/

/-- **Lemma 10.4** for LPN. The hypothesis of the construction holds in some setting `(W, j)`. -/
theorem hypothesis_of_lpn {hardness : Hardness} {κ c₀ q : ℕ} (large : Generic.Large κ c₀) (pos : 0 < q)
    (hard : ∀ C, hardness.Holds fun ζ => StandardLpn.Hard (2 ^ (q * ζ)) (2 ^ (C * ζ)) 1 (2 ^ ζ)) :
    ∃ W j, Generic.Setting c₀ W j ∧ hardness.Holds (HypI κ W j) := by
  obtain ⟨W, j, C, M, z₀, setting, hypothesis⟩ :=
    low_hyp lpnIn (listSt fitSt (rowsSt fitSt (formsSt fitSt))) lowPairSt voteSt padFnSt hintLpnSt large pos
  refine ⟨W, j, setting, (hard C).reduce (M + 1) z₀ fun z hz L hL hard => ?_⟩
  refine hypothesis (fun _ => 1) (2 ^ · - 1) z hz L hL fun ζ longer => ?_
  have rate : 2 ^ ζ - 1 + 1 = 2 ^ ζ := Nat.sub_add_cancel ζ.two_pow_pos
  exact ⟨by omega, lpnIn.1 _ _ _ _ _ (rate.symm ▸ hard ζ longer _ (by grind))⟩

theorem Hardness.LowNoiseLpn.obfuscators {hardness : Hardness} (hard : hardness.LowNoiseLpn) : hardness.Obfuscators := by
  obtain ⟨q, pos, hard⟩ := hard
  obtain ⟨c₀, a, large, -, construction⟩ := eng
  obtain ⟨W, j, setting, hypothesis⟩ := hypothesis_of_lpn large pos hard
  have arguments : PTime (scaleCode c₀) fun m => [W, j, m.1] := .cons (.const W) (.cons (.const j) (.cons ptime_scale.fst .nil))
  have time : PTime (scaleCode c₀) fun m => 2 ^ (U j ^ 2 * m.1) := ptime_scale.snd.two_pow_mul _
  -- Theorem 10.5 uses the hypothesis at the two scales `m` and `U m`.
  have computed : ObfuscatorsAreComputed fun m β => Both (W, j, m) (a * (β + U j ^ 2 * m)) :=
    ⟨c₀, construction.pull (fun m => ⟨(W, j, m.1), setting, m.2.le⟩) (arguments.pair time) (fun _ => rfl) fun _ _ both => both⟩
  have longer (m : ℕ) : m ≤ U j * m := Nat.le_mul_of_pos_left m (Nat.pow_pos j.two_pow_pos)
  exact computed.obfuscators <| hypothesis.reduce (a * (U j ^ 2 + 1)) 0 fun m _ β _ hypothesis =>
    ⟨hypothesis m le_rfl _ (by grind), hypothesis _ (longer m) _ (by grind)⟩

/-- **Lemma 10.4 and Theorem 10.5** for LPN. -/
theorem Hardness.LowNoiseLpn.schemes {hardness : Hardness} (hard : hardness.LowNoiseLpn) : hardness.Schemes := by
  refine ⟨?_, hard.obfuscators⟩
  obtain ⟨q, pos, hard⟩ := hard
  obtain ⟨C, gives⟩ := ThreeXors.lpn_at_inverse_polynomial_rate q pos
  obtain ⟨polynomial, subexponential⟩ := gives (fun _ => 1) (2 ^ ·) fun ζ _ => ⟨ζ.two_pow_pos, (one_mul _).le⟩
  match hardness, hard C with
  | .polynomial, hard =>
    exact Bridges.encryption_polynomial (polynomial fun i => ((hard i).mono fun _ h => h _ le_rfl).exists_forall_of_atTop).1
  | .subexponential, ⟨r, hr, hard⟩ =>
    have schemes := subexponential r hr (hard.mono fun _ h => h _ le_rfl).exists_forall_of_atTop
    exact (Bridges.encryption_exponential schemes.1).of_exponential

/-! ## Goldreich's function and sparse LPN

For these the Lean proof of Three XORs uses a second version of its hypothesis, `ThreeObjectsAt`, with other constants. -/

/-- **Theorem 10.5(b)** for that version. It supplies a compression scheme and a generator (`paired`), and these make
obfuscators for any numbers of inputs and gates (`obfFamily`). -/
theorem three_objects_give_obfuscators :
    ThreeObjectsGive fun (Secure : Subtype ObfuscatorsAreComputed) m β => ∀ β' ≤ β, Secure.1 m β' := by
  obtain ⟨E, hE, _, _, n, _, ℓ, J, L, _, ok, Q, _, _, _, _, _, _, _, _, _, _, _, X, G, _, k,
    ⟨hw, hn, hQ, tables, le, rows, cols, scale, hp, hJ, step⟩, rare, parts, choice⟩ := paired scaleU
  obtain ⟨i, _, _, _, O, time, good⟩ := obfFamily k hw hn hQ tables le rows cols scale hp hJ step
  refine ⟨E, hE, fun x => (choice (i + 1) x).imp fun _ choice j hj g two small => ?_⟩
  obtain ⟨C, Y, f, m₀, φ, hC, hY, hφ, choice⟩ := choice j hj g two small
  refine ⟨C, Y, ⟨fun m β => ok (φ m) ∧ β + i * n (φ m) < L (φ m), m₀, _, _, _, fun q => O (φ q.1, q.2),
    time.pull (fun q : {m // m₀ < m} × ℕ × ℕ => (φ q.1, q.2))
      (.node ((hφ.pull Subtype.val ptime_scale).pull Prod.fst PTree.self.fst) PTree.self.snd), ?correct⟩,
    f, m₀ + 1, hC, hY, ?secure⟩
  case secure =>
    intro m large β hβ objects β' le
    obtain ⟨-, longer, -, -, level⟩ := choice m (by omega)
    exact (level β hβ objects).imp_right fun _ => by grind
  rintro ⟨⟨m, large⟩, l, t⟩ (hl : l ≤ 2 ^ m) (ht : t ≤ 2 ^ m)
  obtain ⟨precise, -, big, few, -⟩ := choice m large.le
  have code : 2 * l + 2 * t + 5 ≤ 2 ^ (m + 3) := by have := m.lt_two_pow_self; rw [pow_add]; omega
  -- The obfuscators are correct, and nearly as secure as the two parts.
  replace good (S S' ε room) (secure : ∀ y (h : Q ⟨φ m, y⟩), (X ⟨_, h⟩).Secure S ε ∧ Pseudorandom S ε (G ⟨_, h⟩)) :=
    (good (φ m, l, t) (ℓ (φ m)) S S' ε (rare _) room fun y h =>
      let ⟨correct, pos, compressing, _⟩ := parts ⟨_, h⟩
      ⟨(Nat.add_le_add_left code _).trans (big y), le_trans ((Nat.pow_le_pow_right (by omega) i.le_succ).trans
        (Nat.pow_le_pow_left (Nat.add_le_add_left code _) _)) (few y h), correct, pos, compressing, secure y h⟩).mono
      le_rfl le_rfl (three_le (show 2 ^ m + 2 ≤ J (φ m) by omega))
  by_cases assumed : ok (φ m) ∧ i * n (φ m) < L (φ m)
  · obtain ⟨best, level⟩ := Nat.exists_eq_add_of_lt assumed.2
    refine le_trans (Pke.Law.pr_mono _ fun y => mt fun fine => ⟨fine.1, fun β ⟨_, le⟩ => ?_⟩)
      (good (2 ^ L (φ m)) (2 ^ best) (lv (L (φ m))) ?_ fun y h => (parts ⟨_, h⟩).2.2.2 assumed.1)
    · dsimp only at le
      exact hides_le fine.2 (Nat.pow_le_pow_right two_pos (by omega))
        (mul_le_mul_of_nonneg_left (loss_lv (x := i * n (φ m)) (L := L (φ m)) le_rfl le.le) (by positivity))
    · rw [level, add_assoc, pow_add, mul_comm]
      exact Nat.mul_le_mul_left _ (Nat.pow_lt_pow_right one_lt_two best.lt_succ_self)
  · refine le_trans (Pke.Law.pr_mono _ fun y => mt fun fine => ⟨fine.1, fun β secure => ?_⟩)
      (good _ 0 1 le_rfl fun y h => ⟨⟨indist_one _ _ _, fun _ _ _ _ => indist_one _ _ _⟩, indist_one _ _ _⟩)
    exact absurd (secure.imp_right (Nat.le_add_left ..).trans_lt) assumed

open NoisyParity in
/-- **Lemma 10.4** for noisy parities, followed by Theorem 10.5(b). -/
theorem obfuscators_of_parities : FromNoisyGenerators Hardness.polynomial.Obfuscators Hardness.subexponential.Obfuscators :=
  NoisyParity.rows inSt wireSt (sharpSt cutSt) (hintFinSt walkSt levelSt cutSt testSt sortSt lockSt genSt) <|
    fromSrc (NoisyParity.core _root_.Pads.one_lookup (gameSt Halving.startSt Halving.halveSt Halving.roundsSt)
        (Halving.playersSt Halving.startSt Halving.halveSt Halving.roundsSt)
        (chainSt walkSt levelSt stepSt) baseSt roundSt (padSt errSt) decSt three_objects_give_obfuscators)
      (fun Secure secure => Secure.2.obfuscators fun i => Filter.eventually_atTop.2 (secure i))
      fun Secure r N pos secure => Secure.2.obfuscators ⟨r, pos, Filter.eventually_atTop.2 ⟨N, secure⟩⟩

open ThreeXors NoisyPredicate in
/-- **Lemma 10.4 and Theorem 10.5** for Goldreich's function and sparse LPN. Whatever follows from noisy parities follows from any
predicate. -/
theorem Hardness.SomePredicateHides.schemes {hardness : Hardness} (hard : hardness.SomePredicateHides) : hardness.Schemes := by
  obtain ⟨k, d, a, b, P, pos, rate, varies, hard⟩ := hard
  have encryption := any_predicate_gives_schemes.2.1 k d a b P pos rate varies
  have obfuscators := (parities_suffice _ _ obfuscators_of_parities.1).2.1 k d a b P pos rate varies
  have hidden {L : ℕ → ℕ → Prop} (h : ∀ᶠ u in .atTop, ∀ j, L u j → HidesSecret (noisy P a b) d u j) :
      KeyHidden (noisy P a b) d (fun _ => 2) L :=
    h.exists_forall_of_atTop.imp fun _ h u large j allowed C small => (h u large j allowed C small).trans (by norm_num)
  match hardness, hard with
  | .polynomial, hard =>
    exact ⟨Bridges.encryption_polynomial (encryption.1 fun i => hidden (hard i)), obfuscators.1 fun i => hidden (hard i)⟩
  | .subexponential, ⟨r, hr, hard⟩ =>
    exact ⟨(Bridges.encryption_exponential (encryption.2 r hr (hidden hard)).2.2).of_exponential,
      obfuscators.2 r hr (hidden hard)⟩

end NashFromLpn
