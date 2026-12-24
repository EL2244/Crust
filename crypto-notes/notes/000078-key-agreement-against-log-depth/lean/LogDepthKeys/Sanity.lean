import LogDepthKeys.ModelTests
import LogDepthKeys.Classes.Security
import LogDepthKeys.Protocol.Exchange
import LogDepthKeys.Affine.Consequences
import LogDepthKeys.Puzzle.Statement
import LogDepthKeys.Programs.Determinant
import Shared.Probability.RandomLinear

/-!
# The definitions on other objects

Each statement has several parts. Here are small protocols, puzzles and encodings that meet some of the parts and fail
the others, and the usual variants of the eavesdroppers.
-/

noncomputable section

namespace LogDepthKeys.Sanity

open Complexity Filter Finset Matrix Real

theorem one_div_pow_le_half {n : ℕ} (hn : 2 ≤ n) : (1 / n ^ 1 : ℝ) ≤ 1 / 2 := by
  rw [pow_one]
  exact one_div_le_one_div_of_le two_pos (mod_cast hn)

theorem eventually_error_lt : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (-logb 2 n / 2) ≤ 1 / 4 := by
  filter_upwards [eventually_ge_atTop 4] with n hn
  have four : (4 : ℝ) ≤ n := mod_cast hn
  have two : 2 ≤ logb 2 n := (le_logb_iff_rpow_le one_lt_two (by linarith)).2 (by norm_num; exact_mod_cast hn)
  calc _ ≤ (n : ℝ) ^ (-1 : ℝ) := rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    _ ≤ _ := by rw [rpow_neg_one, ← one_div]; exact one_div_le_one_div_of_le (by norm_num) four

theorem advantage_of_reads {Ω T : Type} [Finite Ω] [Nonempty Ω] {X : Ω → T × F2} {E : T → F2}
    (h : ∀ ω, E (X ω).1 = (X ω).2) : advantage (law X) E = 1 / 2 := by
  rw [advantage, pr_law, Law.pr_eq_one _ h]
  norm_num

/-- A key that a formula of depth `log n` reads off the string is not hidden. -/
theorem not_hidden_of_read {ℓ : ℕ → ℕ} {μ : ∀ n, Law (Str (ℓ n) × F2)} {I : Set ℕ} (infinite : I.Infinite)
    (read : ∀ᶠ n : ℕ in atTop, ∃ E, HasCircuitOfDepth E (logb 2 n) ∧ advantage (μ n) E = 1 / 2) :
    ¬HiddenFromNC1 μ I := fun hidden => by
  obtain ⟨n, mem, fails, ⟨E, shallow, wins⟩, hn⟩ :=
    ((Nat.frequently_atTop_iff_infinite.2 infinite).and_eventually
      ((hidden 1).and (read.and (eventually_ge_atTop 2)))).exists
  have := fails mem E (by simpa using shallow)
  linarith [one_div_pow_le_half hn]

/-! ## A key that is sent in the clear -/

/-- Alice sends her coin, which is the key, and Bob copies it. -/
abbrev inTheClear : Protocol where
  coins := 1
  length := 1
  messages := 1
  circuit :=
    { size := 1
      gate _ := ⟨1, fun x => x 0⟩
      arg _ _ := .input 0
      out
        | .inr .bob => .gate 0
        | _ => .input 0
      acyclic := nofun }
  binary _ := one_le_two
  turn
    | .gate _ => 1
    | _ => 0
  party t := if t = 0 then .alice else .bob
  reads_past _ _ := Nat.zero_le _
  reads_known _ _ := .inr ⟨0, rfl⟩
  turn_lt _ := Nat.one_pos
  own_output
    | .alice => rfl
    | .bob => rfl

theorem run_inTheClear (r : Str 1) (k : Fin 1 ⊕ Party) : run inTheClear.circuit r k = r 0 := by
  have value : inTheClear.circuit.eval (fun i => r i = 1) k = decide (r 0 = 1) := by
    obtain _ | _ | _ := k
    exacts [rfl, rfl, inTheClear.circuit.value_eq _ _]
  rw [run, value]
  exact F2.ofBool_toBool (r 0)

theorem session_inTheClear : inTheClear.session = law fun r : Str 1 => (fun _ => r 0, r 0) :=
  law_congr fun r => Prod.ext (funext fun i => run_inTheClear r (.inl i)) (run_inTheClear r (.inr .alice))

theorem advantage_inTheClear : advantage inTheClear.session (· 0) = 1 / 2 :=
  session_inTheClear ▸ advantage_of_reads fun _ => rfl

/-- Sending the key meets parts (a) and (c) of Theorem 1.1. It meets part (b) only if the assumption is false. -/
theorem inTheClear_iff : (IsLogDepthKeyAgreement fun _ => inTheClear) ↔ ¬Separation := by
  have read : HasCircuit (fun y : Str 1 => y 0) 2 0 := by simpa using (HasDepth.coord (d := 0) (0 : Fin 1)).hasCircuit
  refine ⟨fun h separation => ?_, fun collapse => ⟨⟨2, ?_⟩, fun h => (collapse h).elim, ⟨1, ?_⟩⟩⟩
  · obtain ⟨I, infinite, hidden⟩ := h.secure separation
    exact not_hidden_of_read infinite (.of_forall fun n =>
      ⟨_, ⟨2, read.mono le_rfl (logb_two_natCast_nonneg n)⟩, advantage_inTheClear⟩) hidden
  · filter_upwards [eventually_ge_atTop 2] with n hn
    have one : 1 ≤ logb 2 n := one_le_logb one_lt_two (mod_cast hn)
    refine ⟨show 3 ≤ n ^ 2 by nlinarith,
      ⟨inTheClear.turn, ⟨fun _ => ⟨Nat.one_pos, fun _ => Nat.one_pos⟩, fun _ _ => id⟩, fun w => ?_⟩, ?_, ?_⟩
    · have : inTheClear.turn w ≤ 1 := by cases w <;> simp [inTheClear]
      have : (inTheClear.turn w : ℝ) ≤ 1 := mod_cast this
      push_cast
      linarith
    · have := one_le_rpow one (by norm_num : (0 : ℝ) ≤ 0.01)
      change ((1 : ℕ) : ℝ) ≤ _
      push_cast
      linarith
    · rw [Protocol.error, Law.pr_eq_zero _ fun r h => h ((run_inTheClear r _).trans (run_inTheClear r _).symm)]
      positivity
  · filter_upwards [eventually_ge_atTop 2] with n hn
    refine ⟨_, read.mono (by simpa using hn) (by positivity), ?_⟩
    rw [advantage_inTheClear]
    exact sub_le_self _ (by positivity)

/-- An affine function agrees with the inner product hardly more than half of the time. -/
theorem pr_innerProduct_eq_le {n : ℕ} (a b : Str n) (c : F2) :
    ((unif (Str n × Str n)).pr fun z => a ⬝ᵥ z.1 + b ⬝ᵥ z.2 + c = z.1 ⬝ᵥ z.2) ≤ 1 / 2 + 1 / 2 ^ n := by
  have each (x : Str n) :
      ((unif (Str n)).pr fun y => a ⬝ᵥ x + b ⬝ᵥ y + c = x ⬝ᵥ y) ≤ 1 / 2 + if x = b then 1 else 0 := by
    split_ifs with h
    · linarith [(unif (Str n)).pr_le_one fun y => a ⬝ᵥ x + b ⬝ᵥ y + c = x ⬝ᵥ y]
    · have solve : ∀ p q c s : F2, p + q + c = s ↔ s - q = p + c := by decide
      have := pr_eq_of_unif (law_dotProduct (sub_ne_zero.2 h)) (a ⬝ᵥ x + c)
      simp only [solve, ← sub_dotProduct, this]
      norm_num
  rw [pr_unif_prod]
  refine ((unif _).ex_mono each).trans_eq ?_
  rw [Law.ex_add, Law.ex_const, ← Law.pr_eq, pr_unif_eq]
  simp

/-- So the inner product is not the majority of few affine functions. -/
theorem two_pow_le_of_majority {n m : ℕ} (hn : 2 ≤ n) (a b : Fin m → Str n) (c : Fin m → F2)
    (h : ∀ x y : Str n, x ⬝ᵥ y = majority fun i => a i ⬝ᵥ x + b i ⬝ᵥ y + c i) : (2 : ℝ) ^ n ≤ 8 * m := by
  classical
  let Agree (i : Fin m) (z : Str n × Str n) : Prop := a i ⬝ᵥ z.1 + b i ⬝ᵥ z.2 + c i = z.1 ⬝ᵥ z.2
  have votes (z : Str n × Str n) : (m : ℝ) + 1 - (if 0 = z.1 ⬝ᵥ z.2 then 1 else 0) ≤ 2 * #{i | Agree i z} := by
    have total := card_filter_add_card_filter_not (s := (univ : Finset (Fin m)))
      fun i => a i ⬝ᵥ z.1 + b i ⬝ᵥ z.2 + c i = 1
    rw [card_univ, Fintype.card_fin] at total
    have value := h z.1 z.2
    rw [majority, Fintype.card_fin] at value
    split_ifs at value with many
    · simp only [Agree, value, zero_ne_one, ite_false, sub_zero]
      exact_mod_cast many
    · simp only [Agree, value, ite_true, add_sub_cancel_right, ← F2.ne_one_iff]
      exact_mod_cast (by omega)
  have mean := (unif (Str n × Str n)).ex_mono votes
  rw [Law.ex_sub, Law.ex_const, Law.ex_const_mul, Law.ex_card_filter, ← Law.pr_eq] at mean
  have zero := pr_innerProduct_eq_le (n := n) 0 0 0
  simp only [zero_dotProduct, add_zero] at zero
  have all := sum_le_sum fun i (_ : i ∈ univ) => pr_innerProduct_eq_le (a i) (b i) (c i)
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at all
  have small : (1 / 2 ^ n : ℝ) ≤ 1 / 4 :=
    one_div_le_one_div_of_le (by norm_num) (le_trans (by norm_num) (pow_le_pow_right₀ one_le_two hn))
  have many : (1 / 8 : ℝ) ≤ m * (1 / 2 ^ n) := by linarith
  rw [mul_one_div, le_div_iff₀ (by positivity)] at many
  linarith

/-- Whether or not the assumption holds, sending the key fails `HandlesAllCases`: the inner product is in `NC¹`, and
does not reduce to reading a bit. -/
theorem not_handlesAllCases_inTheClear {c : ℝ} (hc : 0 < c) : ¬HandlesAllCases c fun _ => inTheClear := fun h => by
  let g : Family := ⟨fun n => n + n, fun n z => (z ∘ Fin.castAdd n) ⬝ᵥ (z ∘ Fin.natAdd n)⟩
  have mem : g ∈ Family.NC (1 + c) := by
    refine ⟨3, (eventually_ge_atTop 4).mono fun n hn => ?_⟩
    have formula : HasDepth (coords _) (0 + 1 + (Nat.log 2 n + 1)) (g.fn n) :=
      .sum_univ ((Fintype.card_fin n).trans_le (Nat.lt_pow_succ_log_self one_lt_two n).le)
        fun _ => (HasDepth.coord _).mul (.coord _)
    have one : 1 ≤ logb 2 n := one_le_logb one_lt_two (mod_cast (by omega))
    refine formula.hasCircuit.mono ?_ ?_
    · have := Nat.pow_log_le_self 2 (by omega : n ≠ 0)
      have : 4 * 4 * n ≤ n ^ 3 := (Nat.mul_le_mul_right n (Nat.mul_le_mul hn hn)).trans_eq (by ring)
      simp only [g, Fintype.card_fin, pow_add]
      omega
    · have := self_le_rpow_of_one_le one (by linarith : 1 ≤ 1 + c)
      push_cast
      linarith [natLog_two_le_logb n]
  obtain ⟨C, reduces⟩ := h.reduces (fun _ y => y 0) 1
    ((eventually_ge_atTop 2).mono fun n hn => advantage_inTheClear ▸ one_div_pow_le_half hn) g mem
  have large : ∀ᶠ n : ℕ in atTop, (8 * n ^ C : ℝ) < 2 ^ n := by growth
  obtain ⟨n, ⟨-, _, -, m, hm, A, b, γ, same⟩, large, hn⟩ := (reduces.and (large.and (eventually_ge_atTop 2))).exists
  have := two_pow_le_of_majority hn (fun i => A i 0 ∘ Fin.castAdd n) (fun i => A i 0 ∘ Fin.natAdd n)
    (fun i => b i 0 + γ i) fun x y => by
      simpa only [g, Function.comp_def, Pi.add_apply, mulVec, dotProduct, Fin.sum_univ_add, Fin.append_left,
        Fin.append_right, add_assoc] using same (Fin.append x y)
  have : (m : ℝ) ≤ n ^ C := mod_cast hm
  linarith

/-! ## A key that is never shared -/

/-- Nothing is sent, and each party outputs a coin of its own. -/
abbrev apart : Protocol where
  coins := 2
  length := 0
  messages := 0
  circuit :=
    { size := 0
      gate := Fin.elim0
      arg j := j.elim0
      out
        | .inr .bob => .input 1
        | _ => .input 0
      acyclic j := j.elim0 }
  binary j := j.elim0
  turn
    | .input c => c
    | _ => 0
  party t := if t = 0 then .alice else .bob
  reads_past j := j.elim0
  reads_known j := j.elim0
  turn_lt i := i.elim0
  own_output
    | .alice => rfl
    | .bob => rfl

theorem session_apart : apart.session = law fun γ : F2 => (0, γ) := by
  have first : (law fun r : Str 2 => r 0) = unif F2 :=
    law_of_surjective (Pi.evalAddMonoidHom (fun _ : Fin 2 => F2) 0) fun b => ⟨fun _ => b, rfl⟩
  exact (law_congr fun r => Prod.ext (Subsingleton.elim (α := Str 0) _ _) (F2.ofBool_toBool (r 0))).trans
    (law_comp first _)

theorem advantage_apart (E : Str 0 → F2) : advantage apart.session E = 0 := by
  rw [advantage, session_apart, pr_law, Law.pr_congr (F := (· = E 0)) _ fun _ => eq_comm, pr_unif_eq]
  simp

/-- Sending nothing hides the key at all sizes, and fails part (a) of Theorem 1.1: the outputs differ too often. -/
theorem apart_hides_and_errs :
    HiddenFromNC1 (fun _ => apart.session) Set.univ ∧ 1 / 2 ≤ apart.error ∧ ¬IsLogDepthKeyAgreement fun _ => apart := by
  have errs : 1 / 2 ≤ apart.error := by
    obtain ⟨E, wins⟩ := unbounded_eavesdropper_wins apart
    linarith [advantage_apart E]
  refine ⟨fun K => (eventually_ge_atTop 1).mono fun n hn _ E _ => ?_, errs, fun h => ?_⟩
  · rw [advantage_apart]
    positivity
  · obtain ⟨C, efficient⟩ := h.efficient
    obtain ⟨n, ⟨-, -, -, error⟩, small⟩ := (efficient.and eventually_error_lt).exists
    linarith

/-! ## Disguises -/

/-- A key that has nothing to do with the transcript disguises every function. So part (b) of Theorem 6.1 has its force
together with part (a). -/
theorem disguises_apart {ℓ : ℕ} (f : Str ℓ → F2) : Disguises apart.session f 0 :=
  ⟨law fun γ : F2 => (0, 0, γ), fun z => .of_eq (by
    rw [session_apart, ← law_comp (law_add_left (f z)) fun γ : F2 => ((0 : Str 0), γ)]
    exact law_congr fun γ => Prod.ext (Subsingleton.elim (α := Str 0) _ _) rfl) le_rfl⟩

/-- A key in the clear disguises the sum of two bits. -/
theorem disguises_sum : Disguises inTheClear.session (fun z : Str 2 => z 0 + z 1) 0 :=
  ⟨law fun r : Str 1 => (of fun _ _ => 1, fun _ => r 0, r 0), fun z => .of_eq (by
    rw [session_inTheClear, ← law_comp (law_add_left fun _ => z 0 + z 1) fun r : Str 1 => (fun _ : Fin 1 => r 0, r 0)]
    exact law_congr fun r => Prod.ext (funext fun _ => by simp [mulVec, dotProduct]) rfl) le_rfl⟩

/-- It does not disguise their product. -/
theorem not_disguises_product {ε : ℝ} (hε : ε < 1 / 4) :
    ¬Disguises inTheClear.session (fun z : Str 2 => z 0 * z 1) ε := by
  rintro ⟨ν, close⟩
  have wrong (z : Str 2) : (ν.pr fun p => (p.1 *ᵥ z + p.2.1) 0 ≠ z 0 * z 1 + p.2.2) ≤ ε := by
    have := (close z).pr_le fun s => s.1 0 ≠ s.2
    rw [session_inTheClear, pr_law] at this
    simpa using this
  obtain ⟨⟨A, b, γ⟩, right⟩ := ν.exists_forall_not ((sum_le_sum fun z _ => wrong z).trans_lt (by simp; linarith))
  have affine : ∀ p q b γ : F2, ¬∀ x y : F2, p * x + q * y + b = x * y + γ := by decide
  exact affine (A 0 0) (A 0 1) (b 0) γ fun x y => by
    simpa [mulVec, dotProduct] using right ![x, y]

/-! ## Eavesdroppers and classes -/

/-- An eavesdropper gains nothing from tossing coins or from being wrong more often than right. -/
theorem hidden_from_coins {ℓ : ℕ → ℕ} {μ : ∀ n, Law (Str (ℓ n) × F2)} {I : Set ℕ} (hidden : HiddenFromNC1 μ I) (K : ℕ) :
    ∀ᶠ n : ℕ in atTop, n ∈ I → ∀ (m : ℕ) (E : (Fin (ℓ n) ⊕ Fin m → F2) → F2), HasCircuitOfDepth E (K * logb 2 n) →
      |(((μ n).prod (unif (Str m))).pr fun s => E (Sum.elim s.1.1 s.2) = s.1.2) - 1 / 2| < 1 / n ^ K := by
  filter_upwards [hidden (K + 1), eventually_ge_atTop 2] with n fails hn mem m E shallow
  have one : 1 ≤ logb 2 n := one_le_logb one_lt_two (mod_cast hn)
  have fixed (r : Str m) (c : F2) : advantage (μ n) (fun y => E (Sum.elim y r) + c) < 1 / n ^ (K + 1) := by
    refine fails mem _ (hasCircuitOfDepth_iff.2 ((((hasCircuitOfDepth_iff.1 shallow).apply (e := 0)
      (a := fun y => Sum.elim y r) fun | .inl i => .coord i | .inr j => .const (r j)).add (.const c)).mono ?_))
    rw [zero_add, ← Nat.floor_add_one (by positivity)]
    exact Nat.floor_le_floor (by push_cast; linarith)
  have smaller : (1 / n ^ (K + 1) : ℝ) ≤ 1 / n ^ K :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (mod_cast (by omega)) K.le_succ)
  have each (r : Str m) : |((μ n).pr fun s => E (Sum.elim s.1 r) = s.2) - 1 / 2| < 1 / n ^ K := by
    have right := fixed r 0
    have wrong := fixed r 1
    have flip : ∀ a b : F2, a + 1 = b ↔ ¬a = b := by decide
    simp only [advantage, add_zero, flip, Law.pr_not] at right wrong
    exact abs_lt.2 ⟨by linarith, by linarith⟩
  rw [Law.pr_prod']
  obtain ⟨r, below⟩ := (unif (Str m)).exists_le_ex fun r => (μ n).pr fun s => E (Sum.elim s.1 r) = s.2
  obtain ⟨r', above⟩ := (unif (Str m)).exists_ex_le fun r => (μ n).pr fun s => E (Sum.elim s.1 r) = s.2
  exact abs_lt.2 ⟨by linarith [(abs_lt.1 (each r)).1], by linarith [(abs_lt.1 (each r')).2]⟩

/-- The same holds for guessing wrong in Theorem 6.2, since a closed class can negate at any sizes. -/
theorem infinitelyOftenSecure_abs {P : ℕ → Protocol} {𝒞 : Set Family} (hP : IsLogDepthKeyAgreement P)
    (closed : ClosedUnderReductions 𝒞) (secure : InfinitelyOftenSecure P 𝒞) (E : ∀ n, Str (P n).length → F2)
    (hE : Family.mk _ E ∈ 𝒞) (K : ℕ) : ∃ᶠ n : ℕ in atTop, |advantage (P n).session (E n)| < 1 / n ^ K := by
  let γ (n : ℕ) : F2 := if advantage (P n).session (E n) < 0 then 1 else 0
  obtain ⟨C, efficient⟩ := hP.efficient
  have mem : Family.mk _ (fun n y => E n y + γ n) ∈ 𝒞 := by
    refine closed _ hE _ ⟨C + 1, ?_⟩
    filter_upwards [efficient, eventually_ge_atTop 1] with n ⟨size, _⟩ hn
    have single (b : F2) : majority (fun _ : Fin 1 => b) = b := majority_eq_of_card_lt (by simp)
    exact ⟨((Nat.le_add_left _ _).trans size).trans (Nat.pow_le_pow_right hn C.le_succ), n,
      Nat.le_self_pow (by omega) n, 1, Nat.one_le_pow _ _ hn, fun _ => 1, 0, fun _ => γ n, fun z => by simp [single]⟩
  refine (secure _ mem K).mono fun n fails => lt_of_eq_of_lt ?_ fails
  have flip : ∀ a b : F2, a + 1 = b ↔ ¬a = b := by decide
  by_cases h : advantage (P n).session (E n) < 0
  · rw [abs_of_neg h]
    simp only [γ, ite_eq_left h]
    simp only [advantage, flip, Law.pr_not]
    ring
  · simp only [γ, ite_eq_right h, add_zero, abs_of_nonneg (not_lt.1 h)]

/-- `⊕L/poly` consists of the determinants of matrices of polynomial size whose entries are input bits or constants. -/
theorem mem_parityL_iff_det {g : Family} : g ∈ Family.ParityL ↔ ∃ C : ℕ, ∀ᶠ n : ℕ in atTop,
    ∃ m, g.inputs n + m ≤ n ^ C ∧ ∃ H : Str (g.inputs n) → Matrix (Fin m) (Fin m) F2,
      (∀ i j, (∃ l, ∀ x, H x i j = x l) ∨ ∃ c, ∀ x, H x i j = c) ∧ ∀ x, (H x).det = g.fn n x := by
  constructor
  · rintro ⟨C, large⟩
    refine ⟨3 * C + 2, ?_⟩
    filter_upwards [large, eventually_ge_atTop 2] with n program hn
    obtain ⟨H, entries, value⟩ := (HasParityProgram.hasProgram program).exists_matrix
    refine ⟨_, ?_, H, fun i j => ?_, fun x => (value x).det⟩
    · obtain ⟨B, size, -⟩ := program
      have : n ^ C ≤ (n ^ C) ^ 3 := Nat.le_self_pow (by omega) _
      have : 0 < n ^ C := Nat.pow_pos (by omega)
      have : (n ^ C) ^ 3 * (2 * 2) ≤ n ^ (3 * C + 2) := by
        rw [pow_add, pow_mul', sq]
        gcongr
      omega
    · generalize hf : (fun x => H x i j) = f at *
      have entry := entries i j
      rw [hf] at entry
      cases entry with
      | input h => exact .inl (h.imp fun l hl x => (congrFun hf x).trans (congrFun hl x).symm)
      | const c => exact .inr ⟨c, congrFun hf⟩
  · rintro ⟨C, large⟩
    refine ⟨5 * (C + 1) + 2, ?_⟩
    filter_upwards [large, eventually_ge_atTop 2] with n ⟨m, size, H, entries, value⟩ hn
    have program : HasProgram (coords _) ((m + 1) ^ 5 * 1) fun x => (H x).det :=
      .det m.lt_succ_self fun i j => (entries i j).elim
        (fun ⟨l, h⟩ => (HasProgram.input (mem_bitsOf (fun x => x) l)).congr h)
        fun ⟨c, h⟩ => (HasProgram.const c).congr h
    refine ((program.congr fun x => (value x).symm).hasParityProgram).mono ?_
    have : 0 < n ^ C := Nat.pow_pos (by omega)
    have : n ^ C * 2 ≤ n ^ (C + 1) := Nat.mul_le_mul_left _ hn
    have : (m + 1) ^ 5 ≤ (n ^ (C + 1)) ^ 5 := Nat.pow_le_pow_left (by omega) 5
    have : n ^ (C + 1) ≤ (n ^ (C + 1)) ^ 5 := Nat.le_self_pow (by omega) _
    have : (n ^ (C + 1)) ^ 5 * (2 * 2) ≤ n ^ (5 * (C + 1) + 2) := by
      rw [pow_add n (5 * (C + 1)), pow_mul', sq]
      gcongr
    omega

/-- The two notions of security agree: a key as in Theorem 1.1 (b) is infinitely often secure against `NC¹`. -/
theorem infinitelyOftenSecure_of_hidden {P : ℕ → Protocol} {I : Set ℕ} (infinite : I.Infinite)
    (hidden : HiddenFromNC1 (fun n => (P n).session) I) : InfinitelyOftenSecure P (Family.NC 1) := by
  rintro E ⟨C, shallow⟩ K
  refine ((Nat.frequently_atTop_iff_infinite.2 infinite).and_eventually
    ((hidden (C + K)).and (shallow.and (eventually_ge_atTop 1)))).mono fun n ⟨mem, fails, shallow, hn⟩ => ?_
  have one : (1 : ℝ) ≤ n := mod_cast hn
  refine (fails mem (E n) ⟨_, shallow.mono le_rfl ?_⟩).trans_le
    (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ one (by omega)))
  rw [rpow_one]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (by omega)) (logb_two_natCast_nonneg n)

/-- Theorem 6.2 needs its hypothesis on the class: the protocols are not secure against the class of their attack. -/
theorem not_infinitelyOftenSecure {P : ℕ → Protocol} (h : IsLogDepthKeyAgreement P) :
    ¬InfinitelyOftenSecure P (Family.NC 1.01) := fun secure => by
  obtain ⟨C, attack⟩ := h.attack
  obtain ⟨E, attack⟩ := Filter.skolem.1 attack
  obtain ⟨n, fails, ⟨-, wins⟩, small, hn⟩ := ((secure E ⟨C, attack.mono fun _ h => h.1⟩ 1).and_eventually
    (attack.and (eventually_error_lt.and (eventually_ge_atTop 4)))).exists
  have : (1 / n ^ 1 : ℝ) ≤ 1 / 4 := by
    rw [pow_one]
    exact one_div_le_one_div_of_le (by norm_num) (mod_cast hn)
  linarith

/-! ## The puzzle, the exchange and the encoded messages -/

/-- A chain of one link is no puzzle, unless the assumption is false. -/
theorem not_separation_of_one_link {ℓ : ℕ → ℕ} {d : ∀ n, Str (ℓ n) → Str 1}
    (h : IsTimeLockPuzzle fun n => .first (ℓ n) (d n)) : ¬Separation := fun separation => by
  obtain ⟨I, infinite, hidden, -⟩ := h.hard separation
  obtain ⟨C, make⟩ := h.make
  exact not_hidden_of_read infinite (make.mono fun n h => ⟨_, ⟨_, h.2.1⟩, advantage_of_reads fun _ => rfl⟩) hidden

/-- The table fails if Bob's formula has the wrong value. -/
theorem not_followsTable {N : ℕ} {H : Key N} {a : F2} (h : H.HasValue (a + 1)) : ¬Exchange.FollowsTable H a := by
  intro table
  have singular : (Exchange.layout H (.guess a)).HasValue 0 := CharTwo.add_self_eq_zero (a + 1) ▸ h.add_corner (a + 1)
  exact nomatch (Exchange.eveReads_singular singular a 0).symm.trans (table.guesses_right 0).2

/-- An encoding never sends an entry of the first matrix, on which no plain message depends. -/
theorem not_sends_matrix {N M : ℕ} (E : AffineEncoding (Fin N) M) (b : Fin M × Fin E.length) (i j : Fin N) :
    ¬∀ x r, E.send x r b = (x 0).1 i j := fun leaks => by
  let x (c : F2) (_ : ℕ) : AffineInput (Fin N) := (of fun _ _ => c, 0)
  have zero (c k) : plain (x c) k = 0 := by induction k <;> simp [plain, x, *]
  obtain ⟨r, same⟩ :=
    mem_support_law.1 (E.hides (x 0) (x 1) (fun k _ => by rw [zero, zero]) ▸ mem_support_law.2 ⟨0, rfl⟩)
  simpa [leaks, x] using congrFun same b

/-- An encoding cannot send the second plain message as it is, because that takes a sum. -/
theorem not_sends_plain (E : AffineEncoding (Fin 2) 2) (first : ∀ l, ∃ i, ∀ x r, E.send x r (0, l) = plain x 1 i)
    (l : Fin E.length) : ¬∀ x r, E.send x r (1, l) = plain x 2 0 := fun sends => by
  obtain ⟨α, β, ⟨j, l'⟩, earlier, label⟩ := E.is_label (1, l)
  obtain ⟨i, hi⟩ := first l'
  let x (c : F2) (k : ℕ) : AffineInput (Fin 2) :=
    if k = 0 then (0, fun i' => if i' = i then 0 else c) else (of fun _ _ => 1, 0)
  have same : E.send (x 0) 0 (1, l) = E.send (x 1) 0 (1, l) := by
    rw [label, label]
    obtain earlier | rfl := earlier
    · obtain rfl : j = 0 := Fin.ext (Nat.lt_one_iff.1 earlier)
      simp [hi, plain, x]
    · simp [x]
  rw [sends, sends] at same
  fin_cases i <;> simp [plain, x, mulVec, dotProduct] at same

/-- Sending nothing meets parts (a) and (b) of Theorem 7.8, -/
def silent (N M : ℕ) : AffineEncoding (Fin N) M where
  coins := 0
  length := 0
  send _ _ b := b.2.elim0
  is_label b := b.2.elim0
  hides_input _ _ _ _ _ _ _ := law_congr fun _ => funext fun l => l.elim0

/-- and fails part (c). -/
theorem not_decodable_silent {N M size : ℕ} {depth : ℝ} : ¬(silent (N + 1) (M + 1)).Decodable size depth := fun h => by
  obtain ⟨decode, -, right⟩ := h 1 (by omega) 0
  simpa [plain] using (right (fun _ => (0, 0)) 0).symm.trans (right (fun _ => (0, 1)) 0)

end LogDepthKeys.Sanity
