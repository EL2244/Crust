import Vrf.Lattice.Witness.Failures
import Vrf.Lattice.Witness.Runs
import Vrf.Lattice.Witness.Binding
import Vrf.Lattice.Witness.Premises
import Vrf.Lattice.Witness.Spelled
import Vrf.Lattice.Proof.Tables
import Vrf.Math.Fiber
/-! # The premises of the headline statements hold together -/
noncomputable section
namespace Vrf.Lattice.Witness
open Classical Common Vrf.Core

/-- A precise rule, a key of the right weight and a vector b outside the four exceptions, with the claim of b. -/
def RegularAt (P : Params) (r : ℝ) (t : ℕ) : Prop := ∃ (rule : Rule) (k : SecretKey P) (b : Vec P.n6) (claim : Bytes),
  Precise P rule ∧ k.S.s0.inner k.S.s0 = P.weight ∧ Regular r t k b ∧ claim ∈ claimOf P (dot P b k.S.k)
def RegularMet : Prop := RegularAt cat1 0.174 1020 ∧ RegularAt cat3 0.282 1530 ∧ RegularAt cat5 0.175 2040 ∧ RegularAt tight 0.152 1020
/-- A ternary key with k = 1 and no zero part. -/
def unitKey (P : Params) : Secrets P := {levelKey P 1 with k := 1}
/-- The premises of `SameMessage` for a move that is not 0, and those of `Decodes` at the end of the move. -/
def MovesAt (P : Params) : Prop := ∃ (A : Shared P) (A7 : _) (γ : Fin P.T → ℤ) (y : State P) (b : Vec P.n6) (n : ℕ) (body : Bytes),
  let S := unitKey P; let z := moved S γ y; let claim := prefixClaim P (dot P b S.k) n
  γ ≠ 0 ∧ P.Sized ∧ S.Small ∧ (∀ j, Even (y.1 j) ∧ |γ j| ≤ 1) ∧ 1 ≤ n ∧ n ≤ P.longest ∧ Clear P claim ∧
    Guard z (.make A S) (.make A7 S) b claim ∧ Bounded z ∧ encode P.tables (.make A S) z.1 z.2.1 z.2.2.1 z.2.2.2 = some body
/-- The premises of `FanMoves` at layer 3, for a move that is not 0 and s' = s_2, whose coefficients are all 1. -/
def FanAt (P : Params) : Prop := ∃ (A : Mat 4 P.n2 P.n2) (c γ : R) (z z' : ℕ → Vec P.n2), let S := unitKey P
  γ ≠ 0 ∧ P.q = P.p * P.Δ + 1 ∧ 4 * 1 ∣ 256 ∧ Ternary S.s3 ∧ (∀ a, Ternary (S.e3 a)) ∧
  (∀ k, |γ k| ≤ 1 ∧ (γ k ≠ 0 ↔ (c + γ) k % 2 = 1)) ∧ (∀ j < 1, z' j = z j + fun i => strided 1 j γ * S.s2 i) ∧
  FanGuard P.q P.Δ P.p 1 (Layer.make P.q A (fanMessage P.Δ 1 4 S.s3) S.e3 S.s2) (c + γ) z'
def MovesMet : Prop := Sets MovesAt ∧ Sets FanAt
/-- The premises of `ByLength` and of `Pinned` for the verifier's decoder: a matrix that is no exception, and a difference with c̄ = 1
that fits under a t chosen for it. -/
def DecoderAt (P : Params) : Prop := ∀ K : Head P, 2 * 2 ^ 8 * Real.exp (-6 * 17.5 ^ 2 / 2 ^ 8) ≤ 1 / 2 ∧
  (∀ y j, |(decoder P K y j).1| ≤ (8 : ℕ) ∧ ∀ l u, 0 ≤ (decoder P K y j).2 l u ∧ (decoder P K y j).2 l u ≤ P.p) ∧
  (∀ c : ℤ, Odd c → |c| < 2 * (8 : ℕ) → c ∣ J) ∧ ∃ (A : Fin P.bind → Vec P.n6) (t : _) (x : _), ¬ Binding.Loose (decoder P K) P.q P.Δ A ∧
    Binding.Difference (decoder P K) x ∧ Binding.Fits P.q P.Δ t A x ∧ x.1 = 1
/-- All premises of `Pinned`, in degree 1, with the difference 15 = 8 + 7, on the zero matrix. -/
def PinnedMet : Prop := let D := two 8 (-7); let x : ℤ × (Fin 1 → Digest.Poly 1 ℤ) := (8 - -7, 1)
  (∀ y j, |(D y j).1| ≤ (8 : ℕ)) ∧ (∀ c : ℤ, Odd c → |c| < 2 * (8 : ℕ) → c ∣ J) ∧ ¬ Binding.Loose (rows := 1) D 1024 1 0 ∧
  Binding.Difference D x ∧ Binding.Fits (rows := 1) 1024 1 0 0 x
def BindingMet : Prop := Sets DecoderAt ∧ PinnedMet
open Claims in
/-- Two distinct near values, of which the second is not fragile and has a claim. -/
def SteadyAt (S : Step6) : Prop := ∃ (w w' : Value S.P) (claim : Bytes), Fits S.P ∧ w ≠ w' ∧ Leftover.Near S.B w w' ∧ ¬ Fragile S.P S.B w' ∧
  (∀ i, 0 ≤ lift S.P w' i ∧ lift S.P w' i < S.P.Q) ∧ claim ∈ claimOf S.P (lift S.P w')
def SteadyMet : Prop := Moduli fun S _ _ _ => SteadyAt S

theorem regularAt {P : Params} {r : ℝ} {t e f : ℕ} (h : Spelled P r ((t - 170) / 2) e f) : RegularAt P r t :=
  let ⟨⟨k, b, w, o⟩, _⟩ := h
  let ⟨claim, c⟩ := Option.ne_none_iff_exists'.1 o.2.1
  ⟨_, k, b, claim, rules.1 P, w, o, c⟩
theorem regularMet : RegularMet := let ⟨⟨a, b, c, d⟩, _⟩ := failurePins
  ⟨regularAt (t := 1020) a, regularAt (t := 1530) b, regularAt (t := 2040) c, regularAt (t := 1020) d⟩

theorem one_shallow {m n : ℕ} (hm : m ≤ 256) (hn : 0 < n) : ¬ Math.Negacyclic.Deep m (1 : Vec n) := fun h => by
  have u := (isUnit_of_dvd_one (by simpa using h ⟨0, hn⟩) : IsUnit ((1 + Math.Ring.X : Digest.Poly 256 (ZMod 2)) ^ (256 + 1 - m))).map
    (Math.Ring.ev (RingHom.id (ZMod 2)) 1 (by rw [one_pow]; rfl))
  rw [map_pow, map_add, map_one, Math.Ring.ev_X, show (1 + 1 : ZMod 2) = 0 from rfl, zero_pow (by omega)] at u
  exact not_isUnit_zero u
theorem evenEnds {P : Params} (h : WalkEnds P) : mass (ends P) (some '' {y | ∀ j, Even (y.1 j)}) ≤ 1 / 2 ^ P.T := by
  rw [Core.mass, PMF.toOuterMeasure_apply, ← (Option.some_injective _).tsum_eq (fun o m => by
      obtain ⟨y, -, rfl⟩ := Set.mem_of_indicator_ne_zero m; exact ⟨y, rfl⟩),
    ENNReal.tsum_toReal_eq fun y => ne_top_of_le_ne_top ((ends P).apply_ne_top _) (Set.indicator_le_self _ _ _)]
  set Z := ∑' y' : State P, if ∀ j, Even (y'.1 j) then weight P y' else 0 with hZ
  have (y : State P) : ((some '' {y : State P | ∀ j, Even (y.1 j)}).indicator (ends P) (some y)).toReal =
      (if ∀ j, Even (y.1 j) then weight P y else 0) / (2 ^ P.T * Z) := by
    split_ifs with e
    · rw [Set.indicator_of_mem (Set.mem_image_of_mem some (show y ∈ {y : State P | ∀ j, Even (y.1 j)} from e)), h.1, Finset.filter_eq_empty_iff.2 fun j _ => Int.not_odd_iff_even.2 (e j)]
      simp [hZ]
    · rw [Set.indicator_of_notMem (by simpa using e)]; simp
  simp only [this, tsum_div_const, ← hZ]
  rcases eq_or_ne Z 0 with z | z
  · rw [z]; simp
  · exact le_of_eq (by field_simp)
theorem passing {P : Params} {K : Head P} {K7 b claim} (w : WalkEnds P) (h : 1 / 2 ^ P.T < rate K K7 b claim) : ∃ y : State P,
    Bounded y ∧ Guard y K K7 b claim ∧ (encode P.tables K y.1 y.2.1 y.2.2.1 y.2.2.2).isSome ∧ ¬ ∀ j, Even (y.1 j) := by
  by_contra no
  push Not at no
  refine absurd (le_trans ?_ (evenEnds w)) (not_le.2 h)
  rw [rate, Core.mass, PMF.toOuterMeasure_map_apply]
  refine ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top ?_) (MeasureTheory.measure_mono fun e m => ?_)
  · exact (MeasureTheory.measure_mono (Set.subset_univ _)).trans ((PMF.toOuterMeasure_apply_eq_one_iff ..).2 (Set.subset_univ _)).le
  cases v : judge K K7 b claim e <;> simp only [Set.mem_preimage, v, Set.mem_ofPred_eq, Verdict.body] at m
  iterate 3 cases m
  obtain ⟨a, b, rfl⟩ := judge_passed v
  rcases e with _ | y'
  · cases v
  simp only [judge] at v
  split_ifs at v
  cases v
  exact ⟨_, no _ a b m, rfl⟩
theorem movesAt {P : Params} {r e : ℝ} (w : WalkEnds P) (r0 : 1 / 2 ^ P.T < r) (e1 : 1 < e) (s : Succeeds P r) (u : UnclearAt P e) (z : P.Sized)
    (k : (levelKey P 1).Small) (hm : P.m ≤ 256) (hn : 0 < P.n6) : MovesAt P := by
  let S := unitKey P
  let μ : PMF (Shared P × Mat 1 P.bind P.n6 × Vec P.n6) := do pure (← sharedLaw P, ← bindingLaw P, ← inputLaw P)
  obtain ⟨⟨A, A7, b⟩, good⟩ : ∃ w : Shared P × Mat 1 P.bind P.n6 × Vec P.n6,
      w ∉ {u | ∃ claim, ClaimOk P claim ∧ rate (.make u.1 S) (.make u.2.1 S) u.2.2 claim < r} ∪
        (·.2.2) ⁻¹' {b | claimOf P (dot P b S.k) = none} := by
    by_contra n
    have a := mass_union' μ {u | ∃ claim, ClaimOk P claim ∧ rate (.make u.1 S) (.make u.2.1 S) u.2.2 claim < r}
      ((·.2.2) ⁻¹' {b | claimOf P (dot P b S.k) = none})
    have m : μ.map (·.2.2) = inputLaw P := by
      show PMF.map _ (PMF.bind _ fun _ => PMF.bind _ fun _ => PMF.bind _ fun _ => PMF.pure _) = _
      simp only [PMF.map_bind, PMF.pure_map, PMF.bind_pure, PMF.bind_const]
    rw [Set.eq_univ_of_forall fun w => not_not.1 fun c => n ⟨w, c⟩, Core.mass, (PMF.toOuterMeasure_apply_eq_one_iff ..).2 (Set.subset_univ _),
      Core.mass.eq_1 μ (_ ⁻¹' _), ← PMF.toOuterMeasure_map_apply, m] at a
    have b := u.1 S.k (one_shallow hm hn)
    have c : (2⁻¹ : ℝ) ^ e < 2⁻¹ ^ (1 : ℝ) := Real.rpow_lt_rpow_of_exponent_gt (by norm_num) (by norm_num) e1
    have d : (2⁻¹ : ℝ) ^ 300 ≤ 2⁻¹ ^ 1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by norm_num)
    have : mass μ _ ≤ _ := (s S).trans d
    rw [pow_one] at this
    rw [Real.rpow_one] at c; rw [ENNReal.toReal_one] at a; rw [Core.mass] at b
    exact absurd (a.trans (add_le_add this b)) (by linarith)
  simp only [Set.mem_union, not_or, Set.mem_ofPred_eq, Set.mem_preimage, not_exists, not_and, not_lt] at good
  obtain ⟨claim, c⟩ := Option.ne_none_iff_exists'.1 good.2
  have clear : Clear P claim := of_decide_eq_true (List.find?_some (p := fun x => decide (Clear P x)) c)
  obtain ⟨n, hn', rfl⟩ := List.mem_map.1 (List.mem_of_find?_eq_some c)
  rw [List.mem_range'_1] at hn'
  have ok := (rescaling.1 P ⟨z.value.2.1, by omega, z.value.2.2.2.2.1.le⟩ _ (fun i =>
    have q : (0 : ℤ) < P.Q := by unfold Params.Q; positivity
    ⟨Int.emod_nonneg _ q.ne', Int.emod_lt_of_pos _ q⟩) _ c).1
  obtain ⟨y, h₁, h₂, h₃, odd⟩ := passing w (r0.trans_le (good.1 _ ok))
  obtain ⟨body, h₃⟩ := Option.isSome_iff_exists.1 h₃
  let γ (j) := y.1 j % 2
  have back : moved S γ (y - ∑ j, γ j • move S j) = y := sub_add_cancel ..
  refine ⟨A, A7, γ, y - ∑ j, γ j • move S j, b, n, body, fun e => odd fun j => Int.even_iff.2 (congrFun e j), z, ?_, fun j => ⟨?_, ?_⟩, hn'.1, by omega, clear, ?_⟩
  · obtain ⟨a, b, c, d, e, f, -, g⟩ := k
    exact ⟨a, b, c, d, e, f, fun i u => by show |(1 : R) u| ≤ 1; rw [Digest.Poly.one_apply]; split <;> decide, g⟩
  · have : (y - ∑ j, γ j • move S j).1 j = y.1 j - y.1 j % 2 := by
      simp [Prod.fst_sum, move, Pi.single_apply, γ]
    rw [this, Int.even_iff]; omega
  · simp only [γ, abs_le]; omega
  · exact back.symm ▸ ⟨h₂, h₁, h₃⟩
theorem fanAt {P : Params} (hT : P.T ≤ 256) (h : MovesAt P) : FanAt P := by
  obtain ⟨A, A7, γ, y, b, n, body, ne, z, ⟨-, -, -, t3, -, -, -, -, -, e3, -⟩, hγ, -, -, -, ⟨g, -⟩, -⟩ := h
  rw [Moves.moved_c, low_add] at g
  refine ⟨A.A3, low y.1, low γ, fun _ => y.stretch (.make A (unitKey P)), _, fun e => ne (funext fun j => ?_), z.prime.1, by decide, t3, e3,
    fun k => ?_, fun j hj => ?_, g⟩
  · simpa [low_apply] using congrArg (· ⟨j, j.2.trans_le hT⟩) e
  · rw [Digest.Poly.add_apply, low_apply, low_apply]; split_ifs with h
    · have := hγ ⟨k, h⟩; rw [Int.even_iff, abs_le] at this; rw [abs_le]; omega
    · simp
  · rw [Nat.lt_one_iff.1 hj, strided_one]; exact lemma3.2 P A _ γ y z
theorem movesMet : MovesMet := by
  obtain ⟨⟨⟨z₁, z₃, z₅, z₉⟩, _⟩, ⟨_, _, a, b, c, d⟩, ⟨a', b', c', d'⟩, _⟩ := theorem3
  obtain ⟨k₁, k₃, k₅, k₉⟩ := keys; obtain ⟨w₁, w₃, w₅, w₉⟩ := lemma5.2.1
  have small {t : ℕ} {r : ℝ} (ht : 3 ≤ t) (hr : 1 / 8 < r) : 1 / 2 ^ t < r :=
    lt_of_le_of_lt (one_div_le_one_div_of_le (by norm_num) (le_trans (by norm_num) (pow_le_pow_right₀ one_le_two ht))) hr
  have m : Sets MovesAt :=
    ⟨movesAt w₁ (small (by decide) (by norm_num)) (by norm_num) a a'.2 z₁ (k₁ 1 (by simp)).1 (by decide) (by decide),
    movesAt w₃ (small (by decide) (by norm_num)) (by norm_num) b b'.2 z₃ (k₃ 1 (by simp)).1 (by decide) (by decide),
    movesAt w₅ (small (by decide) (by norm_num)) (by norm_num) c c'.2 z₅ (k₅ 1 (by simp)).1 (by decide) (by decide),
    movesAt w₉ (small (by decide) (by norm_num)) (by norm_num) d d'.2 z₉ (k₉ 1 (by simp)).1 (by decide) (by decide)⟩
  exact ⟨m, fanAt (by decide) m.1, fanAt (by decide) m.2.1, fanAt (by decide) m.2.2.1, fanAt (by decide) m.2.2.2⟩
theorem spared {α : Type} {p : PMF α} {E : α → Prop} (h : mass p {a | E a} < 1) : ∃ a, ¬ E a := by_contra fun n => by
  rw [Set.eq_univ_of_forall (s := {a | E a}) fun a => not_not.1 fun c => n ⟨a, c⟩, Core.mass,
    (PMF.toOuterMeasure_apply_eq_one_iff ..).2 (Set.subset_univ _)] at h
  simp at h
/-- c as the decoder reads it from the body that begins with the byte `a` and is 0 after it. -/
def firstC (P : Params) (F : Tables) (a : Fin 256) : Fin P.T → ℤ :=
  (inOrder P.T (fun _ => (fun s : ℕ => (s : ℤ) - 8) <$> F.c.read) (le (List.ofFn fun i : Fin P.body => if i.val = 0 then a else 0))).1
theorem decoderAt {P : Params} {e : ℕ} {T : Exec.Lits} (z : P.Sized) (h : Exceptions P e) (he : e ≠ 0) (hT : T.Ok P) (a : Fin 256) (j : Fin P.T)
    (step : firstC P T.F a j - firstC P T.F 0 j = 1) : DecoderAt P := fun K => by
  obtain ⟨s, n⟩ := spared ((h K).trans_lt ((div_lt_one (by positivity)).2 (one_lt_pow₀ one_lt_two he)))
  let body (a : Fin 256) (i : Fin P.body) : Fin 256 := if i.val = 0 then a else 0
  let x := decoder P K (body a) j - decoder P K (body 0) j
  have one : x.1 = 1 := by rw [hT.1] at step; exact step
  refine ⟨width.1, decoder_range z K, divides.1, _, fun i => -∑ l, Mat.draw 1 P.bind P.n6 P.q s 0 i l * x.2 l, x, n,
    ⟨one ▸ odd_one, _, _, _, rfl⟩, fun i k => ⟨0, by unfold Params.Δ; positivity, ?_⟩, one⟩
  rw [one]; simp
theorem bindingMet : BindingMet :=
  let ⟨z₁, z₃, z₅, z₉⟩ := theorem3.1.1; let ⟨a, b, c, d⟩ := lemma2.2.2; let ⟨l, x, f, _⟩ := needsJ 8 (-7) J 1024 (by decide)
  let ⟨t₁, t₃, t₅, t₉⟩ := Exec.lists
  ⟨⟨decoderAt z₁ a (by decide) t₁ 66 ⟨0, by decide⟩ (by decide +kernel), decoderAt z₃ b (by decide) t₃ 49 ⟨0, by decide⟩ (by decide +kernel),
    decoderAt z₅ c (by decide) t₅ 40 ⟨0, by decide⟩ (by decide +kernel), decoderAt z₉ d (by decide) t₉ 66 ⟨0, by decide⟩ (by decide +kernel)⟩,
    fun y _ => by cases y <;> simp [two], divides.1, l, x, f⟩
open Claims in
theorem steadyAt {S : Step6} {l t : ℕ} (h : S.Holds l t) (ht : t ≠ 0) (hB : 1 ≤ S.B) (hm : 0 < S.P.m) (hQ : 1 < S.P.Q) : SteadyAt S := by
  have : Fact (1 < S.P.Q) := ⟨hQ⟩
  obtain ⟨w, hw⟩ : ∃ w, ¬ Fragile S.P S.B w := by
    refine spared ((rescaling.2.2.2.1 _ h.1 S.B (zero_le_one.trans hB)).trans_lt (not_le.1 fun r => ?_))
    have a := (one_le_pow₀ (by exact_mod_cast r)).trans h.2.2.2.2.2.2
    rw [one_le_div (by positivity)] at a
    exact absurd a (not_le.2 (one_lt_pow₀ one_lt_two ht))
  obtain ⟨claim, c, -⟩ : ∃ claim ∈ claimOf S.P (lift S.P w), True := by_contra fun n => hw fun c m => (n ⟨c, m, trivial⟩).elim
  refine ⟨w - 1, w, claim, h.1, fun e => ?_, ⟨1, fun i => ?_, by funext i; simp⟩, hw,
    fun i => ⟨Int.natCast_nonneg _, Int.ofNat_lt.2 (ZMod.val_lt _)⟩, c⟩
  · simpa using congrFun e ⟨0, hm⟩
  · simpa using (Rat.cast_le (K := ℝ)).2 hB
theorem steadyMet : SteadyMet := by
  obtain ⟨a, b, c, d, e, f, g, -⟩ := rescaling.2.2.2.2.1
  refine ⟨steadyAt a ?_ ?_ ?_ ?_, steadyAt b ?_ ?_ ?_ ?_, steadyAt c ?_ ?_ ?_ ?_, steadyAt d ?_ ?_ ?_ ?_, steadyAt e ?_ ?_ ?_ ?_,
    steadyAt f ?_ ?_ ?_ ?_, steadyAt g ?_ ?_ ?_ ?_⟩ <;> decide +kernel
end Vrf.Lattice.Witness
