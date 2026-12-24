import BlackBoxHypothesis.Definitions
import Shared.Complexity.Circuit.Bridge
import Shared.Complexity.Circuit.PPoly
import Shared.Complexity.Machines.Time
import Shared.Complexity.PolyTime.Calculus.Matrix
import Shared.Complexity.PolyTime.Calculus.Strings
import Shared.Complexity.PolyTime.Circuit.Netlist
import Shared.Cryptography.Sanity
import Shared.Cryptography.Spaces
import Shared.LinearAlgebra.GrowthTactic

/-!
# What follows from one exponentially hard one-way function

Such a function gives both assumptions of the main theorem (Corollary 1.3), and it makes satisfiability exponentially hard.

The two lower bounds have the same reason. If a circuit of size `s` gives one bit of a preimage, then `n` copies of it invert the
function, so `s` is exponential (`ExponentiallyHardOneWayFunctionExists.bits_are_hard`). The bits of a preimage form a language in
`E`, and they can also be found one after another by asking whether a circuit is satisfiable. In the language, the position of the
wanted bit is marked by a one among zeros, where the paper writes it in binary. The same search shows that `NP` is not contained in
`P/poly` if some function is one-way against circuits of polynomial size.
-/

noncomputable section

namespace BlackBoxHypothesis

open Complexity Cryptography Filter Shared

/-- A circuit with `s` gates finds a preimage of every value of `G`. -/
def InvertibleIn {n m : ℕ} (G : Str n → Str m) (s : ℕ) : Prop := ∃ A : Str m → Str n, HasCirc A s ∧ ∀ x, G (A (G x)) = G x

variable {G : ∀ n, Str n → Str n}

/-! ## The bits of a preimage form a language in `E` -/

/-- Exhaustive search inverts `G` in time `2 ^ O(n)`. -/
theorem exists_inverse_by_search (hG : Efficient G) : ∃ inverse : ∀ n, Str n → Str n,
    PTime (paddedBy fun p : Σ n, Str n => 2 ^ p.1) (fun p => inverse p.1 p.2) ∧ ∀ n x, G n (inverse n (G n x)) = G n x := by
  have target : PTime (paddedBy fun p : Σ n, Str n => 2 ^ p.1) fun p => p.2 := PTree.self.fst.snd
  have strings : Listed (paddedBy fun p : Σ n, Str n => 2 ^ p.1) fun p => Str p.1 :=
    .cube (by ptime) (PTime.paddedBy_bound _).pbound
  obtain ⟨inverse, fast, inverts⟩ := PDec.exists_ptime
    (p := fun (p : Σ n, Str n) (x : Str p.1) => (∃ x', G p.1 x' = p.2) → G p.1 x = p.2) strings (by ptime [hG.call]) fun p => by
      by_cases image : ∃ x, G p.1 x = p.2
      exacts [image.imp fun _ eq _ => eq, ⟨0, fun h => absurd h image⟩]
  exact ⟨fun n y => inverse ⟨n, y⟩, fast, fun n x => inverts ⟨n, G n x⟩ ⟨x, rfl⟩⟩

/-- The first `n` bits of `x` are a string `y`, and the next `n` bits mark a position at which `A y` has a one. -/
def MarksOne {n : ℕ} (A : Str n → Str n) (x : List Bool) : Prop :=
  ∃ i : Fin n, x.getD (n + i) false = true ∧ A (fun t => F2.ofBool (x.getD t false)) i = 1

/-- A circuit that recognizes these strings gives every bit of `A`. -/
theorem hasCirc_of_marksOne {n m s : ℕ} {A : Str n → Str n} {D : (Fin m → Bool) → Bool} (room : 2 * n ≤ m) (circ : HasCirc D s)
    (decides : ∀ x, D x = true ↔ MarksOne A (List.ofFn x)) : HasCirc A (n * s) := by
  suffices bit : ∀ i, HasCirc (fun y => A y i) s by simpa using HasCirc.pi_const bit
  intro i
  let question (y : Str n) (t : Fin m) : Bool := if h : t < n then F2.toBool (y ⟨t, h⟩) else decide (t = n + i)
  have wiring : IsProj question := .pi fun t => by
    by_cases h : t < n <;> simp only [h, dite_true, dite_false] <;> fun_prop
  refine (circ.comp_proj wiring).ofBool.congr fun y => ?_
  have read (t : ℕ) (ht : t < m) : (List.ofFn (question y)).getD t false = question y ⟨t, ht⟩ := by simp [ht]
  have string (t : Fin n) : F2.ofBool ((List.ofFn (question y)).getD t false) = y t := by
    rw [read t (by omega)]
    simp [question]
  have mark (t : Fin n) : (List.ofFn (question y)).getD (n + t) false = true ↔ t = i := by
    rw [read (n + t) (by omega)]
    simp [question, Fin.ext_iff]
  have answer : D (question y) = F2.toBool (A y i) := by
    rw [Bool.eq_iff_iff, decides]
    simp only [MarksOne, string, mark, exists_eq_left, F2.toBool_eq_true]
  rw [answer, F2.ofBool_toBool]

/-- There is a language in `E` whose circuits at length `m` invert `G` at length `m / 2`. -/
theorem exists_mem_E_invertibleIn (hG : Efficient G) :
    ∃ L ∈ E, ∀ m s, InSize .binary (atLength L m) s → InvertibleIn (G (m / 2)) (m / 2 * s) := by
  obtain ⟨inverse, fast, inverts⟩ := exists_inverse_by_search hG
  refine ⟨{x | MarksOne (inverse (x.length / 2)) x}, mem_E_iff.2 ?_, fun m s small =>
    ⟨inverse (m / 2), hasCirc_of_marksOne (Nat.mul_div_le m 2) small.hasCirc fun x => ?_, inverts _⟩⟩
  · have budget : PBound (paddedBy fun x : List Bool => 2 ^ x.length) fun x => 2 ^ (x.length / 2) :=
      (PTime.paddedBy_bound _).pbound.two_pow_of_le fun _ => Nat.div_le_self ..
    let string (x : List Bool) : Σ n, Str n := ⟨x.length / 2, fun t => F2.ofBool (x.getD t false)⟩
    have preimage : PTime (paddedBy fun x : List Bool => 2 ^ x.length) fun x =>
        inverse (x.length / 2) fun t => F2.ofBool (x.getD t false) :=
      fast.pull string (show PTime _ fun x => (string x, 2 ^ (x.length / 2)) by unfold string; polytime)
    change PDec _ fun x => MarksOne (inverse (x.length / 2)) x
    unfold MarksOne
    polytime
  · simp only [atLength, decide_eq_true_eq, Set.mem_ofPred_eq]
    rw [List.length_ofFn]

/-! ## Finding a preimage with satisfiability -/

/-- Some preimage of `y` agrees with `z` up to the position `k`. -/
def BeginsPreimage {n m : ℕ} (G : Str n → Str m) (k : Fin n) (y : Str m) (z : Str n) : Prop :=
  ∃ x, G x = y ∧ ∀ t ≤ k, x t = z t

/-- A preimage is found bit by bit: try a one in the next position, and keep it if the string still begins a preimage. -/
theorem invertibleIn_of_beginsPreimage {n m s : ℕ} {G : Str n → Str m} {test : Fin n → Str m × Str n → Bool}
    (circ : ∀ k, HasCirc (test k) s) (decides : ∀ k y z, test k (y, z) = true ↔ BeginsPreimage G k y z) :
    InvertibleIn G (n * s) := by
  have firstBits (k : ℕ) (hk : k ≤ n) : ∃ A : Str m → Str n, HasCirc A (k * s) ∧
      ∀ x, ∃ x', G x' = G x ∧ ∀ t : Fin n, t < k → x' t = A (G x) t := by
    induction k with
    | zero => exact ⟨fun _ => 0, (IsProj.const _).hasCirc, fun x => ⟨x, rfl, nofun⟩⟩
    | succ k ih =>
      obtain ⟨A, small, right⟩ := ih (by omega)
      obtain ⟨k, rfl⟩ : ∃ k' : Fin n, k'.val = k := ⟨⟨k, hk⟩, rfl⟩
      let next (p : Str m × Str n) : F2 := F2.ofBool (test k (p.1, Function.update p.2 k 1))
      have step : HasCirc (fun p => Function.update p.2 k (next p)) s :=
        HasCirc.share (f := next) (g := fun q => Function.update q.1.2 k q.2) (t := 0)
          ((circ k).comp_proj (by fun_prop)).ofBool (IsProj.hasCirc (by fun_prop))
      refine ⟨_, Nat.succ_mul k s ▸ small.share step, fun x => ?_⟩
      obtain ⟨x', image, agrees⟩ := right x
      have own : BeginsPreimage G k (G x) (Function.update (A (G x)) k (x' k)) := ⟨x', image, fun t le => by
        obtain rfl | lt := le.eq_or_lt
        exacts [by simp, by simp [lt.ne, agrees t lt]]⟩
      suffices BeginsPreimage G k (G x) (Function.update (A (G x)) k (next (G x, A (G x)))) from
        this.imp fun _ h => ⟨h.1, fun t lt => h.2 t (Nat.le_of_lt_succ lt)⟩
      simp only [next]
      cases verdict : test k (G x, Function.update (A (G x)) k 1)
      · obtain bit | bit := F2.eq_zero_or_one (x' k) <;> rw [bit] at own
        exacts [own, absurd ((decides ..).2 own) (by simp [verdict])]
      · exact (decides ..).1 verdict
  obtain ⟨A, small, right⟩ := firstBits n le_rfl
  refine ⟨A, small, fun x => ?_⟩
  obtain ⟨x', image, agrees⟩ := right x
  rwa [funext fun t => agrees t t.2] at image

/-- The question whether a string begins a preimage can be written in polynomial time as an instance of satisfiability with `n`
inputs. -/
theorem exists_instance_beginsPreimage (hG : Efficient G) : ∃ C : ∀ n, Fin n × Str n × Str n → BoolCircuit, Efficient C ∧
    ∀ n k y z, (C n (k, y, z)).fn.inputs = n ∧ (C n (k, y, z) ∈ CircuitSAT ↔ BeginsPreimage (G n) k y z) := by
  obtain ⟨C, fast, run⟩ := PTime.exists_netlist (e := (enc : (Σ n, Fin n × Str n × Str n) → Tree)) (ι := fun p => Fin p.1)
    (f := fun p x (_ : Unit) => if G p.1 x = p.2.2.1 ∧ ∀ t ≤ p.2.1, x t = p.2.2.2 t then 1 else 0) (by ptime [hG.call])
  refine ⟨fun n q => ⟨n, C ⟨n, q⟩⟩, polyTime_iff_ptime.2 (PTree.self.fst.node fast), fun n k y z => ⟨rfl, ?_⟩⟩
  simp [CircuitSAT, run, BeginsPreimage]

/-- A circuit for satisfiability, on the instances with `n` inputs and a certain polynomial size, inverts `G` at length `n`. -/
theorem invertibleIn_of_circuitSAT (hG : Efficient G) : ∃ size extra : ℕ → ℕ, PolyBounded size ∧ PolyBounded extra ∧
    ∀ (n m s : ℕ) (D : (Fin m → Bool) → Bool), HasCirc D s →
      (∀ C : BoolCircuit, C.fn.inputs = n → C.size ≤ size n → (D (fun i => (encode C).getD i false) = true ↔ C ∈ CircuitSAT)) →
      InvertibleIn (G n) (n * s + extra n) := by
  obtain ⟨C, efficient, spec⟩ := exists_instance_beginsPreimage hG
  have fast := efficient_iff.1 efficient
  -- The instances and their descriptions are short, and a small circuit writes the descriptions.
  obtain ⟨size, size_poly, small⟩ := PBound.exists_forall_le (e := enc) (β := fun n => Fin n × Str n × Str n)
    (m := fun p => (C p.1 p.2).size) (PTime.pbound (by unfold BoolCircuit.size; ptime)) (by ptime)
  obtain ⟨bound, bound_poly, short⟩ := fast.codeLength.pbound.exists_forall_le (by ptime)
  obtain ⟨length, length_fast, le_length⟩ := bound_poly.exists_ptime
  obtain ⟨cost, cost_poly, describe⟩ :=
    Efficient.polySize (f := fun n q (i : Fin (length n)) => (encode (C n q)).getD i false) (efficient_iff.2 (by polytime))
  refine ⟨size, fun n => n * cost n, polyBounded_of_pbound size_poly, PolyBounded.id.mul cost_poly, fun n m s D circ solves => ?_⟩
  have padded : HasCirc (fun q (i : Fin m) => (encode (C n q)).getD i false) (cost n) := by
    refine (IsProj.comp_circ (g := fun w (i : Fin m) => if h : i < length n then w ⟨i, h⟩ else false) (.pi fun i => ?_)
      (describe n)).congr fun q => funext fun i => ?_
    · by_cases h : i < length n <;> simp only [h, dite_true, dite_false] <;> fun_prop
    · split_ifs with h
      · rfl
      · have : (encode (C n q)).length ≤ i := ((short ⟨n, q⟩).trans (le_length n)).trans (not_lt.1 h)
        simp [this]
  rw [← Nat.mul_add]
  exact invertibleIn_of_beginsPreimage (test := fun k p => D fun i => (encode (C n (k, p))).getD i false)
    (fun k => (circ.comp padded).comp_proj (by fun_prop))
    fun k y z => (solves _ (spec n k y z).1 (small ⟨n, k, y, z⟩)).trans (spec n k y z).2

/-- If `NP` has small circuits, then so has the search for a preimage. -/
theorem not_NP_subset_PPoly (h : OneWayFunctionExists Polynomially) : ¬NP ⊆ PPoly := fun easy => by
  classical
  obtain ⟨m, f, fast, oneWay⟩ := h
  have length : PTime enc m := fast.length (x := fun _ _ => 0) (by ptime)
  have search : PIn (ext enc fun n => Fin n × Str (m n) × Str n)
      (fun q => BeginsPreimage (f q.1) q.2.1 q.2.2.1 q.2.2.2) NP :=
    PIn.exists_bounded (C := P) (β := fun q : Σ n, Fin n × Str (m n) × Str n => Str q.1)
      (q := fun q x => f q.1 x = q.2.2.1 ∧ ∀ t ≤ q.2.1, x t = q.2.2.2 t) (PDec.pIn (by ptime [fast.call]))
  obtain ⟨s, few, circ⟩ := PIn.hasCirc (p := fun n (q : Fin n × Str (m n) × Str n) => BeginsPreimage (f n) q.1 q.2.1 q.2.2)
    (search.mono easy)
  obtain ⟨c, small⟩ := polyBounded_iff_eventually.1 (PolyBounded.id.mul (polyBounded_of_pbound few))
  obtain ⟨n, secure, small, large⟩ := ((oneWay (c + 1)).and (small.and (eventually_gt_atTop 1))).exists
  obtain ⟨A, inverter, inverts⟩ := invertibleIn_of_beginsPreimage (G := f n)
    (test := fun k p => decide (BeginsPreimage (f n) k p.1 p.2))
    (fun k => (circ n).comp_proj (f := fun p : Str (m n) × Str n => (k, p)) (by fun_prop)) fun _ _ _ => decide_eq_true_iff
  have power : 1 < n ^ (c + 1) := Nat.one_lt_pow c.succ_ne_zero large
  refine (secure.one_le (inverter.mono (small.trans (Nat.pow_le_pow_right (by omega) c.le_succ))) inverts).not_gt ?_
  exact (div_lt_one (by positivity)).2 (by exact_mod_cast power)

/-! ## The consequences of exponential hardness -/

/-- A function that is one-way against circuits is one-way against algorithms. -/
theorem oneWayFunctionsExist_of_circuits (h : OneWayFunctionExists Polynomially) : OneWayFunctionsExist := by
  obtain ⟨m, f, fast, oneWay⟩ := h
  have length : PTime enc m := fast.length (x := fun _ _ => 0) (by ptime)
  exact ⟨m, f, fast, uniformlyOneWay_of_polynomially PTime.self.polyTime length.polyTime oneWay⟩

namespace ExponentiallyHardOneWayFunctionExists

/-- The function is one-way against circuits of polynomial size. -/
theorem oneWayFunctionExists (h : ExponentiallyHardOneWayFunctionExists) : OneWayFunctionExists Polynomially := by
  obtain ⟨G, efficient, c, hc, hard⟩ := h
  refine ⟨fun n => n, G, efficient, fun d => ?_⟩
  have large : ∀ᶠ n : ℕ in atTop, ((n ^ d : ℕ) : ℝ) ≤ 2 ^ (c * n) := by growth
  filter_upwards [hard, large, eventually_gt_atTop 0] with n hard le pos
  refine hard.mono (Nat.le_floor le) ?_
  rw [Real.rpow_neg zero_le_two, ← one_div]
  exact one_div_le_one_div_of_le (Nat.cast_pos.2 (Nat.pow_pos pos)) le

/-- An inverter needs exponentially many gates for each bit of the preimage, even if polynomially many more are free. -/
theorem bits_are_hard (h : ExponentiallyHardOneWayFunctionExists) : ∃ G : ∀ n, Str n → Str n, Efficient G ∧ ∃ c : ℝ, 0 < c ∧
    ∀ extra, PolyBounded extra → ∀ᶠ n : ℕ in atTop, ∀ s : ℕ, InvertibleIn (G n) (n * s + extra n) → (2 : ℝ) ^ (c * n) ≤ s := by
  obtain ⟨G, efficient, c, hc, hard⟩ := h
  refine ⟨G, efficient, c / 2, half_pos hc, fun extra poly => ?_⟩
  have large : ∀ᶠ n : ℕ in atTop, ((n + extra n : ℕ) : ℝ) ≤ 2 ^ (c / 2 * n) := by growth
  filter_upwards [hard, large, eventually_gt_atTop 0] with n hard le pos s ⟨A, circ, inverts⟩
  have exponent : 0 < c * n := mul_pos hc (Nat.cast_pos.2 pos)
  by_contra! lt
  have one_le : (1 : ℝ) ≤ 2 ^ (c / 2 * n) := Real.one_le_rpow one_le_two (by positivity)
  have small : ((n * s + extra n : ℕ) : ℝ) ≤ 2 ^ (c * n) := calc
    _ = (n * s + extra n * 1 : ℝ) := by simp
    _ ≤ n * 2 ^ (c / 2 * n) + extra n * 2 ^ (c / 2 * n) := by gcongr
    _ = (n + extra n : ℕ) * 2 ^ (c / 2 * n) := by rw [Nat.cast_add, add_mul]
    _ ≤ 2 ^ (c / 2 * n) * 2 ^ (c / 2 * n) := by gcongr
    _ = _ := by rw [← Real.rpow_add two_pos, ← add_mul, add_halves]
  exact (hard.one_le (circ.mono (Nat.le_floor small)) inverts).not_gt
    (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_neg_of_pos exponent))

/-- The language of the bits of preimages requires circuits of exponential size. -/
theorem eRequiresExponentialCircuits (h : ExponentiallyHardOneWayFunctionExists) : ERequiresExponentialCircuits := by
  obtain ⟨G, efficient, c, hc, hard⟩ := h.bits_are_hard
  obtain ⟨L, mem, inverts⟩ := exists_mem_E_invertibleIn efficient
  obtain ⟨n₀, hard⟩ := eventually_atTop.1 (hard _ (.const 0))
  refine ⟨L, mem, c / 4, by positivity, eventually_atTop.2 ⟨2 * n₀ + 2, fun m large s small => ?_⟩⟩
  refine le_trans (Real.rpow_le_rpow_of_exponent_le one_le_two ?_) (hard (m / 2) (by omega) s (inverts m s small))
  have : (m : ℝ) ≤ 4 * (m / 2 : ℕ) := by exact_mod_cast (by omega : m ≤ 4 * (m / 2))
  linarith [mul_le_mul_of_nonneg_left this hc.le]

/-- Satisfiability, for circuits with `n` inputs and size at most `n ^ a`, requires circuits of size `2 ^ Ω(n)`. -/
theorem satisfiability_hard (h : ExponentiallyHardOneWayFunctionExists) : ∃ (a : ℕ) (c : ℝ), 0 < c ∧ ∀ᶠ n : ℕ in atTop,
    ∀ (m s : ℕ) (D : (Fin m → Bool) → Bool), InSize .binary D s →
      (∀ C : BoolCircuit, C.fn.inputs = n → C.size ≤ n ^ a → (D (fun i => (encode C).getD i false) = true ↔ C ∈ CircuitSAT)) →
      (2 : ℝ) ^ (c * n) ≤ s := by
  obtain ⟨G, efficient, c, hc, hard⟩ := h.bits_are_hard
  obtain ⟨size, extra, size_poly, extra_poly, inverts⟩ := invertibleIn_of_circuitSAT efficient
  obtain ⟨a, size_le⟩ := polyBounded_iff_eventually.1 size_poly
  refine ⟨a, c, hc, ?_⟩
  filter_upwards [hard extra extra_poly, size_le] with n hard size_le m s D small solves
  exact hard s (inverts n m s D small.hasCirc fun C inputs le => solves C inputs (le.trans size_le))

end ExponentiallyHardOneWayFunctionExists

end BlackBoxHypothesis
