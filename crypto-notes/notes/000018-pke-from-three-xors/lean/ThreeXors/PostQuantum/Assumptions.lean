import Mathlib
import ThreeXors.PostQuantum.AgainstGates
import ThreeXors.PostQuantum.FixingAnswers
import ThreeXors.PostQuantum.PolynomialLoss
import ThreeXors.PostQuantum.TwoDefinitionsOfGates
import ThreeXors.Paper.Translation.Tuples
import Shared.Cryptography.ExtraGates.Indist
import Shared.Quantum.Circuits.Indist

/-! # The assumptions carry over to the extra gates

For each assumption we list its games, and take the gates that keep these games hard. These are the four kinds of
requirements in the proof of Theorem 30.3. -/

noncomputable section
namespace ThreeXors.PostQuantum
open Filter Complexity Cryptography Shared Shared.Quantum
variable {Q : Set QGate} (advice : Advice)

/-- A generator with a public index, together with its lengths. -/
structure Generator : Type where
  {index seed output : ℕ}
  run : Str index → Str seed → Str output

instance : Inhabited Generator := ⟨⟨fun (w _ : Str 0) => w⟩⟩

/-- The index with the true output, and with a uniform one. -/
def Generator.pair (F : Generator) : Pair :=
  ⟨law fun x : Str F.index × Str F.seed => (x.1, F.run x.1 x.2), unif (Str F.index × Str F.output)⟩

/-- The attacker sees the positions and the outputs, and wins with any preimage. -/
def inversionGame {k : ℕ} (P : Str k → F2) (u M : ℕ) : Game :=
  ⟨(unif (Tuples (2 ^ u) M k)).bind fun T => (unif (Str (2 ^ u))).map fun x =>
    ((T, localFunction P T x), {x' : Str (2 ^ u) | localFunction P T x' = localFunction P T x})⟩

instance : Inhabited Game := ⟨inversionGame (k := 0) 0 0 0⟩

/-! ## One-wayness -/

/-- If quantum circuits invert with probability at most η < 1/2, then for suitable gates G, circuits with these gates
invert with probability at most 1/2. -/
theorem one_wayness_carries_over (hQ : IsUniversal Q) {k : ℕ} (P : Str k → F2) {m : ℕ → ℕ}
    (stretch : InFull.PolynomialStretch m) {η : ℝ} (hη : η < 1 / 2) :
    ∃ G, Simulates G Q advice ∧ Reduces (OneWay Q advice P m η) (AgainstGates.OneWay G P m) := by
  -- Take gates that keep the inversion game hard for every key length.
  obtain ⟨C, fix⟩ := fixing_answers
  obtain ⟨G, simulates, keeps⟩ :=
    fix Q advice hQ (fun i => inversionGame P (i.headD 0) (m (i.headD 0))) fun _ => Generator.pair default
  -- The bound B of that game is a polynomial in the key length and the cost. It exceeds 1/(1/2 - η).
  obtain ⟨_, c, N₀, -, stretch⟩ := stretch
  obtain ⟨gap, hgap⟩ := exists_nat_gt (1 / (1 / 2 - η))
  obtain ⟨K, loss⟩ := exists_loss C (b := fun n => n + (n ^ c * (k * n) + n ^ c) + n + gap) (by fun_prop)
  refine ⟨G, simulates, K, fun ℓ ℓ' room hard => eventually_atTop.1 ?_⟩
  filter_upwards [room, eventually_atTop.2 hard, eventually_ge_atTop N₀] with u room hard large j allowed A hA
  have loss := loss u (ℓ' u) (ℓ u) room
  have few : m u ≤ (2 ^ u) ^ c := (stretch u large).2.trans_eq (pow_mul' 2 c u)
  have short : u < 2 ^ u := Nat.lt_two_pow_self
  have positions : m u * (k * u) ≤ (2 ^ u) ^ c * (k * 2 ^ u) := Nat.mul_le_mul few (Nat.mul_le_mul_left k short.le)
  have cost : 2 ^ j ≤ 2 ^ ℓ' u := Nat.pow_le_pow_right two_pos allowed
  have pos := Nat.two_pow_pos (ℓ' u)
  generalize hB : 2 ^ u + ((2 ^ u) ^ c * (k * 2 ^ u) + (2 ^ u) ^ c) + 2 ^ u + gap + 2 * 2 ^ ℓ' u = B at loss
  have lengths : indexSize [u] + len (Tuples (2 ^ u) (m u) k × Str (m u)) + len (Str (2 ^ u)) < B := by
    have digits : len (Fin (2 ^ u)) = u := (Nat.card_fin _).trans (Nat.clog_pow 2 u one_lt_two)
    simp only [indexSize, List.sum_cons, List.sum_nil, List.length_cons, List.length_nil, len_prod, len_fun, len_F2,
      Fintype.card_fin, digits, mul_one]
    omega
  -- So the gates raise the probability of inverting from η to at most 1/2.
  have margin : η + 1 / B ≤ 1 / 2 := by
    have : 1 / (1 / 2 - η) ≤ B := hgap.le.trans (Nat.cast_le.2 (by omega))
    have := (one_div_le (sub_pos.2 hη) (Nat.cast_pos.2 (by omega))).1 this
    linarith
  exact Paper.inverts_rarely P A <| le_trans (keeps.game [u] (s := 2 ^ j) lengths (by omega) loss (hard _ le_rfl)
    (fun p => A (Paper.asString p)) (((hasCircuit_iff_hasCircWith A).1 hA).comp_proj Paper.isProj_asString)) margin

/-! ## Pseudorandomness -/

variable {advice} in
/-- A generator of the family with advantage 1/(2e) against quantum circuits has advantage 1/e against the gates. -/
theorem KeepsHard.pseudorandom {G : GateSet} {C : ℕ} {games : List ℕ → Game} {family : List ℕ → Generator}
    (keeps : KeepsHard G Q advice C games fun i => (family i).pair) {i : List ℕ} {p n m B s S e : ℕ}
    {F : Str p → Str n → Str m} (member : family i = ⟨F⟩) (he : 0 < e) (lengths : indexSize i + p + m + 2 * e < B)
    (cost : s ≤ B) (size : (B + 1) ^ C ≤ S) (h : IsPseudorandom Q advice F S (2 * e)) :
    AgainstGates.Pseudorandom G F s e := by
  have kept := @KeepsHard.pair _ _ _ _ _ _ keeps i B s S (1 / (2 * e : ℕ))
  rw [member] at kept
  have short : indexSize i + len (Str p × Str m) < B := by
    simp only [len_prod, len_fun, len_F2, Fintype.card_fin]
    omega
  have margin : (1 / (2 * e : ℕ) + 1 / B : ℝ) ≤ 1 / e := by
    have : (1 / B : ℝ) ≤ 1 / (2 * e : ℕ) :=
      one_div_le_one_div_of_le (Nat.cast_pos.2 (by omega)) (Nat.cast_le.2 (by omega))
    have half : (1 / (2 * e : ℕ) : ℝ) = 1 / e / 2 := by rw [Nat.cast_mul, div_div, mul_comm, Nat.cast_two]
    linarith
  have flat := ((kept short cost size h).mono le_rfl margin).map_proj
    (f := fun x : Str p × Str m => Sum.elim x.1 x.2) <|
    IsProj.pi fun | .inl a => (IsProj.apply a).comp IsProj.id.fst | .inr a => (IsProj.apply a).comp IsProj.id.snd
  exact (fools_iff ((Bridges.describes_bits p).pairs_unif (Bridges.describes_bits n))
    ((Bridges.describes_bits p).pairs_unif (Bridges.describes_bits m)) _ _).2 flat

/-- The generators have at most quadratically many outputs. -/
theorem outputs_le_square (u d : ℕ) : 2 ^ (u + u / d) ≤ (2 ^ u) ^ 2 := by
  rw [← pow_mul]
  exact Nat.pow_le_pow_right two_pos (by have := Nat.div_le_self u d; omega)

/-- Pseudorandomness carries over to the gates, with twice the advantage. One set of gates serves all predicates and all
advantages. -/
theorem pseudorandomness_carries_over (hQ : IsUniversal Q) (k d : ℕ) :
    ∃ G, Simulates G Q advice ∧ ∀ (P : Str k → F2) e, 0 < e →
      Reduces (GoldreichIsPseudorandom Q advice P d (2 * e)) (AgainstGates.GoldreichPseudorandom G P d e) := by
  obtain ⟨C, fix⟩ := fixing_answers
  -- Number the predicates, and take gates that keep the function pseudorandom for each predicate and key length.
  obtain ⟨predicate, listed⟩ := exists_surjective_nat (Str k → F2)
  let family : List ℕ → Generator
    | [u, a] => ⟨InFull.goldreich (predicate a) u (2 ^ (u + u / d))⟩
    | _ => default
  obtain ⟨G, simulates, keeps⟩ := fix Q advice hQ default fun i => (family i).pair
  refine ⟨G, simulates, fun P e he => ?_⟩
  obtain ⟨a, rfl⟩ := listed P
  -- The index and the output have polynomial length, so the loss is polynomial.
  obtain ⟨K, loss⟩ := exists_loss C (b := fun n => n + a + n ^ 2 * (k * n) + n ^ 2 + 2 * e) (by fun_prop)
  refine ⟨K, fun ℓ ℓ' room hard => eventually_atTop.1 ?_⟩
  filter_upwards [room, eventually_atTop.2 hard] with u room hard j allowed
  have few := outputs_le_square u d
  have short : u < 2 ^ u := Nat.lt_two_pow_self
  have positions := Nat.mul_le_mul few (Nat.mul_le_mul_left k (Nat.log2_two_pow.trans_le short.le))
  have cost : 2 ^ j ≤ 2 ^ ℓ' u := Nat.pow_le_pow_right two_pos allowed
  have pos := Nat.two_pow_pos (ℓ' u)
  have index : indexSize [u, a] = u + a + 2 := rfl
  exact keeps.pseudorandom (i := [u, a]) rfl he (by omega) (by omega) (loss u (ℓ' u) (ℓ u) room) (hard _ le_rfl)

/-! ## Local generators and the hint problem -/

variable {advice} in
/-- If the hint problem is hard for quantum circuits, then it is hard with the gates. -/
theorem KeepsHard.hints {G : GateSet} {C : ℕ} {games : List ℕ → Game} {pairs : List ℕ → Pair}
    (keeps : KeepsHard G Q advice C games pairs) : Reduces (HintProblemIsHard Q advice) (AgainstGates.HardHints G) := by
  obtain ⟨K, loss⟩ := exists_loss C (b := fun n => n + n ^ 3) (by fun_prop)
  refine ⟨K, fun ℓ ℓ' room hard => eventually_atTop.1 ?_⟩
  filter_upwards [room, eventually_atTop.2 hard] with u room hard j allowed
  have cost : 2 ^ j ≤ 2 ^ ℓ' u := Nat.pow_le_pow_right two_pos allowed
  have pos := Nat.two_pow_pos j
  exact keeps.hint (by omega) pos (le_add_left (by omega)) (loss u (ℓ' u) (ℓ u) room) (hard _ le_rfl)

/-- Local generators and the hint problem carry over together. The gates are chosen before the advantage, and so before
the generator. They keep one generator secure for each choice of the parameters that has a secure one. -/
theorem generators_carry_over (hQ : IsUniversal Q) (k d : ℕ) : ∃ G, Simulates G Q advice ∧
    Reduces (HintProblemIsHard Q advice) (AgainstGates.HardHints G) ∧
    ∀ c e, 0 < e → Reduces (LocalGeneratorsExist Q advice k d c (2 * e)) (AgainstGates.Generators G k d c e) := by
  obtain ⟨C, fix⟩ := fixing_answers
  -- For each key length 2^u, exponent c, advantage 1/e and cost 2^j, choose one generator that is secure enough.
  let lengths (c e n : ℕ) : ℕ := n + c + 3 * e + 4 + n ^ c + n ^ 2
  let Secure (u c e j : ℕ) (F : Generator) : Prop :=
    ∃ p ≤ 2 ^ (c * u), ∃ F' : InFull.LocalMaps k p (2 ^ u) (2 ^ (u + u / d)),
      F = ⟨F'.run⟩ ∧ HasCircuit F'.indexMap (2 ^ (c * u)) ∧
      IsPseudorandom Q advice F'.run ((lengths c e (2 ^ u) + 2 * 2 ^ j + 1) ^ C) (2 * e)
  let family : List ℕ → Generator
    | [u, c, e, j] => Classical.epsilon (Secure u c e j)
    | _ => default
  obtain ⟨G, simulates, keeps⟩ := fix Q advice hQ default fun i => (family i).pair
  refine ⟨G, simulates, keeps.hints, fun c e he => ?_⟩
  obtain ⟨K, loss⟩ := exists_loss C (b := fun n => n + c + 3 * e + 4 + n ^ c + n ^ 2) (by fun_prop)
  refine ⟨K, fun ℓ ℓ' room hard => eventually_atTop.1 ?_⟩
  filter_upwards [room, eventually_atTop.2 hard] with u room ⟨p₀, hp₀, F₀, circuit₀, secure₀⟩
  -- By the assumption there is such a generator, so the chosen one is secure, and the gates keep it so.
  obtain ⟨p, hp, F, member, circuit, secure⟩ := Classical.epsilon_spec (p := Secure u c e (ℓ' u))
    ⟨_, p₀, hp₀, F₀, rfl, circuit₀, QIndist.mono (secure₀ _ le_rfl) (loss u (ℓ' u) (ℓ u) room) le_rfl⟩
  refine ⟨p, F, circuit, fun j allowed => ?_⟩
  have few := outputs_le_square u d
  have short : u < 2 ^ u := Nat.lt_two_pow_self
  have level : ℓ' u < 2 ^ ℓ' u := Nat.lt_two_pow_self
  have cost : 2 ^ j ≤ 2 ^ ℓ' u := Nat.pow_le_pow_right two_pos allowed
  have index : indexSize [u, c, e, ℓ' u] = u + (c + (e + ℓ' u)) + 4 := rfl
  rw [pow_mul'] at hp
  exact keeps.pseudorandom (i := [u, c, e, ℓ' u]) member he (by simp only [lengths]; omega) (by omega) le_rfl secure

end ThreeXors.PostQuantum
