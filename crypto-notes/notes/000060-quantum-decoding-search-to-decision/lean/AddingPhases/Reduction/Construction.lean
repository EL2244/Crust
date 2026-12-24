import AddingPhases.Circuits.Coins
import AddingPhases.Reduction.Phase

/-!
# The two decoders as circuits

Sizes are counted in units of `G`, which is the paper's ĝ. The heights of the trees are `h` within a copy, where `G ≤ 2 ^ h`,
and `2L` over the `m ≤ 2 ^ (2L)` copies.
-/

noncomputable section
namespace AddingPhases
open Complexity Cryptography

variable {K : Set OracleKind} {n r c m g d G h size depth : ℕ} [NeZero c]

/-! ## The coins of the copies -/

/-- A circuit as a random test. -/
def Circuit.tests (D : Circuit K (Instance n r) F2) : Law (Test n r) := D.choice.bind fun A => law (Algorithm.answer A)

theorem Circuit.ex_accepts (D : Circuit K (Instance n r) F2) (I : Instance n r) : D.tests.ex (accepts · I) = D.prob I 1 :=
  D.choice.ex_congr fun A => (unif _).ex_congr fun o => Algorithm.mass_answer A o I

/-- A circuit within these bounds has the same outputs as the decoder with copies of `D`. -/
def Realizable (D : Circuit K (Instance n r) F2) (decoder : (Fin m → Test n r) → Instance n (r + c) → Law (Str n))
    (size depth : ℕ) : Prop :=
  ∃ R : Circuit K (Instance n (r + c)) (Str n), R.Within size depth ∧ R.prob = withCopies D.tests decoder

variable {D : Circuit K (Instance n r) F2} {decoder : (Fin m → Test n r) → Instance n (r + c) → Law (Str n)}

theorem Realizable.mono {size' depth' : ℕ} (h : Realizable D decoder size depth) (hs : size ≤ size') (hd : depth ≤ depth') :
    Realizable D decoder size' depth' :=
  h.imp fun _ ⟨within, prob⟩ => ⟨fun A hA => (within A hA).imp hs.trans' (.imp fun _ => .imp_left hd.trans_lt'), prob⟩

/-- Each copy gets its own choice of the circuit, its own permutation and its own random oracles. -/
theorem Realizable.of_samples (within : D.Within g d)
    (build : ∀ {N : Type} (kind : N → OracleKind) (T : Fin m → Tables kind → Test n r),
      (∀ j, Samples kind (T j) (g + len (Instance n r)) d) → Samples kind (fun o => decoder (T · o)) size depth) :
    Realizable D decoder (size + len (Instance n (r + c)) + len (Str n)) (depth + 1) := by
  let coins := D.choice.prod (unif (Equiv.Perm (Fin n)))
  let test (ω : Algorithm D.kind (Instance n r) F2 × Equiv.Perm (Fin n)) (o : Tables D.kind) := permuted (ω.1.answer o) ω.2
  let kind (a : Fin m × D.Oracle) := D.kind a.2
  let own : Tables kind ≃ (Fin m → Tables D.kind) := ⟨fun o j a => o (j, a), fun o a => o a.1 a.2, fun _ => rfl, fun _ => rfl⟩
  have tests (ω) (possible : ω ∈ (coins.iid (Fin m)).support) (j : Fin m) :
      Samples kind (fun o => test (ω j) (own o j)) (g + len (Instance n r)) d := by
    obtain ⟨size, layers, lt, fits⟩ := within _ (Law.mem_support_prod.1 (Law.mem_support_pi.1 possible j)).1
    have size : ((ω j).1.circuit.map Gate.size).sum + (ω j).1.ancillas + 2 * len (Instance n r) ≤ g + len (Instance n r) := by
      omega
    exact ((Algorithm.samples (kind := kind) (j, ·) (ω j).1 size fits).permuted (ω j).2).mono le_rfl lt
  obtain ⟨R, bounds, prob⟩ := exists_circuit (kind := kind) (fun a => D.kind_mem a.2) (coins.iid (Fin m))
    (μ := fun ω o => decoder fun j => test (ω j) (own o j)) fun ω possible => build kind _ (tests ω possible)
  refine ⟨R, bounds, funext₂ fun I y => (prob I y).trans ?_⟩
  have one : copy D.tests = coins.bind fun ω => law (test ω) := by
    simp only [copy, Circuit.tests, coins, law, Law.prod_bind, Law.bind_bind, Law.map_bind]
    exact D.choice.bind_congr fun A => Law.bind_comm ..
  rw [withCopies, one, Law.iid, Law.iid, Law.pi_bind, Law.ex_bind]
  refine Law.ex_congr _ fun ω => ?_
  rw [← law_pi_eq_pi, ex_law, ← ex_unif_equiv own]

/-! ## Size and depth -/

/-- `G` and `T` are large enough to serve as the paper's ĝ and d̂, and `h` as log₂ ĝ rounded up. -/
structure Hats (n r L g d G T h : ℕ) : Prop where
  nineteen_le : 19 ≤ L
  size : g + 13 * (L * (r * (n + 1))) ≤ G
  height : G ≤ 2 ^ h
  depth : d + 3 * L + 2 * h ≤ T + 2

variable [NeZero n] [NeZero r] [NeZero m] {L T : ℕ} [NeZero (2 * L)]

theorem len_instance (n r : ℕ) : len (Instance n r) = r * (n + 1) := by simp [mul_add]

omit [NeZero n] [NeZero (2 * L)] in
/-- The instance and `x` are small beside ĝ. -/
theorem Hats.input (hats : Hats n r L g d G T h) : 6 * (len (Instance n (r + 2 * L)) + n) ≤ G := by
  have row := Nat.le_mul_of_pos_left (n + 1) (NeZero.pos r)
  have := Nat.mul_le_mul_left L row
  have := Nat.mul_le_mul_right (r * (n + 1)) hats.nineteen_le
  have := hats.size
  rw [len_instance, add_mul, mul_assoc]; omega

omit [NeZero n] in
/-- The circuit `U` has size at most 2ĝ. -/
theorem Hats.vote (hats : Hats n r L g d G T h) {N : Type} {kind : N → OracleKind} {D : Tables kind → Test n r}
    (hD : Samples kind D (g + len (Instance n r)) d) :
    Samples kind (fun o (p : Instance n (r + 2 * L) × Str n) => vote (D o) p.1 p.2) (2 * G) T := by
  obtain ⟨large, size, height, depth⟩ := hats
  have := Nat.le_mul_of_pos_left (n + 1) (NeZero.pos r)
  have := Nat.le_mul_of_pos_right r n.add_one_pos
  have := Nat.mul_le_mul_right (r * (n + 1)) large
  refine (hD.vote (h := h) (by omega) (by omega)).mono ?_ (by omega)
  rw [len_instance, add_mul, mul_assoc, mul_assoc]; omega

theorem realizable_addPhases (within : D.Within g d) (hats : Hats n r L g d G T h) (copies : m ≤ 2 ^ (2 * L)) :
    Realizable D (addPhases (m := m) (c := 2 * L)) (59 * m * G) (8 * T) := by
  refine (Realizable.of_samples within fun _ _ tests =>
    samples_addPhases (fun j => hats.vote (tests j)) hats.input hats.height copies).mono ?_ ?_
  · have := Nat.le_mul_of_pos_left G (NeZero.pos m)
    have := hats.input
    rw [mul_left_comm m, mul_assoc, show len (Str n) = n by simp]; omega
  · have := hats.depth
    have := hats.nineteen_le
    omega

theorem realizable_singlePasses (within : D.Within g d) (hats : Hats n r L g d G T h) (copies : m ≤ 2 ^ (2 * L)) :
    Realizable D (singlePasses (m := m) (c := 2 * L)) (17 * m * G) (4 * T) := by
  refine (Realizable.of_samples within fun _ _ tests =>
    samples_singlePasses (fun j => hats.vote (tests j)) hats.input hats.height copies).mono ?_ ?_
  · have := Nat.le_mul_of_pos_left G (NeZero.pos m)
    have := hats.input
    rw [mul_left_comm m, mul_assoc, show len (Str n) = n by simp]; omega
  · have := hats.depth
    have := hats.nineteen_le
    omega

end AddingPhases
