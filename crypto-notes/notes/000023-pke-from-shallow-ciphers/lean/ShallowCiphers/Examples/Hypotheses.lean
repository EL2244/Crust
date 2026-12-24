import ShallowCiphers.Definitions.OtherHypotheses
import ShallowCiphers.Definitions.Generators
import ShallowCiphers.Imported.Programs
import ShallowCiphers.Prediction.Pseudorandomness

/-! # Tests of the other hypotheses

Pseudorandomness can be met once the key may be long, and it fails without depth or without a key. Guessing does not solve
a hint problem, and brute force does. Each form of circular security fails for an object that gives its key away. -/

noncomputable section
namespace ShallowCiphers
open Complexity Cryptography Filter

/-! ## Pseudorandomness -/

/-- A cipher whose key is its codebook is pseudorandom at every exponent. -/
theorem exists_pseudorandom_cipher : ∃ E : CipherFamily, ∀ s, E.Pseudorandom s := by
  let read (n : ℕ) : Str (2 ^ n * n) ≃ (Str n → Str n) := Fintype.equivOfCardEq (by simp [← pow_mul, mul_comm])
  refine ⟨⟨Set.univ, .of_forall fun y => ⟨y, trivial, le_rfl, by omega⟩, _, fun n => read n⟩,
    fun s => .of_forall fun n _ => ⟨(randomPermutation n).map (read n).symm, fun D _ => ?_⟩⟩
  simp [Law.pr_map]

/-- A table of depth 0 is an input bit or a constant, so four of its entries add up to 0. -/
theorem depth_zero_does_not_look_random (μ : ℕ) : ¬CanLookRandom (μ + 2) (HasDepth · 0) 3 (1 / 3) := by
  rintro ⟨D, flat, random⟩
  let a : Str (μ + 2) := Pi.single 0 1
  let b : Str (μ + 2) := Pi.single 1 1
  let test : Table (μ + 2) →+ F2 := .mk' (fun f => f 0 + f a + (f b + f (a + b))) fun _ _ => by simp; ring
  have entry (x) : IsProj fun f : Table (μ + 2) => f x := IsProj.apply (δ := fun _ => F2) x
  have size : HasCirc test 3 := ((entry 0).op (· + ·) (entry a)).op (· + ·) ((entry b).op (· + ·) (entry (a + b)))
  have never : D.pr (test · = 1) = 0 := Law.pr_eq_zero_iff.2 fun f drawn => F2.ne_one_iff.2 <| by
    have twice (c : F2) : c + c = 0 := CharTwo.add_self_eq_zero c
    cases flat f drawn with
    | leaf wire =>
      rcases wire with ⟨i, rfl⟩ | ⟨c, rfl⟩
      · change (0 : F2) + a i.1 + (b i.1 + (a i.1 + b i.1)) = 0
        linear_combination twice (a i.1) + twice (b i.1)
      · change c + c + (c + c) = 0
        simp [twice]
  have onto : Function.Surjective test := fun c => ⟨Pi.single 0 c, by
    have (x : Str (μ + 2)) (i) (h : x i = 1) : x ≠ 0 := fun zero => by simp [zero] at h
    simp [test, this a 0 (by simp [a]), this b 1 (by simp [b]), this (a + b) 0 (by simp [a, b])]⟩
  have half : (unif (Table (μ + 2))).pr (test · = 1) = 1 / 2 := by
    simpa using pr_eq_of_unif (law_of_surjective test onto) 1
  have close := random _ size
  rw [never, half] at close
  norm_num at close

/-- A generator can output its key. -/
theorem exists_generator_without_stretch (l L : ℕ) : Nonempty (Generator l l 0 1 L) := ⟨{
  publicLength := 0
  seed := unif _
  output i z := z.1 i
  size _ := IsProj.hasCirc (by fun_prop)
  reads_few _ := ⟨∅, le_rfl, fun _ _ _ _ => rfl⟩
  program _ _ := .of_proj (by fun_prop)
  pseudorandom := (Indist.of_eq (law_bijective Prod.swap_bijective)).mono le_rfl (by positivity) }⟩

/-- Without a key, an output can be computed from the public string. -/
theorem no_generator_without_key {N t B L : ℕ} (large : 2 ≤ L) (small : t < 2 ^ L) : IsEmpty (Generator 0 (N + 1) t B L) := by
  refine ⟨fun G => ?_⟩
  have close := G.pseudorandom (fun z => z.2 0 + G.output 0 (0, z.1)) <| HasCirc.mono
    ((IsProj.hasCirc (s := 0) (by fun_prop)).op (· + ·) ((G.size 0).comp_proj (by fun_prop))) (by omega)
  have never : G.seed.pr (fun z => G.output 0 z + G.output 0 (0, z.2) = 1) = 0 := Law.pr_eq_zero _ fun (key, χ) => by
    rw [Subsingleton.elim key 0, CharTwo.add_self_eq_zero]
    exact zero_ne_one
  have half (c : F2) : (unif (Fin (N + 1) → F2)).pr (· 0 + c = 1) = 1 / 2 := by
    simpa [← eq_sub_iff_add_eq] using pr_eq_of_unif (law_apply (K := fun _ : Fin (N + 1) => F2) 0) (1 - c)
  have tiny : (1 : ℝ) / 2 ^ L ≤ 1 / 2 ^ 2 := one_div_pow_le_one_div_pow_of_le one_le_two large
  rw [Law.pr_map, never, pr_unif_prod] at close
  simp only [half, Law.ex_const] at close
  linarith [(abs_le.1 close).1]

/-! ## Satisfiability -/

theorem satisfiable_without_clauses (v : ℕ) : Satisfiable v 0 := ⟨0, fun _ _ _ present => absurd present zero_ne_one⟩

theorem not_satisfiable_with_all_clauses (v : ℕ) : ¬Satisfiable (v + 1) 1 := fun ⟨x, satisfies⟩ => by
  simpa using satisfies (0, x 0 + 1) (0, x 0 + 1) (0, x 0 + 1) rfl

/-- The four gates are 1, OR, AND and 0. -/
theorem deMorgan_gates (x : Str 2) (θ : Fin 4) :
    (DeMorgan.gate θ (.leaf (some 0) 0) (.leaf (some 1) 0)).val x = ![1, x 0 + x 1 + x 0 * x 1, x 0 * x 1, 0] θ := by
  simp only [DeMorgan.val, Option.elim_some, add_zero]
  generalize x 0 = a, x 1 = b
  decide +revert

/-! ## Circular security -/

/-- Without labels there is nothing to see, and a guess is not a solution. -/
theorem no_solver_without_labels (φ : Str 1 → Fin 1 → Str 0) {Z : ℕ} (pos : 0 < Z) : ¬HasSolver φ Z := by
  intro solved
  obtain ⟨solver, -, finds⟩ := solved 0
  have blind (b : F2) : solver.ex (fun A => (planted (φ fun _ => b) fun _ => b).pr (A · = b)) = solver.pr (· 0 = b) :=
    solver.ex_congr fun A => by
      simp only [Subsingleton.elim (α := Fin 1 → F2 → Str 0) _ 0]
      split_ifs with h <;> simp [h]
  have zero := (finds fun _ => 0).trans_eq (blind 0)
  have one := (finds fun _ => 1).trans_eq (blind 1)
  simp only [← F2.ne_one_iff, Law.pr_not] at zero
  have : (0 : ℝ) < 1 / Z := by positivity
  linarith

/-- Every map with long enough labels is solved by trying all values of the hidden bits. So the problem can be hard only for
lack of gates. -/
theorem hidden_bits_can_be_tried {m L : ℕ} (long : m + 2 ≤ L) (φ : Str m → Fin m → Str L) :
    HasSolver φ (2 ^ m * (m * L + 1) + 4) := by
  intro q
  let fits (x : Str m) (Y : Fin m → F2 → Str L) : F2 := if (fun i => Y i (x i)) = φ x then 1 else 0
  let A (Y : Fin m → F2 → Str L) : F2 := ∏ x with x q = 1, (fits x Y + 1) + 1
  have accepts (Y) : A Y = 1 ↔ ∃ x, x q = 1 ∧ (fun i => Y i (x i)) = φ x := by
    simp [A, fits, Finset.prod_eq_zero_iff, CharTwo.add_eq_zero]
  have test (x) : HasCirc (fits x) (m * L) := by
    simpa using (hasCirc_eq_const (φ x)).comp_proj (f := fun (Y : Fin m → F2 → Str L) i => Y i (x i)) (by fun_prop)
  have none := HasCirc.prod_unary (Finset.univ.filter fun x : Str m => x q = 1) (fun _ b => b + 1) fun x _ => test x
  have size : HasCirc A (2 ^ m * (m * L + 1) + 4) := by
    refine (none.op (· + ·) ((IsProj.const 1).hasCirc (s := 0))).mono ?_
    have few : (Finset.univ.filter fun x : Str m => x q = 1).card ≤ 2 ^ m := (Finset.card_le_univ _).trans (by simp)
    linarith [Nat.mul_le_mul_right (m * L + 1) few]
  have small : 1 / ((2 ^ m * (m * L + 1) + 4 : ℕ) : ℝ) ≤ 1 / 4 :=
    one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast Nat.le_add_left ..)
  clear_value A
  refine ⟨.pure A, by simpa using size, fun hidden => ?_⟩
  change _ ≤ (unif (Fin m → F2 → Str L)).pr fun noise =>
    A (fun i b => if b = hidden i then φ hidden i else noise i b) = hidden q
  -- The answer is right unless the uniform entry happens to be a label.
  have coincidence : (unif (Fin m → F2 → Str L)).pr (fun noise => ∃ x, noise q 1 = φ x q) ≤ 1 / 4 := by
    have uniform : (law fun noise : Fin m → F2 → Str L => noise q 1) = unif (Str L) :=
      (law_comp (law_apply (K := fun _ => F2 → Str L) q) fun f => f 1).trans (law_apply (K := fun _ : F2 => Str L) 1)
    refine le_trans (le_of_eq ?_) ((pr_described_le (φ · q)).trans ?_)
    · rw [← uniform, pr_law]
    · rw [div_le_div_iff₀ (Nat.cast_pos.2 Fintype.card_pos) (by norm_num), one_mul]
      exact_mod_cast (by simpa [pow_add] using Nat.pow_le_pow_right two_pos long :
        Fintype.card (Str m) * 4 ≤ Fintype.card (Str L))
  refine le_trans ?_ (Law.pr_mono _ (E := fun noise => ¬∃ x, noise q 1 = φ x q) fun noise differ => ?_)
  · rw [Law.pr_not]
    linarith
  · rcases F2.eq_zero_or_one (hidden q) with bit | bit <;> rw [bit]
    · rw [← F2.ne_one_iff, Ne, accepts]
      rintro ⟨x, here, same⟩
      exact differ ⟨x, by simpa [here, bit] using congrFun same q⟩
    · rw [accepts]
      exact ⟨hidden, bit, by simp⟩

/-- The one-time pad for one bit. -/
def oneTimePad : SecretKeyScheme 1 where
  keyLength := 1
  coins := 0
  ciphertextLength := 1
  enc k b _ _ := k 0 + b
  dec z := z.1 0 + z.2 0
  correct k b _ := by rw [← add_assoc, CharTwo.add_self_eq_zero, zero_add]
  small := ⟨le_rfl, le_rfl, IsProj.op (· + ·) (by fun_prop) (by fun_prop)⟩

/-- It hides one bit that does not depend on the key. -/
theorem one_time_pad_hides_one_bit (b : F2) :
    oneTimePad.encryptions (fun (_ : Fin 1) _ => b) = oneTimePad.encryptions fun _ _ => 0 := by
  have shift := law_comp (law_bijective (e := fun z : Str 1 × (Fin 1 → Str 0) => (z.1 + fun _ => b, z.2))
    ((Equiv.addRight _).prodCongr (.refl _)).bijective) fun z (_ _ : Fin 1) => z.1 0 + 0
  refine Eq.trans ?_ shift
  simp only [add_zero]
  rfl

/-- But it turns its own key into 0. -/
theorem one_time_pad_is_not_kdm_secure {Z : ℕ} (large : 3 ≤ Z) : ¬oneTimePad.AffineKDM Z := by
  intro secure
  have close := secure 1 (by omega) (fun _ _ => 1) 0 (fun y => y 0 (0 : Fin 1)) (IsProj.hasCirc (by fun_prop))
  let Coins := Str 1 × (Fin 1 → Str 0)
  change |(unif Coins).pr (fun z => z.1 0 + ((fun _ => 1) ⬝ᵥ z.1 + 0) = 1) - (unif Coins).pr (·.1 0 + 0 = 1)| ≤ _ at close
  have never : (unif Coins).pr (fun z => z.1 0 + ((fun _ => 1) ⬝ᵥ z.1 + 0) = 1) = 0 :=
    Law.pr_eq_zero _ fun z => by simp [dotProduct, CharTwo.add_self_eq_zero]
  have half : (unif Coins).pr (·.1 0 + 0 = 1) = 1 / 2 := by
    simpa using pr_eq_of_unif (law_of_surjective (.mk' (fun z : Coins => z.1 0) fun _ _ => rfl)
      fun c => ⟨(fun _ => c, 0), rfl⟩) 1
  have small : (1 : ℝ) / Z ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast large)
  rw [never, half] at close
  linarith [(abs_le.1 close).1]

/-- Let the first label begin with the bit that selects its place. That bit is uniform, but the generator is not hinting:
its first row never begins with 1 at the place 0 and 0 at the place 1. -/
theorem label_that_shows_its_place_is_not_hinting {p m Z : ℕ}
    {G : Str p × Str (m + 1) → Str (m + 1) × (Fin (m + 1) → Str (m + 1))} (shows : ∀ z, (G z).2 0 0 = z.2 0)
    (large : 5 ≤ Z) : ¬IsHinting G Z := by
  intro hinting
  let Output := Str p × Str (m + 1) × (Fin (m + 1) → F2 → Str (m + 1))
  let row : Output →+ F2 × F2 := .mk' (fun y => (y.2.2 0 0 0, y.2.2 0 1 0)) fun _ _ => rfl
  have close := hinting (fun y => if row y = (1, 0) then 1 else 0) <| HasCirc.mono
    ((hasCirc_eq_const ((1, 0) : F2 × F2)).comp_proj (f := fun y : Output => (y.2.2 0 0 0, y.2.2 0 1 0)) (by fun_prop))
    (le_trans (by simp) large)
  have quarter : (unif Output).pr (row · = (1, 0)) = 1 / 4 := by
    simpa using pr_eq_of_unif (law_of_surjective row fun c => ⟨(0, 0, fun _ b _ => if b = 0 then c.1 else c.2), by simp [row]⟩)
      (1, 0)
  have never (w x) : (planted (G (w, x)).2 x).pr (fun Y => row (w, (G (w, x)).1, Y) = (1, 0)) = 0 := by
    rw [planted, pr_law]
    exact Law.pr_eq_zero _ fun noise => by rcases F2.eq_zero_or_one (x 0) with bit | bit <;> simp [row, shows, bit]
  have small : (1 : ℝ) / Z ≤ 1 / 5 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast large)
  simp only [ite_eq_left_iff, zero_ne_one, imp_false, not_not, Law.pr_bind, Law.pr_map, never, Law.ex_const] at close
  rw [quarter] at close
  linarith [(abs_le.1 close).1]

/-- A scheme that masks a bit of the message with a bit of the key turns that bit of the key into 0. -/
theorem masking_with_a_key_bit_is_not_kdm_secure {m T Z : ℕ} (S : BlockScheme (m + 1) T) (j : Fin S.ciphertextLength)
    (masks : ∀ k message r, S.enc k message r j = message 0 0 + k 0) (large : 3 ≤ Z) : ¬S.ProjectionKDM Z := by
  intro secure
  have close := secure (fun _ _ => 0) (fun _ _ b => b) (· j) (IsProj.hasCirc (by fun_prop))
  let Coins := Str (m + 1) × Str S.coins
  have half : (unif Coins).pr (·.1 0 = 1) = 1 / 2 := by
    simpa using pr_eq_of_unif (law_of_surjective (.mk' (fun z : Coins => z.1 0) fun _ _ => rfl)
      fun c => ⟨(fun _ => c, 0), rfl⟩) 1
  have small : (1 : ℝ) / Z ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast large)
  simp only [pr_law, masks, CharTwo.add_self_eq_zero, zero_ne_one, Law.pr_false, Pi.zero_apply, zero_add] at close
  rw [half] at close
  linarith [(abs_le.1 close).1]

end ShallowCiphers
