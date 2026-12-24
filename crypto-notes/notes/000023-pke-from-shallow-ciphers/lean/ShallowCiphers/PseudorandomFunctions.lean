import ShallowCiphers.Formulas

/-! # A pseudorandom function meets both hypotheses

Under a fixed key it is a pseudorandom formula. And its key is a short witness, which certifies that n + 2 given bits are
values of the function. At most a quarter of all strings have such a witness, so deciding whether there is one tells the
function from a random one. -/

noncomputable section
namespace ShallowCiphers
open Complexity Cryptography Filter

variable {n m d : ℕ}

theorem formulas_of_pseudorandom_function {F : (n : ℕ) → Str n × Str n → F2} {c : ℕ} {s : ℝ} (pos : 0 < s)
    (h : ∀ᶠ n in atTop, HasDepth (F n) (c * n.log2) ∧
      ∃ keys : Law (Str n), Pseudorandom (keys.map fun k x => F n (k, x)) (expSize s n) (1 / 3)) :
    PseudorandomFormulasExist := by
  refine secure_functions_give_formulas c s pos <| h.mono fun n ⟨shallow, keys, random⟩ => ⟨_, fun f drawn => ?_, random⟩
  obtain ⟨k, -, rfl⟩ := Law.mem_support_map.1 drawn
  exact shallow.comp_proj (f := fun x => (k, x)) (by fun_prop)

/-- Checks that the function has the values y at the points x under the key k. -/
def keyVerifier (F : Str n × Str n → F2) (x : Fin m → Str n) : Str m × Str n → F2 :=
  fun (y, k) => ∏ i, (y i + F (k, x i) + 1)

theorem keyVerifier_eq_one {F : Str n × Str n → F2} {x : Fin m → Str n} {y : Str m} {k : Str n} :
    keyVerifier F x (y, k) = 1 ↔ y = fun i => F (k, x i) := by
  simp [keyVerifier, F2.prod_add_add_one y fun i => F (k, x i)]

theorem hasDepth_keyVerifier {F : Str n × Str n → F2} (shallow : HasDepth F d) (x : Fin m → Str n) {e : ℕ}
    (few : m ≤ 2 ^ e) : HasDepth (keyVerifier F x) (d + 1 + e) :=
  HasDepth.prod (f := fun i (p : Str m × Str n) => p.1 i + F (p.2, x i) + 1) (by simpa using few) fun i =>
    .gate (· + · + 1) (.of_proj (by fun_prop)) (shallow.comp_proj (f := fun p : Str m × Str n => (p.2, x i)) (by fun_prop))

theorem existence_of_key_is_hard {F : Str n × Str n → F2} {x : Fin (n + 2) → Str n} {keys : Law (Str n)} {Z : ℕ}
    (distinct : Function.Injective x) (random : Pseudorandom (keys.map fun k x => F (k, x)) Z (1 / 3)) :
    ¬DecidedInSize (fun y => ∃ k, keyVerifier F x (y, k) = 1) Z := by
  rintro ⟨A, size, decides⟩
  simp only [keyVerifier_eq_one] at decides
  have values := random.map_proj (f := fun (f : Table n) i => f (x i)) (by fun_prop) (law_restrict distinct)
  have close := (abs_le.1 (values A size)).2
  simp only [decides, Law.pr_map] at close
  have real : keys.pr (fun k => ∃ k', (fun i => F (k, x i)) = fun i => F (k', x i)) = 1 := keys.pr_eq_one fun k => ⟨k, rfl⟩
  have ideal := pr_described_le fun (k : Str n) i => F (k, x i)
  have quarter : (Fintype.card (Str n) : ℝ) / Fintype.card (Str (n + 2)) = 1 / 4 := by
    simp only [Fintype.card_fun, ZMod.card, Fintype.card_fin]
    push_cast
    field
  linarith

theorem short_witnesses_of_pseudorandom_function {F : (n : ℕ) → Str n × Str n → F2} {c : ℕ} {s : ℝ}
    (h : ∀ᶠ n in atTop, HasDepth (F n) (c * n.log2) ∧
      ∃ keys : Law (Str n), Pseudorandom (keys.map fun k x => F n (k, x)) (expSize s n) (1 / 3)) :
    ShortWitnessesAreHard s := by
  refine ⟨c + 4, ?_⟩
  filter_upwards [h, eventually_ge_atTop 2, show ∀ᶠ n : ℕ in atTop, n + 2 ≤ 2 ^ n by growth]
    with n ⟨shallow, keys, random⟩ large enough
  obtain ⟨x, distinct⟩ := exists_code (Fin (n + 2)) (k := n) (by simpa using enough)
  have log : 1 ≤ n.log2 := (Nat.le_log2 (by omega)).2 large
  have short : n + 2 ≤ n ^ (c + 4) := le_trans (by nlinarith) (Nat.pow_le_pow_right (by omega) (by omega : 2 ≤ c + 4))
  have depth := hasDepth_keyVerifier shallow x (e := n.log2 + 2) (by have := @Nat.lt_log2_self n; rw [pow_succ]; omega)
  exact ⟨n + 2, short, _, depth.mono (by linarith), existence_of_key_is_hard distinct random⟩

end ShallowCiphers
