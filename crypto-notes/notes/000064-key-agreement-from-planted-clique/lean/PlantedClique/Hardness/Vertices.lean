import PlantedClique.Contiguity.Sampling
import PlantedClique.Companion.Hypergraphs

/-!
# Finding a hidden set vertex by vertex

Both reductions of Section 10 divide the vertices into parts, each of which gets its share of the hidden set, and then
test each vertex in turn. If every one of these tests is very reliable, as in Lemma 10.4, then they give the set at
once.
-/

noncomputable section

namespace PlantedClique

open CliqueToHypergraph Complexity Finset

variable {A X : Type} {n N s : ℕ}

/-! ## Parts -/

/-- The vertices of `S` in the part `a`, if the vertex number `i` of that part is `vertex (a, i)`. -/
def hiddenIn (vertex : A × Fin n ↪ Fin N) (S : Finset (Fin N)) (a : A) : Finset (Fin n) := {i | vertex (a, i) ∈ S}

/-- The set `S` has at least `k` vertices in every part. -/
def Spread (vertex : A × Fin n ↪ Fin N) (k : ℝ) (S : Finset (Fin N)) : Prop := ∀ a, k ≤ #(hiddenIn vertex S a)

theorem card_hiddenIn (vertex : A × Fin n ↪ Fin N) (S : Finset (Fin N)) (a : A) :
    #(hiddenIn vertex S a) = #(S ∩ univ.image fun i => vertex (a, i)) := by
  rw [← card_image_of_injective _ (vertex.injective.comp (Prod.mk_right_injective a))]
  congr 1
  grind [hiddenIn]

theorem card_hiddenIn_le (vertex : A × Fin n ↪ Fin N) (S : Finset (Fin N)) (a : A) : #(hiddenIn vertex S a) ≤ #S :=
  (card_hiddenIn vertex S a).trans_le (card_le_card inter_subset_left)

/-- If each part has a fraction `1 / p` of the vertices, then each nearly always gets half its share of a uniform
set. -/
theorem pr_not_spread_le [Fintype A] {p : ℕ} (vertex : A × Fin n ↪ Fin (p * n)) (pos : 0 < p) (fits : s ≤ p * n)
    {k : ℝ} (share : 2 * p * k ≤ s) :
    (uniformSubset (p * n) s).pr (¬Spread vertex k ·) ≤ Fintype.card A * Real.exp (-(k / p)) := by
  have half : k ≤ 1 / p * s / 2 := by field_simp; linarith
  have exponent : k / p ≤ (1 / p) ^ 2 * s / 2 := by field_simp; linarith
  simp only [Spread, not_forall, not_le, card_hiddenIn]
  refine Law.pr_exists_le_card_mul_const _ fun a => ?_
  set part := univ.image fun i => vertex (a, i)
  have size : #part = n :=
    (card_image_of_injective _ (vertex.injective.comp (Prod.mk_right_injective a))).trans (card_fin n)
  have fraction : (1 / p : ℝ) * (p * n : ℕ) = #part := by rw [size]; push_cast; field_simp
  calc _ ≤ (uniformSubset (p * n) s).pr fun S => (#(S ∩ part) : ℝ) < 1 / p * s / 2 :=
        Law.pr_mono _ fun S few => few.trans_le half
    _ ≤ Real.exp (-((1 / p) ^ 2 * s / 2)) := pr_uniformSubset_few fits part (by positivity) fraction.le
    _ ≤ Real.exp (-(k / p)) := by gcongr

/-! ## Testing each vertex -/

/-- Under the law `μ`, the tests `g y` *reveal* the set `S`. Each is at least `3 t` if its vertex `y` is in `S` and at
most `t` if it is not, except with probability `ζ`. -/
structure Reveals (g : Fin N → X → ℝ) (t ζ : ℝ) (μ : Law X) (S : Finset (Fin N)) : Prop where
  inside : ∀ y ∈ S, μ.pr (g y · < 3 * t) ≤ ζ
  outside : ∀ y ∉ S, μ.pr (t < g y ·) ≤ ζ

/-- Suppose that each vertex has a random circuit that says whether it is hidden, and errs with probability at most `ε`
if the hidden set is `usual`. Then, by a union bound, these circuits together find the set. -/
theorem findable_of_verdicts [Bits X] {hide : Finset (Fin N) → Law X} {verdict : Fin N → X → Law Bool}
    {usual : Finset (Fin N) → Prop} {Z : ℕ} {ε : ℝ} (fits : s ≤ N) (hε : 0 ≤ ε) (small : ∀ y, RandomCirc Z (verdict y))
    (correct : ∀ S, usual S → ∀ y, (((hide S).bind (verdict y)).pr fun b => ¬(b ↔ y ∈ S)) ≤ ε)
    (rare : N * ε + (uniformSubset N s).pr (¬usual ·) ≤ 0.05) : Findable hide s (N * Z) 0.95 := by
  let failure (S : Finset (Fin N)) : ℝ := (hide S).ex fun x => (Law.pi (verdict · x)).pr fun V => ¬∀ y, V y ↔ y ∈ S
  have union (S) (ok : usual S) : failure S ≤ N * ε := by
    simp only [failure, not_forall]
    grw [Law.pr_exists_le]
    simp only [Law.ex_sum, fun x y => Law.pr_pi_apply (verdict · x) y fun b => ¬(b ↔ y ∈ S)]
    exact (sum_le_sum fun y _ => correct S ok y).trans (by simp)
  have average : (uniformSubset N s).ex failure ≤ N * ε + (uniformSubset N s).pr (¬usual ·) :=
    Law.ex_le_add_pr _ (by positivity) (fun _ => Law.ex_le_const _ fun _ => Law.pr_le_one _ _) (by simpa)
  -- Fix the coins.
  obtain ⟨find, circuit, good⟩ := (RandomCirc.pi small).exists_circuit
    ((uniformSubset N s).bind fun S => (hide S).map (S, ·)) Prod.snd fun z V => if ∀ y, V y ↔ y ∈ z.1 then 1 else 0
  simp only [failure, Law.pr_not, Law.ex_sub, Law.ex_const] at average rare
  simp only [Law.ex_bind, Law.ex_map, ← Law.pr_eq] at good
  exact (findable_iff fits).1 ⟨find, circuit.hasCirc.mono (by simp), by linarith⟩

/-- If tests reveal every `usual` set, at a threshold that is not too small, then a circuit finds the hidden set by
estimating them all. -/
theorem findable_of_reveals : ∃ K : ℕ, ∀ (X : Type) [Bits X] (N s Z : ℕ) (hide : Finset (Fin N) → Law X)
    (g : Fin N → X → ℝ) (t ζ : ℝ) (usual : Finset (Fin N) → Prop), 2 ≤ Z → s ≤ N → 0 ≤ ζ → 1 / Z ≤ t →
    (∀ y, Tossable Z (g y)) → (∀ S, usual S → Reveals g t ζ (hide S) S) →
    N * (1 / Z + ζ) + (uniformSubset N s).pr (¬usual ·) ≤ 0.05 → Findable hide s (N * Z ^ K) 0.95 := by
  obtain ⟨K, distinguish⟩ := exists_distinguisher
  refine ⟨K, fun X _ N s Z hide g t ζ usual hZ fits hζ gap tests reveals => ?_⟩
  choose above small correct using fun y => distinguish X Z (g y) t (3 * t) hZ (tests y) (by linarith)
  refine findable_of_verdicts fits (by positivity) small fun S ok y => ?_
  obtain ⟨rejects, accepts⟩ := correct y (hide S)
  by_cases hidden : y ∈ S
  · simp only [hidden, iff_true, Bool.not_eq_true]
    linarith [(reveals S ok).inside y hidden]
  · simp only [hidden, iff_false, not_not]
    linarith [(reveals S ok).outside y hidden]

end PlantedClique
