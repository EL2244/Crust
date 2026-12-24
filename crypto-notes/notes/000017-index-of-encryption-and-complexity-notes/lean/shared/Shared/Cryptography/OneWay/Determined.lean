import Shared.Cryptography.OneWay.NextBits
import Shared.Probability.RandomLinear

/-!
# A secret that is determined but hard to find

The coins `ρ` give a view `f ρ` and a secret `b ρ`, which the view often determines. Inverting `f` need not reveal the
secret, since the inverter may choose an unusual preimage. Following Impagliazzo and Luby, we append to the view just
enough inner products with `ρ` to single it out. An inverter then has to return `ρ` itself, and when the inner products are
guessed, it returns a typical preimage often enough.
-/

noncomputable section
namespace Cryptography
open Complexity Finset

/-- It is rare that the secret is the one that `d` names, although few preimages of the view have this secret. -/
theorem pr_named_unusual_le {X Y B : Type} [Fintype X] [Nonempty X] [DecidableEq Y] [DecidableEq B] (f : X → Y) (b : X → B)
    (d : Y → B) {θ : ℝ} (hθ : 0 ≤ θ) :
    ((unif X).pr fun x => d (f x) = b x ∧ preimages (fun x => (f x, b x)) x < θ * preimages f x) ≤ θ := by
  classical
  obtain ⟨U, hU⟩ : ∃ U : Finset X, ∀ x, x ∈ U ↔ d (f x) = b x ∧ preimages (fun x => (f x, b x)) x < θ * preimages f x :=
    ⟨univ.filter fun x => d (f x) = b x ∧ preimages (fun x => (f x, b x)) x < θ * preimages f x, by simp⟩
  rw [← Law.pr_congr _ hU, pr_unif_mem, div_le_iff₀ (Nat.cast_pos.2 Fintype.card_pos), ← card_univ,
    card_eq_sum_card_fiberwise (f := f) (t := univ.image f) (s := U) fun x _ => by simp,
    card_eq_sum_card_fiberwise (f := f) (t := univ.image f) (s := univ) fun x _ => by simp, Nat.cast_sum, Nat.cast_sum,
    mul_sum]
  refine sum_le_sum fun y _ => ?_
  generalize hT : filter (fun x => f x = y) U = T
  have mem (x) : x ∈ T ↔ (d (f x) = b x ∧ preimages (fun x => (f x, b x)) x < θ * preimages f x) ∧ f x = y := by
    simp [← hT, hU]
  rcases T.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · rw [card_empty, Nat.cast_zero]
    positivity
  obtain ⟨⟨named, few⟩, rfl⟩ := (mem x).1 hx
  refine le_trans (Nat.cast_le.2 (card_le_card fun x' hx' => ?_)) few.le
  obtain ⟨⟨named', -⟩, same⟩ := (mem x').1 hx'
  simp [← named, ← named', same]

variable {Y B : Type} {a N : ℕ}

/-- The view, with public vectors and the first `i` of their inner products with the coins. -/
def withHash (f : Str a → Y) (i : ℕ) (w : (Fin N → Str a) × Str a) : (Fin N → Str a) × Y × Str N :=
  (w.1, f w.2, entriesBefore i fun j => w.1 j ⬝ᵥ w.2)

theorem pr_same_hash_le {i : ℕ} (hi : i ≤ N) {x x' : Str a} (ne : x ≠ x') :
    ((unif (Fin N → Str a)).pr fun H => (entriesBefore i fun j => H j ⬝ᵥ x) = entriesBefore i fun j => H j ⬝ᵥ x') ≤
      1 / 2 ^ i := by
  have universal : ((unif (Fin i → Str a)).pr fun H => (fun j => H j ⬝ᵥ x) = fun j => H j ⬝ᵥ x') ≤ 1 / Nat.card (Str i) :=
    isUniversalHash_mulVec (m := Fin i) (n := Fin a) (F := F2) x x' ne
  rw [unif_fun, Law.iid, ← Law.pi_map_comp (fun _ : Fin N => unif (Str a)) (Fin.castLE_injective hi), ← unif_pi] at universal
  rw [Law.pr_map, show (Nat.card (Str i) : ℝ) = 2 ^ i by simp] at universal
  refine le_trans (Law.pr_mono _ fun H e => ?_) universal
  funext j
  simpa [entriesBefore] using congrFun e (Fin.castLE hi j)

/-- With `K` inner products to spare, the coins are almost always singled out. -/
theorem pr_second_preimage_le [DecidableEq Y] (f : Str a → Y) (x : Str a) {i K : ℕ} (hi : i ≤ N)
    (enough : preimages f x * 2 ^ K ≤ 2 ^ i) :
    ((unif (Fin N → Str a)).pr fun H => ∃ x' ≠ x, withHash f i (H, x') = withHash f i (H, x)) ≤ 1 / 2 ^ K := by
  refine ((Law.pr_mono _ fun H ⟨x', ne, e⟩ => ?_).trans (Law.pr_exists_mem_le_card_mul _
    (({x' | f x' = f x} : Finset _).erase x) fun x' hx' => pr_same_hash_le hi (ne_of_mem_erase hx'))).trans ?_
  · rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    exact_mod_cast (Nat.mul_le_mul_right _ card_erase_le).trans enough
  · exact ⟨x', mem_erase.2 ⟨ne, mem_filter.2 ⟨mem_univ _, congrArg (·.2.1) e⟩⟩, congrArg (·.2.2) e⟩

variable [Bits Y] [Bits B] {f : Str a → Y} {b : Str a → B} {s c K : ℕ} {ε η : ℝ}

/-- **Impagliazzo and Luby.** If the view determines the secret much more often than small circuits find it, then for some
number of inner products the hashed view is weakly one-way. -/
theorem Unpredictable.exists_weak (hard : Unpredictable (law fun x => (f x, b x)) (c + s) ε) (circ : HasCirc b c)
    (hN : a + 1 + K ≤ N) (d : Y → B)
    (determined : 2 / 2 ^ K + (N + 1) * (η + 2 * (2 ^ K) ^ 2 * ε) < (unif (Str a)).pr fun x => d (f x) = b x) :
    ∃ i : Fin (N + 1), OneWay (withHash (N := N) f i) s (1 - η) := by
  classical
  by_contra none
  simp only [OneWay, not_exists, not_forall, not_le] at none
  choose A small inverts using none
  let g (x : Str a) := (f x, b x)
  let length (x : Str a) : Fin (N + 1) := ⟨Nat.log 2 (preimages f x) + 1 + K, by
    have : Nat.log 2 (preimages f x) ≤ a :=
      (Nat.log_mono_right ((card_le_univ _).trans_eq (by simp))).trans (Nat.log_pow one_lt_two a).le
    omega⟩
  let Ω := (Fin N → Str a) × Str a
  let unusual (w : Ω) := d (f w.2) = b w.2 ∧ preimages g w.2 < (1 / 2 ^ K : ℝ) * preimages f w.2
  let collides (w : Ω) := ∃ x' ≠ w.2, withHash f (length w.2) (w.1, x') = withHash f (length w.2) w
  let fails (i : Fin (N + 1)) (w : Ω) := ¬withHash f i (A i (withHash f i w)) = withHash f i w
  let finds (i : Fin (N + 1)) (w : Ω) :=
    (2 ^ i.val / (2 * (2 ^ K) ^ 2) : ℝ) ≤ preimages g w.2 ∧ (A i (withHash f i w)).2 = w.2
  have rarely_unusual : (unif Ω).pr unusual ≤ 1 / 2 ^ K :=
    (pr_unif_prod _).trans_le (Law.ex_le_const _ fun _ => pr_named_unusual_le f b d (by positivity))
  have rarely_collides : (unif Ω).pr collides ≤ 1 / 2 ^ K := by
    rw [← unif_prod_unif, Law.pr_prod']
    exact Law.ex_le_const _ fun x => pr_second_preimage_le f x (length x).is_le
      ((Nat.mul_le_mul_right _ (Nat.lt_pow_succ_log_self one_lt_two _).le).trans (pow_add ..).ge)
  have rarely_fails (i) : (unif Ω).pr (fails i) ≤ η := (Law.pr_not _ _).trans_le (by linarith [inverts i])
  have rarely_finds (i) : (unif Ω).pr (finds i) ≤ 2 * (2 ^ K) ^ 2 * ε := by
    refine (pr_unif_prod _).trans_le (Law.ex_le_const _ fun H => ?_)
    refine (pr_entriesBefore_le (fun x j => H j ⬝ᵥ x) i
      (fun x t => (2 ^ i.val / (2 * (2 ^ K) ^ 2) : ℝ) ≤ preimages g x ∧ (A i (H, f x, t)).2 = x)
      (ε := ε / (2 ^ i.val / (2 * (2 ^ K) ^ 2))) fun t => ?_).trans_eq (by field_simp)
    refine (le_div_iff₀ (by positivity)).2 ((pr_finds_input_mul_le g (fun v => (A i (H, v.1, t)).2) _).trans ?_)
    exact (Law.pr_mono _ fun x e => congrArg Prod.snd e).trans (hard (fun y => b (A i (H, y, t)).2)
      (circ.comp (IsProj.id.snd.comp_circ ((small i).comp_proj (f := fun y => (H, y, t)) (by fun_prop)))))
  have cases (w : Ω) (named : d (f w.2) = b w.2) : (unusual w ∨ collides w) ∨ ∃ i, fails i w ∨ finds i w := by
    refine or_iff_not_imp_left.2 fun no => ⟨length w.2, or_iff_not_imp_left.2 fun inverted => ⟨?_, ?_⟩⟩
    · refine le_trans ?_ (not_lt.1 fun lt => no (.inl ⟨named, lt⟩))
      calc _ = (1 / 2 ^ K : ℝ) * 2 ^ Nat.log 2 (preimages f w.2) := by simp only [length, pow_add]; field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.pow_log_le_self 2 (preimages_pos f w.2).ne') (by positivity)
    · have e := not_not.1 inverted
      generalize A _ (withHash f (length w.2) w) = w' at e
      have same : w'.1 = w.1 := congrArg (·.1) e
      exact by_contra fun ne => no (.inr ⟨w'.2, ne, by rw [← same]; exact e⟩)
  have total := (unif Ω).pr_le_add cases
  have second := (unif Ω).pr_exists_le_card_mul_const fun i =>
    (Law.pr_or_le _ _ _).trans (add_le_add (rarely_fails i) (rarely_finds i))
  rw [Fintype.card_fin, Nat.cast_succ] at second
  rw [pr_unif_snd fun x => d (f x) = b x] at total
  linarith [(unif Ω).pr_or_le unusual collides, show (2 / 2 ^ K : ℝ) = 2 * (1 / 2 ^ K) by ring]

end Cryptography
