import SumsOfProducts.Degrees.Phases

/-!
# Lowering many degrees at once (Lemma 13.4)

Now there are many vectors `α v`, each with a chain from the same `β`. Apply Lemma 13.3 to all of them and multiply out.
In each term, either at least half of the degrees have been lowered, or the degree in `β` has been halved. So after `L`
rounds, a term in which most degrees stayed high has low degree in `β`.

The paper allows any degrees. Here there are only two, a high one and a low one, which is all that Section 14 needs. The
chains enter through the hypothesis `Halves`, which `chain_halves` supplies.
-/

noncomputable section

namespace SumsOfProducts.Degrees

variable {k R ι : Type} [Field k] [CommRing R] [Algebra k R] {G T high : Finset ι} {L D n g : ℕ}

/-- The subsets of `G` that have at most half of its elements. -/
def minorities (G : Finset ι) : Finset (Finset ι) := G.powerset.filter fun T => 2 * T.card ≤ G.card

theorem mem_minorities : T ∈ minorities G ↔ T ⊆ G ∧ 2 * T.card ≤ G.card := by
  rw [minorities, Finset.mem_filter, Finset.mem_powerset]

/-- Step 2 of the proof: `L` rounds, each of which uses two factors from `𝔞`. -/
theorem all_rounds {𝔞 𝔩 𝔴 M : Submodule k R} (𝔟 : ℕ → Submodule k R) (one_𝔴 : 1 ≤ 𝔴) (h𝔩 : 𝔩 ≤ 𝔴 * 𝔞 ^ 2)
    (round : ∀ j < L, 𝔟 (j + 1) * 𝔞 ^ 2 ≤ 𝔟 j * 𝔩 + 𝔴 * 𝔞 * M) :
    𝔟 L * 𝔞 ^ (2 * L + 1) ≤ 𝔟 0 * (𝔞 * 𝔩 ^ L) + 𝔴 ^ L * 𝔞 ^ (2 * L) * M := by
  induction L with
  | zero => exact le_add_right (le_of_eq (by simp))
  | succ L ih =>
    have earlier := ih fun j hj => round j (by omega)
    calc 𝔟 (L + 1) * 𝔞 ^ (2 * (L + 1) + 1) = 𝔟 (L + 1) * 𝔞 ^ 2 * 𝔞 ^ (2 * L + 1) := by ring
      _ ≤ (𝔟 L * 𝔩 + 𝔴 * 𝔞 * M) * 𝔞 ^ (2 * L + 1) := mul_le_mul_left (round L L.lt_succ_self) _
      _ = 𝔟 L * 𝔞 ^ (2 * L + 1) * 𝔩 + 𝔴 ^ 1 * 𝔞 ^ (2 * (L + 1)) * M := by ring
      _ ≤ _ := add_le ((mul_le_mul_left earlier 𝔩).trans ?_)
          (le_add_left (mul_le_mul_left (mul_le_mul_left (pow_le_pow_right' one_𝔴 (Nat.le_add_left 1 L)) _) M))
    rw [add_mul]
    exact add_le_add (le_of_eq (by ring)) ((mul_le_mul_right h𝔩 _).trans (le_of_eq (by ring)))

variable [DecidableEq ι] {𝔞 : ι → Submodule k R} {𝔄 : Subalgebra k R} {W 𝔟 : Submodule k R}

/-- Step 1 of the proof, equation (13.3). The set `T` holds the `v` whose degree stays high. -/
theorem one_round {𝔴 𝔠 : Submodule k R} (one_𝔟 : 1 ≤ 𝔟) (one_𝔴 : 1 ≤ 𝔴) (known : ∀ v ∈ G, 𝔞 v ^ 2 ≤ 𝔠)
    (halves : ∀ v ∈ G, 𝔞 v ^ 2 * 𝔟 ^ 2 ≤ 𝔴 * 𝔞 v + ((𝔴 * 𝔞 v ^ 2) ⊓ 𝔠)) :
    (𝔟 ^ 2) ^ G.card * (∏ v ∈ G, 𝔞 v) ^ 2 ≤ 𝔟 ^ G.card * ((𝔴 ^ G.card * (∏ v ∈ G, 𝔞 v) ^ 2) ⊓ 𝔠 ^ G.card) +
      𝔴 ^ G.card * (∏ v ∈ G, 𝔞 v) * ∑ T ∈ minorities G, ∏ v ∈ T, 𝔞 v := by
  let 𝔩 (v : ι) : Submodule k R := (𝔴 * 𝔞 v ^ 2) ⊓ 𝔠
  -- The lowered part is the difference of two members of `𝔩 v * 𝔟 ^ 2`, so it lies in that space too.
  have each (v) (hv : v ∈ G) : 𝔞 v ^ 2 * 𝔟 ^ 2 ≤ 𝔩 v + ((𝔴 * 𝔞 v) ⊓ (𝔩 v * 𝔟 ^ 2)) := by
    have whole : 𝔞 v ^ 2 ≤ 𝔩 v := le_inf (le_mul_of_one_le_left' one_𝔴) (known v hv)
    have rest : 𝔩 v ≤ 𝔩 v * 𝔟 ^ 2 := le_mul_of_one_le_right' (one_le_pow_of_one_le' one_𝔟 2)
    exact (le_inf ((halves v hv).trans (add_comm _ _).le) (mul_le_mul_left whole _)).trans
      (sup_inf_assoc_of_le (𝔴 * 𝔞 v) rest).le
  have product := Finset.prod_le_prod each
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_pow, mul_comm, Finset.prod_add] at product
  refine product.trans (Submodule.sum_le_iff.2 fun T hT => ?_)
  rw [Finset.mem_powerset] at hT
  have count : (G \ T).card + T.card = G.card := by
    rw [Finset.card_sdiff_of_subset hT, Nat.sub_add_cancel (Finset.card_le_card hT)]
  by_cases minority : 2 * T.card ≤ G.card
  · refine le_add_left <| le_trans ?_ <|
      mul_le_mul_right (Finset.single_le_sum_of_canonicallyOrdered (mem_minorities.2 ⟨hT, minority⟩)) _
    calc _ ≤ (∏ v ∈ T, 𝔴 * 𝔞 v ^ 2) * ∏ v ∈ G \ T, 𝔴 * 𝔞 v :=
          mul_le_mul' (Finset.prod_le_prod fun _ _ => inf_le_left) (Finset.prod_le_prod fun _ _ => inf_le_left)
      _ = _ := by
        simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_pow]
        rw [← Finset.prod_sdiff hT, ← count]
        ring
  · refine le_add_right ?_
    calc _ ≤ (∏ v ∈ T, 𝔩 v) * ∏ v ∈ G \ T, 𝔩 v * 𝔟 ^ 2 :=
          mul_le_mul_right (Finset.prod_le_prod fun _ _ => inf_le_right) _
      _ = 𝔟 ^ (2 * (G \ T).card) * ∏ v ∈ G, 𝔩 v := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, ← Finset.prod_sdiff hT]
        ring
      _ ≤ _ := by
        refine mul_le_mul' (pow_le_pow_right' one_𝔟 (by omega))
          (le_inf ?_ (Finset.prod_le_pow_card _ _ _ fun _ _ => inf_le_right))
        rw [← Finset.prod_const, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
        exact Finset.prod_le_prod fun _ _ => inf_le_left

/-- Lemma 13.4, when all the degrees are high. -/
theorem lower_all (hL : 0 < L) (hg : 0 < g) (few : G.card ≤ g) (one_𝔟 : 1 ≤ 𝔟) (h𝔟 : 𝔟 ≤ W)
    (known : ∀ v ∈ G, 𝔞 v ≤ 𝔄.toSubmodule) (halves : ∀ v ∈ G, Halves (2 ^ L) n 𝔄 W (𝔞 v) 𝔟) :
    𝔟 ^ 2 ^ L * (∏ v ∈ G, 𝔞 v) ^ (2 * L + 1) ≤ 𝔄.toSubmodule * 𝔟 ^ (g * (L * n + 1)) +
      W ^ (2 ^ L * g * L) * (∏ v ∈ G, 𝔞 v) ^ (2 * L) * ∑ T ∈ minorities G, ∏ v ∈ T, 𝔞 v := by
  have one_W : 1 ≤ W := one_𝔟.trans h𝔟
  obtain rfl | nonempty := G.eq_empty_or_nonempty
  · refine le_add_left <| le_trans ?_ <|
      mul_le_mul_right (Finset.single_le_sum_of_canonicallyOrdered (i := ∅) (by simp [mem_minorities])) _
    simp only [Finset.prod_empty, one_pow, mul_one]
    exact (pow_le_pow_left' h𝔟 _).trans
      (pow_le_pow_right' one_W ((Nat.le_mul_of_pos_right _ hg).trans (Nat.le_mul_of_pos_right _ hL)))
  have one_𝔴 : 1 ≤ (W ^ 2 ^ L) ^ G.card := one_le_pow_of_one_le' (one_le_pow_of_one_le' one_W _) _
  have rounds := all_rounds (L := L) (fun j => (𝔟 ^ 2 ^ j) ^ G.card) one_𝔴 inf_le_left fun j hj =>
    le_of_eq_of_le (by rw [pow_succ 2 j, pow_mul]) <|
      one_round (G := G) (𝔞 := 𝔞) (𝔟 := 𝔟 ^ 2 ^ j) (𝔴 := W ^ 2 ^ L) (𝔠 := 𝔄.toSubmodule * 𝔟 ^ n)
        (one_le_pow_of_one_le' one_𝔟 _) (one_le_pow_of_one_le' one_W _)
        (fun v hv => (pow_le_subalgebra (known v hv)).trans (le_mul_of_one_le_right' (one_le_pow_of_one_le' one_𝔟 n)))
        fun v hv => by rw [← pow_mul, ← pow_succ]; exact halves v hv _ (Nat.pow_le_pow_right Nat.two_pos hj)
  refine le_trans (mul_le_mul_left ?_ _) (rounds.trans (add_le_add ?_ (mul_le_mul_left (mul_le_mul_left ?_ _) _)))
  · exact (pow_one _).ge.trans (pow_le_pow_right' (one_le_pow_of_one_le' one_𝔟 _) (Finset.card_pos.2 nonempty))
  · have low : (𝔄.toSubmodule * 𝔟 ^ n) ^ G.card ≤ 𝔄.toSubmodule * (𝔟 ^ n) ^ G.card :=
      (one_mul _).ge.trans (mul_pow_le_subalgebra_mul one_le_subalgebra le_rfl)
    calc _ ≤ (𝔟 ^ 2 ^ 0) ^ G.card * (𝔄.toSubmodule * ((𝔟 ^ n) ^ G.card) ^ L) :=
          mul_le_mul_right (mul_pow_le_subalgebra_mul (prod_le_subalgebra known) (inf_le_right.trans low)) _
      _ = 𝔄.toSubmodule * 𝔟 ^ (G.card * (L * n + 1)) := by rw [pow_zero]; ring
      _ ≤ _ := mul_le_mul_right (pow_le_pow_right' one_𝔟 (Nat.mul_le_mul_right _ few)) _
  · rw [← pow_mul, ← pow_mul, ← mul_assoc]
    exact pow_le_pow_right' one_W (Nat.mul_le_mul_right L (Nat.mul_le_mul_left _ few))

/-- The degree is `(2 L + 1) D` for the members of `high`, and `2 L D` for the others. -/
def degrees (L D : ℕ) (high : Finset ι) (v : ι) : ℕ := 2 * L * D + if v ∈ high then D else 0

theorem prod_pow_degrees (h : high ⊆ G) :
    ∏ v ∈ G, 𝔞 v ^ degrees L D high v = (∏ v ∈ G, 𝔞 v ^ D) ^ (2 * L) * ∏ v ∈ high, 𝔞 v ^ D := by
  have extra := Finset.prod_ite_mem G high fun v => 𝔞 v ^ D
  rw [Finset.inter_eq_right.2 h] at extra
  rw [← extra, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun v _ => ?_
  unfold degrees
  split_ifs <;> ring

/-- **Lemma 13.4.** In each term on the right, either the degree in `𝔟` over `𝔄` is small, or at most half of the high
degrees have stayed high. -/
theorem lower_degrees (hL : 0 < L) (hg : 0 < g) (few : G.card ≤ g) (hG : high ⊆ G) (one_𝔟 : 1 ≤ 𝔟) (h𝔟 : 𝔟 ≤ W)
    (known : ∀ v ∈ G, 𝔞 v ≤ 𝔄.toSubmodule) (halves : ∀ v ∈ G, Halves (2 ^ L) n 𝔄 W (𝔞 v ^ D) 𝔟) :
    𝔟 ^ 2 ^ L * ∏ v ∈ G, 𝔞 v ^ degrees L D high v ≤ 𝔄.toSubmodule * 𝔟 ^ (g * (L * n + 1)) +
      W ^ (2 ^ L * g * L) * ∑ T ∈ minorities high, ∏ v ∈ G, 𝔞 v ^ degrees L D T v := by
  have lowered := lower_all (G := high) (𝔞 := fun v => 𝔞 v ^ D) hL hg ((Finset.card_le_card hG).trans few) one_𝔟 h𝔟
    (fun v hv => pow_le_subalgebra (known v (hG hv))) fun v hv => halves v (hG hv)
  have others : (∏ v ∈ G \ high, 𝔞 v ^ D) ^ (2 * L) ≤ 𝔄.toSubmodule :=
    pow_le_subalgebra (prod_le_subalgebra fun v hv => pow_le_subalgebra (known v (Finset.mem_sdiff.1 hv).1))
  rw [Finset.sum_congr rfl fun T hT => prod_pow_degrees ((mem_minorities.1 hT).1.trans hG), ← Finset.mul_sum,
    prod_pow_degrees hG, ← Finset.prod_sdiff hG]
  refine le_of_eq_of_le (by ring) ((mul_le_mul_right lowered ((∏ v ∈ G \ high, 𝔞 v ^ D) ^ (2 * L))).trans ?_)
  rw [mul_add, ← mul_assoc]
  exact add_le_add (mul_le_mul_left (mul_le_subalgebra others le_rfl) _) (le_of_eq (by ring))

end SumsOfProducts.Degrees
