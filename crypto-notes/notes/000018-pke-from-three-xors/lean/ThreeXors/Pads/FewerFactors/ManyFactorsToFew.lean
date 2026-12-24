import ThreeXors.Pads.FewerFactors.AssigningGroupsByHashing
import ThreeXors.Pads.FewerFactors.RepeatedCoversAndFibers

/-! # From many blind tables to few

A form of Proposition 18.20 (`playersSt`). For a suitable rule, a product of fewer than 2^Q tables, each blind to its
own moving window, equals a leftover plus a bounded sum of products of 32 (Q + 1)³ tables that are blind to given
disjoint windows. -/

open scoped Classical

noncomputable section
namespace Pke.Halving
open Finset Pke.Keys Pke.BiasedNoise Pke.BiasedNoise.Node

namespace Bx

/-- A form of Lemma 18.23. There is a rule such that any product of `δ` translates of tables blind to its windows is a
leftover. Each column gets a probe, chosen by the covering lemma, and belongs to the window of the factor to which the
probe points. -/
theorem exists_rule {X A L : Type} [Fintype X] [DecidableEq X] [Fintype A] [DecidableEq A] [Fintype L] {r : ℕ}
    {G P : Finset X} {H : Fin r × A → Finset X} (hG : ∀ j, H j ⊆ G) {R : L → Finset A} {u δ c t₀ : ℕ} (hu : 0 < u)
    (hR : ∀ l, #(R l) = 2 * u) (hRR : ∀ l l', l ≠ l' → #(R l ∩ R l') < u) (hδ : 2 * δ ≤ 4 ^ u) (col : X → Fin c)
    (hP : Disjoint G P)
    (hn : 2 ^ (4 * (r * Fintype.card A) + 2) * (#G + δ * (#G + Fintype.card L + 1) + t₀ + 1) ≤ c) :
    ∃ D : L → (X → F2) → Finset X, IsRule G P D ∧
      ∀ h : L → Table X, (∀ l, Free (D l) (h l)) → ∀ n,
        vals G H R h n ^ δ ≤ Keys.Node.thin ∅ (fun _ : Unit => P) (fun _ => col) t₀ := by
  classical
  -- A demand is a string on G and a list of δ translations. Give the columns probes such that t₀ of them satisfy each
  -- demand.
  have tasks : Fintype.card (cubeOn G × (Fin δ → Option (L × cubeOn G))) ≤
      2 ^ (#G + δ * (#G + Fintype.card L + 1)) := by
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_option, Fintype.card_coe, card_cubeOn,
      Fintype.card_fin]
    rw [pow_add, mul_comm δ, pow_mul, pow_succ, pow_add]
    gcongr
    nlinarith [Nat.lt_two_pow_self (n := Fintype.card L), Nat.two_pow_pos #G]
  obtain ⟨e, he⟩ := LocalGenerators.exists_cover_many (ι := Fin c) (t := t₀) (Nat.two_pow_pos _)
    (fun t : cubeOn G × (Fin δ → Option (L × cubeOn G)) =>
      le_pr_given (G := G) (H := H) (fun p => hR p.1) (fun p => p.2.1) hδ hu t.1.1 t.2) tasks
    (by rw [Fintype.card_fin, ← pow_succ']; exact (Nat.mul_le_mul_left _ (by omega)).trans hn)
  -- A column belongs to the window of the factor to which its probe points.
  refine ⟨fun l x => {c ∈ P | Given H (R l) u (e (col c)) x}, ⟨fun l x x' ex => ?_, fun _ _ => filter_subset ..,
    fun x l l' ne => ?_⟩, fun h hh n => ?_⟩
  · simp only [given_congr hG ex]
  · exact disjoint_filter.2 fun c _ h h' => (h.le_card_inter hu h').not_gt (hRR l l' ne)
  -- A product of δ translates is described by a list of translations.
  rw [vals, Submodule.span_pow, Submodule.span_le]
  intro T hT
  obtain ⟨F, rfl⟩ := Set.mem_pow.1 hT
  have item (i) : ∃ o : Option (L × cubeOn G), (∀ p ∈ o, ∃ q, MoveIn G H (R p.1) q p.2) ∧
      (F i).1 = o.elim 1 fun p x => h p.1 (x + p.2) := by
    obtain one | ⟨l, d, q, -, hd, eq⟩ := (F i).2
    · exact ⟨none, by simp, one⟩
    · refine ⟨some (l, ⟨d, mem_cubeOn.2 fun c hc => by_contra fun ne => hc (hd.support c ne)⟩), fun p hp => ?_, eq⟩
      obtain rfl := Option.some.inj hp
      exact ⟨q, hd⟩
  choose t move eq using item
  -- Fix the string on G. The columns that satisfy this demand lie in the window of every factor at its translated
  -- point, so the product is blind to them.
  refine LocalGenerators.thin_of_fibers col hP fun w hw => (he (⟨w, mem_cubeOn.2 hw⟩, t)).imp
    fun s hs => ⟨hs.1, fun x x' ew ex => ?_⟩
  rw [List.prod_ofFn, Finset.prod_apply, Finset.prod_apply]
  refine prod_congr rfl fun i _ => ?_
  rw [eq i]
  obtain ht | ⟨p, ht⟩ := (t i).eq_none_or_eq_some <;> rw [ht]
  · rfl
  refine hh p.1 _ _ fun c hc => congrArg (· + p.2.1 c) (ex c fun hcj => hc ?_)
  obtain ⟨hc, hj⟩ := mem_filter.1 hcj
  exact mem_filter.2 ⟨hc, (given_congr hG fun c hc => by simp [ew c hc]).1 (hs.2 _ hj i p ht (move i p ht))⟩

/-- With `u = (Q + 1) ^ 2` there are enough patterns for `k` factors, a probe can serve `deg k Q` translations at once,
and the overhead in the number of columns is at most `2 ^ (256 (Q + 1) ^ 3)`. -/
theorem nums {k Q : ℕ} (hQ : k < 2 ^ Q) : k ≤ 4 ^ (Q + 1) ^ 2 ∧ 2 * deg k Q ≤ 4 ^ (Q + 1) ^ 2 ∧
    2 ^ (4 * ((Q + 1) * (32 * (Q + 1) ^ 2)) + 2) * (deg k Q + 1) ≤ 2 ^ (256 * (Q + 1) ^ 3) := by
  have pw {i j : ℕ} (h : i ≤ j) : 2 ^ i ≤ 2 ^ j := Nat.pow_le_pow_right two_pos h
  have d : deg k Q + 1 ≤ 2 ^ (Q * (Q + 1)) := by
    rw [deg_add_one_eq_pow, pow_mul]
    exact Nat.pow_le_pow_left hQ _
  have four : 4 ^ (Q + 1) ^ 2 = 2 ^ (2 * (Q + 1) ^ 2) := (pow_mul 2 2 _).symm
  have sq : (Q + 1) ^ 2 = Q * (Q + 1) + (Q + 1) := by ring
  have cu : (Q + 1) ^ 2 ≤ (Q + 1) ^ 3 := Nat.pow_le_pow_right Q.succ_pos (by omega)
  have e : 4 * ((Q + 1) * (32 * (Q + 1) ^ 2)) = 128 * (Q + 1) ^ 3 := by ring
  rw [four, e]
  refine ⟨hQ.le.trans (pw (by omega)), le_trans ?_ (pw (show Q * (Q + 1) + 1 ≤ _ by omega)),
    (Nat.mul_le_mul_left _ d).trans ((pow_add 2 _ _).ge.trans (pw (by omega)))⟩
  rw [pow_succ]
  omega

end Bx
open Bx

/-- Give the factors patterns with small intersections. Up to cylinder intersections the product is a polynomial in
translates, and for the rule of `exists_rule` this polynomial is a leftover. -/
theorem playersSt (S0 : ExpansionBeforeHalving) (Ha : OneHalving) (Ro : RepeatedHalving) : FewerFactors := by
  intro L _ Q hQ
  obtain ⟨enough_patterns, degree_le, cost_le⟩ := nums hQ
  have e : (Q + 1) * (32 * (Q + 1) ^ 2) = 32 * (Q + 1) ^ 3 := by ring
  have u0 : 0 < (Q + 1) ^ 2 := Nat.pow_pos Q.succ_pos
  generalize (Q + 1) ^ 2 = u at enough_patterns degree_le cost_le e u0
  have : Nonempty (Fin (2 * u) × Fin 16) := ⟨⟨0, by omega⟩, 0⟩
  have hA : Fintype.card (Fin (2 * u) × Fin 16) = 32 * u := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    omega
  -- Each of the Q + 1 rounds has 32 u windows. A pattern has 2 u of them, and two patterns share fewer than u.
  obtain ⟨R, hR, hRR⟩ := exists_sets_inter_lt (L := L) (u := u) enough_patterns
  refine ⟨Fin (Q + 1) × Fin (2 * u) × Fin 16, inferInstance, inferInstance,
    Q * (2 ^ Fintype.card L * (4 * Fintype.card (Fin (2 * u) × Fin 16)) ^ Fintype.card L),
    by rw [Fintype.card_prod, hA, Fintype.card_fin, e], fun X _ _ G P c t col H hG hH hP hn => ?_⟩
  -- Lemma 18.23 gives the rule.
  obtain ⟨D, hD, hM⟩ := exists_rule (t₀ := t) hG u0 hR hRR degree_le col hP (by
    rw [hA]
    refine le_trans ?_ ((Nat.mul_le_mul_right _ cost_le).trans hn)
    rw [mul_assoc (2 ^ _)]
    refine Nat.mul_le_mul_left _ ?_
    have : deg (Fintype.card L) Q * (#G + Fintype.card L + 1) ≤
        deg (Fintype.card L) Q * (#G + Fintype.card L + t + 1) :=
      Nat.mul_le_mul_left _ (by omega)
    rw [add_mul (deg _ _), one_mul]
    omega)
  refine ⟨D, hD, fun h hh => ?_⟩
  -- Lemma 18.22 rewrites the product.
  obtain ⟨B, hB, mem⟩ := exists_prodSum_add_mem_vals_pow S0 Ha Ro hQ hG hH R h
  obtain ⟨g, free, rfl⟩ := (hB.mono Nat.lt_two_pow_self.le).exists_fin
  exact ⟨g, free, hM h hh _ mem⟩

end Pke.Halving
