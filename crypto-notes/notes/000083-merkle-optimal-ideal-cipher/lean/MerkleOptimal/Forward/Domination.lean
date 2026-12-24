import MerkleOptimal.Views.Failure
import MerkleOptimal.Forward.Planting

/-!
# The imaginary executions make up the idealized weight

This is the second half of Lemma 12.1. Two possible views with no common query that Eve lacks fit into one table, whose
collisions are all between the two views. Planting these collisions in the order in which they arise shows that `Ω`
gives the pair at least the weight `Λ`, and so at least its idealized weight.
-/

namespace MerkleOptimal.Planting
open Finset Stepwise

variable {Q E C M K V : Type} [Fintype Q] [DecidableEq Q] [Fintype E] [DecidableEq E] [Fintype C] {O : Oracle Q E}
  {S : Stepwise O C M K} {p n : ℝ} (Pl : Planting O V p n) {t : ℕ}

/-! ## Planting the collisions one at a time -/

/-- The set `G` of entries of `e` contains both views at time `t`, and each of its collisions is between them. -/
structure Proper (e : S.Execution) (t : ℕ) (G : Finset E) : Prop where
  subset : G ⊆ e.table.entries
  knows : ∀ i, e.knows i t ⊆ G
  own : ∀ i, Set.InjOn Pl.value (e.knows i t)
  between : ∀ g ∈ G, ∀ f ∈ G, f ≠ g → Pl.value f = Pl.value g → ∃ i, g ∈ e.knows i t

namespace Proper
variable {Pl} {e : S.Execution} {G : Finset E}

/-- Either the set was proper before step `t`, or that step planted one of its collisions. -/
theorem before (proper : Pl.Proper e (t + 1) G) :
    Pl.Proper e t G ∨ ∃ g ∈ G, g ∈ Pl.collisions e t ∧ Pl.Proper e t (G.erase g) ∧ Pl.Λ G = p * Pl.Λ (G.erase g) := by
  have earlier i := e.knows_mono i (t.le_add_right 1)
  have knows i := (earlier i).trans (proper.knows i)
  have own i : Set.InjOn Pl.value (e.knows i t) := (proper.own i).mono (coe_subset.2 (earlier i))
  by_cases between : ∀ g ∈ G, ∀ f ∈ G, f ≠ g → Pl.value f = Pl.value g → ∃ i, g ∈ e.knows i t
  · exact .inl ⟨proper.subset, knows, own, between⟩
  push Not at between
  obtain ⟨g, hg, f, hf, ne, collide, new⟩ := between
  -- Nobody knew `g` before, so it is the answer of step `t`, and the only new entry.
  obtain ⟨i, known⟩ := proper.between g hg f hf ne collide
  obtain ⟨rfl, q, asks, rfl⟩ := (e.mem_knows_succ known).resolve_left (new i)
  have old {j f} (known : f ∈ e.knows j (t + 1)) (ne : f ≠ e.table.entry q) : f ∈ e.knows j t :=
    (e.mem_knows_succ known).resolve_right fun ⟨active, q', asks', same⟩ => by simp_all
  -- It collides with an entry `f` of the other party.
  have collision : e.table.entry q ∈ Pl.collisions e t := by
    obtain ⟨j, partner⟩ := proper.between f hf _ hg ne.symm collide.symm
    obtain rfl : j = (S.active t).other :=
      Party.eq_other_of_ne fun same => ne (proper.own j partner (same ▸ known) collide)
    rw [mem_collisions, query_entry, asks]
    refine ⟨mem_singleton_self q, fun j f' hf' same => new j ?_, f, old partner ne, collide⟩
    rwa [same, Pl.mem_entries.1 (e.knows_subset j t hf')]
  have without : Pl.Proper e t (G.erase (e.table.entry q)) :=
    { subset := (erase_subset _ _).trans proper.subset
      knows := fun j => subset_erase.2 ⟨knows j, new j⟩
      own := own
      between := fun g hg f hf ne collide =>
        (proper.between g (mem_of_mem_erase hg) f (mem_of_mem_erase hf) ne collide).imp fun _ known =>
          old known (ne_of_mem_erase hg) }
  exact .inr ⟨_, hg, collision, without, Pl.Λ_eq_mul G f hf _ hg ne collide⟩

/-- The executions with the coins of `e` and the entries `G` have at least the weight `Λ G`. -/
theorem le_Ω (proper : Pl.Proper e t G) : (∏ i, (S.coins i).mass (e.coins i)) * Pl.Λ G ≤
    ∑ d : S.Execution, Pl.Ω t d * 𝟙[d.coins = e.coins ∧ G ⊆ d.table.entries] := by
  induction t generalizing G with
  | zero =>
    have injective : Set.InjOn Pl.value G := fun f hf g hg same => by_contra fun ne => by
      simpa using proper.between g hg f hf ne same
    rw [Pl.Λ_eq_pr _ G proper.subset injective, ← S.pr_coins_entries]
    exact (S.law.ex_eq_sum_mass _).le
  | succ t ih =>
    rw [sum_Ω_succ]
    obtain before | ⟨g, hg, collision, before, weight⟩ := proper.before
    · exact (ih before).trans <| sum_le_sum fun d _ => mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_right (mul_nonneg Pl.p_nonneg (sum_nonneg fun _ _ => ind_nonneg _))) (Pl.Ω_nonneg t d)
    -- An execution with the other entries has the past of `e`, so `g` can be planted in it.
    have plant (d : S.Execution) (coins : d.coins = e.coins) (rest : G.erase g ⊆ d.table.entries) :
        ∃ g ∈ Pl.collisions d t, (Pl.plant d g).coins = e.coins ∧ G ⊆ (Pl.plant d g).table.entries := by
      have past := d.same_past e coins fun i => (before.knows i).trans rest
      refine ⟨g, by simpa only [mem_collisions, past] using collision, coins, fun f hf => ?_⟩
      obtain rfl | ne := eq_or_ne f g
      · exact Pl.mem_plant_self d f
      · refine Pl.mem_plant (rest (mem_erase.2 ⟨ne, hf⟩)) fun same => ne ?_
        rw [← Pl.mem_entries.1 (proper.subset hf), ← same, Pl.mem_entries.1 (proper.subset hg)]
    rw [weight, mul_left_comm]
    refine (mul_le_mul_of_nonneg_left (ih before) Pl.p_nonneg).trans ?_
    simp only [mul_sum univ, mul_left_comm p]
    exact sum_le_sum fun d _ => mul_le_mul_of_nonneg_left (le_add_of_nonneg_of_le (ind_nonneg _)
      (mul_le_mul_of_nonneg_left (ind_le_sum fun h => plant d h.1 h.2) Pl.p_nonneg)) (Pl.Ω_nonneg t d)

end Proper

/-! ## Pairs of views -/

variable {c : S.Cell} {X : Finset Q} {i : Party} {u v : View C E}

include Pl in
/-- Two views with no common query occur together in some execution, whose table may not be injective. -/
theorem withViews_nonempty (hu : c.IsView i u) (hv : c.IsView i.other v) (apart : c.Apart u v) :
    (c.withViews i u v).Nonempty := by
  have ⟨d, hd, viewU⟩ := hu
  have ⟨d', hd', viewV⟩ := hv
  let both := Pl.table (fun q => if q ∈ c.hidden u then d.table.entry q else d'.table.entry q) fun q => by
    split_ifs <;> apply query_entry
  refine ⟨⟨_, both⟩, (c.mem_withViews_iff hu hv).2 ⟨rfl, fun f hf => Pl.mem_entries.2 ?_⟩⟩
  have hidden {w} (mem : f ∈ c.unseen w) : Pl.query f ∈ c.hidden w := O.mem_answered.2 ⟨f, mem, by simp [Pl.answers_eq]⟩
  obtain known | unseen := mem_union.1 hf
  · exact ite_eq_iff'.2 ⟨fun _ => Pl.mem_entries.1 ((c.mem_executions.1 hd).2 known),
      fun _ => Pl.mem_entries.1 ((c.mem_executions.1 hd').2 known)⟩
  obtain ofU | ofV := mem_union.1 unseen
  · exact (ite_eq_left (hidden ofU)).trans (Pl.mem_entries.1 (sdiff_subset (c.unseen_subset viewU ofU)))
  · exact (ite_eq_right (disjoint_right.1 apart (hidden ofV))).trans
      (Pl.mem_entries.1 (sdiff_subset (c.unseen_subset viewV ofV)))

/-- If each view is possible given what Eve knows, then all collisions are between the two views. -/
theorem proper_of_possible {e : S.Execution} (occurs : e ∈ c.withViews i u v)
    (possibleU : O.prGiven c.known (c.unseen u) ≠ 0) (possibleV : O.prGiven c.known (c.unseen v) ≠ 0) :
    Pl.Proper e c.time (c.known ∪ (c.unseen u ∪ c.unseen v)) := by
  obtain ⟨he, rfl, rfl⟩ := c.mem_withViews.1 occurs
  have possible : ∀ j, O.prGiven c.known (e.knows j c.time \ c.known) ≠ 0 := i.forall_iff.2 ⟨possibleU, possibleV⟩
  have own j : Set.InjOn Pl.value (c.known ∪ e.knows j c.time : Finset E) := Pl.injOn_value _ fun impossible =>
    possible j (by rw [Oracle.prGiven, union_sdiff_self_eq_union, impossible, zero_div])
  rw [← union_sdiff_distrib, union_sdiff_self_eq_union]
  refine ⟨union_subset (c.mem_executions.1 he).2 (union_subset (e.knows_subset _ _) (e.knows_subset _ _)),
    i.forall_iff.2 ⟨subset_union_left.trans subset_union_right, subset_union_right.trans subset_union_right⟩,
    fun j => (own j).mono (coe_subset.2 subset_union_right), fun g hg f hf ne collide => ?_⟩
  simp only [mem_union] at hf hg
  obtain known | ofU | ofV := hg
  · obtain ⟨j, hf⟩ : ∃ j, f ∈ c.known ∪ e.knows j c.time := by grind
    exact absurd (own j hf (mem_union_left _ known) collide) ne
  exacts [⟨_, ofU⟩, ⟨_, ofV⟩]

/-- **Lemma 12.1 (planted collisions), domination.** -/
theorem Γ_le_Ω (few : ∀ i, S.budget i ≤ n) (hc : c.OfEve X) (i : Party) (u v : View C E) :
    c.Γ i u v ≤ ∑ d ∈ c.withViews i u v, Pl.Ω c.time d := by
  by_cases zero : c.Γ i u v = 0
  · exact zero.trans_le (sum_nonneg fun d _ => Pl.Ω_nonneg _ d)
  obtain ⟨hu, hv, apart⟩ := not_not.1 (mt (c.Γ_eq_zero i u v) zero)
  obtain ⟨possibleU, possibleV⟩ := mul_ne_zero_iff.1 (right_ne_zero_of_mul (c.Γ_eq i u v hu hv apart ▸ zero))
  obtain ⟨e, occurs⟩ := Pl.withViews_nonempty hu hv apart
  have coins := ((c.mem_withViews_iff hu hv).1 occurs).1
  have ⟨d, hd, viewV⟩ := hv
  have weight := Pl.le_Λ X d.table _ _ _ (hc.read_eq hd).symm (c.unseen_subset viewV)
    ((Nat.cast_le.2 hv.card_unseen_le).trans (few _)) apart
  calc c.Γ i u v
      = (∏ j, (S.coins j).mass (e.coins j)) * (O.pr (c.known ∪ c.unseen u) * O.prGiven c.known (c.unseen v)) := by
        simp only [c.Γ_eq i u v hu hv apart, ← O.pr_mul_prGiven, i.prod_eq, coins, ite_true, i.other_ne, ite_false]
        ring
    _ ≤ (∏ j, (S.coins j).mass (e.coins j)) * Pl.Λ (c.known ∪ (c.unseen u ∪ c.unseen v)) :=
        mul_le_mul_of_nonneg_left (union_assoc c.known _ _ ▸ weight) (prod_nonneg fun _ _ => Law.mass_nonneg _ _)
    _ ≤ ∑ d ∈ c.withViews i u v, Pl.Ω c.time d := by
        simpa only [← sum_mul_ind_mem (c.withViews i u v), c.mem_withViews_iff hu hv, ← coins]
          using (Pl.proper_of_possible occurs possibleU possibleV).le_Ω

/-- The two-sided bound holds again, if the share `ρ` of the real executions and all the imaginary ones fail from the
start. -/
theorem sandwich (S : Stepwise O C M K) (few : ∀ i, S.budget i ≤ n) {ρ : ℝ} (nonneg : 0 ≤ ρ) (le_one : ρ ≤ 1)
    (nearly : ∀ F G, Disjoint F G → #F * #G ≤ S.pairs → O.NearlyIndependent F G (1 - ρ)) :
    S.Sandwich (fun e => (1 - ρ) * S.law.mass e) (Pl.Ω S.T) where
  lower_nonneg e := mul_nonneg (sub_nonneg.2 le_one) (S.law.mass_nonneg e)
  lower_le e := mul_le_of_le_one_left (S.law.mass_nonneg e) (sub_le_self 1 nonneg)
  le_upper := Pl.mass_le_Ω S.T
  below hc i u v := Cell.pr_le_Γ _ i u v hc (sub_nonneg.2 le_one) fun F G different few =>
    (nearly F G different few).mono
      (mul_le_of_le_one_right (sub_nonneg.2 le_one) (sub_le_self 1 (O.overlap_nonneg F G)))
  above hc i u v := (Pl.Γ_le_Ω few hc i u v).trans (sum_le_sum fun d _ => Pl.Ω_mono d hc.time_le)

end MerkleOptimal.Planting
