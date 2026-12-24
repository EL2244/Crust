import SpnFromLpn.Feistel.Fresh
import SpnFromLpn.Feistel.RoundFunction

/-!
# The hash (compare Lemma 8.12)

When its turn comes, a wire agrees in two different states with probability at most one half, whatever happened before.
So any `a` wires of the register make a universal hash of the whole, and all the trees can share the register.
-/

noncomputable section
namespace SpnFromLpn.Feistel
open Complexity Equiv Set

variable {A W : Type} {k : ℕ} {x y : W → F2} {c : KeyedCircuit W} {t : W}

/-- A wire that is never a target keeps its value. -/
theorem apply_of_not_target (h : ∀ g ∈ c, t ≠ g.target) : ∀ f ∈ (run c).support, ∀ x, f x t = x t :=
  run_mem_valuesIn (H := ⟨⟨{f | ∀ x, f x t = x t}, fun hf hg x => (hf _).trans (hg x)⟩, fun _ => rfl⟩)
    fun g hg => KeyedGate.perm_apply_of_ne (h g hg)

/-- Gates with the same target commute. -/
theorem commute_run {g : KeyedGate W} (valid : g.Valid) (h : ∀ g' ∈ c, g'.target = g.target) :
    Commute (law g.perm) (run c) := by
  classical
  induction c with
  | nil => exact .one_right _
  | cons g' c ih =>
    obtain ⟨same, rest⟩ := List.forall_mem_cons.1 h
    refine (ih rest).mul_right (commute_of_support fun a ha b hb => ?_)
    obtain ⟨key, rfl⟩ := mem_support_law.1 ha
    obtain ⟨key', rfl⟩ := mem_support_law.1 hb
    by_cases valid' : g'.Valid
    · refine Equiv.ext fun x => funext fun w => ?_
      simp [KeyedGate.perm_apply, valid, valid', same, valid.2.1, valid.2.2, same ▸ valid'.2.1, same ▸ valid'.2.2,
        add_right_comm]
    · exact KeyedGate.perm_of_not_valid valid' key' ▸ .one_right _

/-- If the first control differs, then the key of the second decides whether the target agrees. -/
theorem gate_agrees_le {g : KeyedGate W} (valid : g.Valid) (differ : x g.fst ≠ y g.fst) :
    ((law g.perm).pr fun f => f x g.target = f y g.target) ≤ 1 / 2 := by
  have notBoth : ∀ z z' u u' v v' key : F2, u ≠ u' → z + (u + key) * (v + 0) = z' + (u' + key) * (v' + 0) →
      z + (u + key) * (v + 1) ≠ z' + (u' + key) * (v' + 1) := by decide
  simp only [pr_law, pr_unif_prod, KeyedGate.perm_apply_target valid]
  refine Law.ex_le_const _ fun key => ?_
  rw [Law.pr_eq, ex_unif_F2]
  split_ifs with zero one
  · exact (notBoth _ _ _ _ _ _ _ differ zero one).elim
  all_goals norm_num

/-- After all the gates with the target `t`, two different states agree there at most half the time. -/
theorem turn_agrees_le (third : ∀ u, ∃ v, u ≠ v ∧ v ≠ t) (all : ∀ g, g ∈ c ↔ g.target = t) (differ : x ≠ y) :
    ((run c).pr fun f => f x t = f y t) ≤ 1 / 2 := by
  by_cases elsewhere : ∃ u, u ≠ t ∧ x u ≠ y u
  · obtain ⟨u, hu, differ⟩ := elsewhere
    obtain ⟨v, huv, hv⟩ := third u
    have valid : KeyedGate.Valid ⟨u, v, t⟩ := ⟨huv, hu, hv⟩
    obtain ⟨before, after, rfl⟩ := List.append_of_mem ((all ⟨u, v, t⟩).2 rfl)
    have others (g) (hg : g ∈ before ++ after) : g.target = t := (all g).1 (by grind)
    rw [run_append, run_cons, ← (commute_run valid fun g hg => others g (List.mem_append_right _ hg)).eq, mul_assoc,
      ← run_append, pr_mul']
    refine Law.ex_le_const_support _ fun f hf => gate_agrees_le (x := f x) (y := f y) valid ?_
    have fixed := apply_of_not_target (t := u) (fun g hg => others g hg ▸ hu) f hf
    exact fun h => differ ((fixed x).symm.trans (h.trans (fixed y)))
  · refine (Law.pr_eq_zero_iff.2 fun f hf same => differ (f.injective (funext fun u => ?_))).trans_le (by norm_num)
    by_cases hu : u = t
    · exact hu ▸ same
    · have fixed := apply_of_not_target (t := u) (fun g hg => (all g).1 hg ▸ hu) f hf
      rw [fixed, fixed]
      exact Classical.byContradiction fun h => elsewhere ⟨u, hu, h⟩

/-- If the wires of a list take their turns, then the chances of agreeing multiply. -/
theorem turns_agree_le [DecidableEq W] (third : ∀ t u : W, ∃ v, u ≠ v ∧ v ≠ t) {turn : W → KeyedCircuit W}
    (all : ∀ t g, g ∈ turn t ↔ g.target = t) {l : List W} (nodup : l.Nodup) (T : Finset W) (sub : ∀ t ∈ T, t ∈ l)
    (differ : x ≠ y) : ((run (l.flatMap turn)).pr fun f => ∀ t ∈ T, f x t = f y t) ≤ (1 / 2) ^ T.card := by
  induction l generalizing x y T with
  | nil =>
    obtain rfl : T = ∅ := Finset.ext fun t => by simpa using sub t
    exact (Law.pr_le_one _ _).trans (by simp)
  | cons t l ih =>
    obtain ⟨new, nodup⟩ := List.nodup_cons.1 nodup
    rw [List.flatMap_cons, run_append, pr_mul']
    have rest (f : Perm (W → F2)) := ih nodup (T.erase t)
      (fun u hu => (List.mem_cons.1 (sub u (Finset.mem_erase.1 hu).2)).resolve_left (Finset.mem_erase.1 hu).1)
      (f.injective.ne differ)
    by_cases mem : t ∈ T
    · have fixed := apply_of_not_target (t := t) (c := l.flatMap turn) fun g hg h => by
        obtain ⟨u, hu, hg⟩ := List.mem_flatMap.1 hg
        exact new (h.trans ((all u g).1 hg) ▸ hu)
      refine (Law.ex_mono _ (ψ := fun f => if f x t = f y t then (1 / 2) ^ (T.erase t).card else 0) fun f => ?_).trans ?_
      · split_ifs with same
        · exact (Law.pr_mono _ fun g h u hu => h u (Finset.mem_erase.1 hu).2).trans (rest f)
        · exact (Law.pr_eq_zero_iff.2 fun g hg h => same ((fixed g hg _).symm.trans ((h t mem).trans (fixed g hg _)))).le
      · rw [Law.ex_ite, mul_zero, add_zero, ← Finset.card_erase_add_one mem, pow_succ']
        exact mul_le_mul_of_nonneg_right (turn_agrees_le (third t) (all t) differ) (by positivity)
    · rw [Finset.erase_eq_of_notMem mem] at rest
      exact Law.ex_le_const _ rest

theorem mem_wires (w : Register k) : w ∈ wires k := List.mem_product.2 ⟨List.mem_finRange w.1, List.mem_finRange w.2⟩

/-- **Any `a` wires of the hashed register agree with probability at most `2 ^ (-a)`.** -/
theorem hash_spreads [Fintype A] (e : A ↪ Register k) (E : Register k ↪ W) :
    Spreads (range E) (range fun a => E (e a)) (1 / 2 ^ Fintype.card A) ((run (SpnFromLpn.hash k)).map (onWires E)) := by
  refine ⟨by positivity, fun x y differ => ?_⟩
  have third (t u : Register k) : ∃ v, u ≠ v ∧ v ≠ t := by
    obtain ⟨j, hu, ht⟩ := (by decide : ∀ t u : Fin 4, ∃ v, u ≠ v ∧ v ≠ t) t.2 u.2
    exact ⟨(u.1, j), fun h => hu (congrArg Prod.snd h), fun h => ht (congrArg Prod.snd h)⟩
  have all (t) (g : KeyedGate (Register k)) :
      g ∈ ((wires k).flatMap fun u => (wires k).map fun v => ⟨u, v, t⟩) ↔ g.target = t := by
    simp only [List.mem_flatMap, List.mem_map, mem_wires, true_and]
    exact ⟨fun ⟨_, _, h⟩ => h ▸ rfl, fun h => ⟨g.fst, g.snd, h ▸ rfl⟩⟩
  have nodup : (wires k).Nodup := (List.nodup_finRange _).product (List.nodup_finRange _)
  have bound := turns_agree_le (x := fun v => x (E v)) (y := fun v => y (E v)) third all nodup (Finset.univ.map e)
    (fun t _ => mem_wires t) fun same => differ fun _ ⟨v, hv⟩ => hv ▸ congrFun same v
  rw [Finset.card_map, Finset.card_univ, div_pow, one_pow] at bound
  rw [Law.pr_map]
  refine (Law.pr_mono _ fun f same t ht => ?_).trans bound
  obtain ⟨a, -, rfl⟩ := Finset.mem_map.1 ht
  simpa using same (mem_range_self a)

end SpnFromLpn.Feistel
