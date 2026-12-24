import EarlyWarning.Security.OneAttempt

/-!
# The failed attempts can be built into the attacker

This is Step 1 of the proof of Theorem 9.1. In the paper, the attacker `A'` on one attempt carries out failed attempts of its
own. Here their coins `past`, and the hash values `O₀` that they use, are fixed and built into `A'`. The assumption bounds the
advantage for each such choice, so it bounds the mean.
-/

noncomputable section
namespace EarlyWarning
open scoped Classical

/-! ## The view -/

/-- The view of an exchange in which the attempts `past` fail, and the next one succeeds. -/
def viewAfter (past : List Attempt) (x : Shown) : View :=
  (fun i => ((past.map fun a => (a.pk, a.ct, a.succeeded)) ++ [(x.1, x.2.1, true)]).getD i (0, 0, false), x.2.2)

theorem isWiring_getD_append {β : Type} [Words β] [Residues β] (l : List β) (i : ℕ) (d : β) :
    IsWiring fun y : β => (l ++ [y]).getD i d := by
  induction l generalizing i with
  | nil => cases i; exacts [.id, .const d]
  | cons a l ih => cases i; exacts [.const a, ih _]

theorem isWiring_viewAfter (past : List Attempt) : IsWiring (viewAfter past) :=
  .prodMk (.pi fun _ => (isWiring_getD_append _ _ _).comp (IsWiring.id.fst.prodMk (IsWiring.id.snd.fst.prodMk (.const true))))
    IsWiring.id.snd.snd

theorem view_of_failed {past : List Attempt} (failed : ∀ a ∈ past, ¬a.succeeded) (key key' : Attempt → Key) :
    view past key = view past key' := by
  rw [view, view, List.find?_eq_none.2 failed]
  rfl

theorem view_append {past : List Attempt} (failed : ∀ a ∈ past, ¬a.succeeded) {a : Attempt} (succeeded : a.succeeded)
    (key : Attempt → Key) : view (past ++ [a]) key = viewAfter past (a.pk, a.ct, key a) := by
  rw [view, List.find?_append, List.find?_eq_none.2 failed, List.find?_cons_of_pos succeeded, List.map_append, List.map_singleton,
    succeeded]
  rfl

/-! ## The hash values of earlier attempts -/

variable (past : List AttemptCoins) (O O₀ : Hashes)

def usedSeeds : Finset Seed := (past.map (·.seed)).toFinset

def usedPoints : Finset HashInput := (past.map (·.point O₀)).toFinset

theorem card_usedSeeds_le : (usedSeeds past).card ≤ past.length := (List.toFinset_card_le _).trans (List.length_map _).le

theorem card_usedPoints_le : (usedPoints past O₀).card ≤ past.length := (List.toFinset_card_le _).trans (List.length_map _).le

/-- The hash functions that agree with `O₀` where the attempts `past` use it, and with `O` elsewhere. -/
def Hashes.after : Hashes := O.fix O₀ (usedSeeds past) (usedPoints past O₀)

variable {past}

theorem point_after_of_mem {c : AttemptCoins} (h : c ∈ past) : c.point (O.after past O₀) = c.point O₀ :=
  congrArg c.pointAt (funext₂ fun _ _ => ite_eq_left (List.mem_toFinset.2 (List.mem_map_of_mem h)))

theorem ideal_after_of_mem {c : AttemptCoins} (h : c ∈ past) : c.ideal (O.after past O₀) = c.ideal O₀ := by
  have hash : (O.after past O₀).F (c.point O₀) = O₀.F (c.point O₀) :=
    ite_eq_left (List.mem_toFinset.2 (List.mem_map.2 ⟨c, h, rfl⟩))
  simp only [AttemptCoins.ideal, point_after_of_mem O O₀ h, hash]

/-- Attempts with distinct seeds use disjoint parts of the hash functions. -/
theorem ideal_after_of_fresh {c : AttemptCoins} (fresh : c.seed ∉ usedSeeds past) : c.ideal (O.after past O₀) = c.ideal O := by
  have point : c.point (O.after past O₀) = c.point O := congrArg c.pointAt (funext₂ fun _ _ => ite_eq_right fresh)
  have hash : (O.after past O₀).F (c.point O) = O.F (c.point O) := ite_eq_right fun used => by
    obtain ⟨c', mem, same⟩ := List.mem_map.1 (List.mem_toFinset.1 used)
    exact fresh (List.mem_toFinset.2 (List.mem_map.2 ⟨c', mem, congrArg (·.1.1) same⟩))
  simp only [AttemptCoins.ideal, point, hash]

/-- The hash values of the earlier attempts can be drawn first. Indeed, exchanging them between two independent copies of the
hash functions is an involution. -/
theorem ex_hashes_after (past : List AttemptCoins) (φ : Hashes → ℝ) :
    (unif Hashes).ex φ = (unif Hashes).ex fun O₀ => (unif Hashes).ex fun O => φ (O.after past O₀) := by
  have points (O O₀ : Hashes) : usedPoints past (O.after past O₀) = usedPoints past O₀ :=
    congrArg List.toFinset (List.map_congr_left fun c => point_after_of_mem O O₀)
  have twice (O O₀ : Hashes) (seeds points) : (O₀.fix O seeds points).fix (O.fix O₀ seeds points) seeds points = O₀ :=
    Prod.ext (funext fun p => by by_cases h : p.1 ∈ seeds <;> simp [Hashes.fix, h])
      (funext fun p => by by_cases h : p ∈ points <;> simp [Hashes.fix, h])
  have swap : Function.Involutive fun x : Hashes × Hashes =>
      (x.2.after past x.1, x.1.fix x.2 (usedSeeds past) (usedPoints past x.1)) := fun ⟨O₀, O⟩ => by
    dsimp only
    rw [Hashes.after, points, Hashes.after, twice, twice]
  have : Finite Hashes := inferInstance
  have : Nonempty Hashes := inferInstance
  rw [← ex_unif_comp (law_fst_of_bijective swap.bijective) φ, ex_unif_pair]

/-! ## The attacker on one attempt -/

variable (A : Hashes → View → Law Bool)

/-- For an ideal exchange with these coins, how much more often `A` accepts with the real key than with a uniform one. -/
def exchangeGap (coins : List AttemptCoins) : ℝ :=
  (unif Hashes).ex fun O => (unif Key).ex fun other =>
    (A O (view (coins.map (·.ideal O)) (·.senderKey))).pr (· = true) -
      (A O (view (coins.map (·.ideal O)) fun _ => other)).pr (· = true)

theorem abs_exchangeGap_le_one (coins : List AttemptCoins) : |exchangeGap A coins| ≤ 1 :=
  Law.abs_ex_le_const _ fun _ => Law.abs_ex_le_const _ fun _ => close_one _ _ _

/-- The paper's `A'`: run `A` on the failed attempts, followed by the given attempt and key. -/
def afterFailures (past : List AttemptCoins) (O₀ O : Hashes) (x : Shown) : Law Bool :=
  A (O.after past O₀) (viewAfter (past.map (·.ideal O₀)) x)

variable (failed : ∀ c ∈ past, ¬c.Decodable)
include failed

theorem ideal_failed : ∀ a ∈ past.map (·.ideal O), ¬a.succeeded :=
  List.forall_mem_map.2 fun c hc => mt (c.ideal_succeeded O).1 (failed c hc)

/-- If all the attempts fail, no key is shown. -/
theorem exchangeGap_of_failed : exchangeGap A past = 0 := by
  have same (O other) := view_of_failed (ideal_failed O failed) (fun _ => other) (·.senderKey)
  simp only [exchangeGap, same, sub_self, Law.ex_const]

theorem exchangeGap_append {c : AttemptCoins} (decodable : c.Decodable) (fresh : c.seed ∉ usedSeeds past) :
    exchangeGap A (past ++ [c]) = (unif Hashes).ex fun O₀ => keyGap (afterFailures A past O₀) c := by
  rw [exchangeGap, ex_hashes_after past]
  refine Law.ex_congr _ fun O₀ => Law.ex_congr _ fun O => ?_
  have earlier : past.map (·.ideal (O.after past O₀)) = past.map (·.ideal O₀) :=
    List.map_congr_left fun _ => ideal_after_of_mem O O₀
  rw [List.map_append, List.map_singleton, earlier, ideal_after_of_fresh O O₀ fresh]
  simp only [view_append (ideal_failed O₀ failed) ((c.ideal_succeeded O).2 decodable)]
  rfl

end EarlyWarning
