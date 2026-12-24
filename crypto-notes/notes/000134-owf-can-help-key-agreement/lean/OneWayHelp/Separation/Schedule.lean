import OneWayHelp.Definitions.Helper

/-!
# A sparse schedule

For the semi-black-box separation we break the constructions one at a time, each at infinitely many lengths. The attack
on the construction `i` at the length `ℓ` will be hidden at the security parameter `K i ℓ`. Here we choose the lengths
so that these parameters are as far apart as we like.
-/

noncomputable section
namespace OneWayHelp
open Filter

/-- At which parameters an attack is hidden, and on what. -/
structure Schedule {I : Type} (K : I → ℕ → Param) (horizon : ℕ → ℕ) where
  /-- The construction and the length that are attacked at a parameter, if any. -/
  task : Param → Option (I × ℕ)
  param : ∀ {κ i ℓ}, task κ = some (i, ℓ) → K i ℓ = κ
  /-- The earlier attacks lie far below. -/
  sparse : ∀ {κ κ' : Param}, (task κ).isSome → (task κ').isSome → κ'.val < κ.val → κ'.val < horizon κ.val
  often : ∀ i, ∃ᶠ ℓ in atTop, task (K i ℓ) = some (i, ℓ)

theorem exists_schedule {I : Type} [Countable I] {K : I → ℕ → Param} {horizon : ℕ → ℕ} (large : ∀ i ℓ, ℓ ≤ (K i ℓ).val)
    (grows : Tendsto horizon atTop atTop) : Nonempty (Schedule K horizon) := by
  rcases isEmpty_or_nonempty I with _ | _
  · exact ⟨fun _ => none, nofun, nofun, isEmptyElim⟩
  -- The `n`-th attack is on the construction `(demand n).1`, at a length of at least `(demand n).2`.
  obtain ⟨demand, all⟩ := exists_surjective_nat (I × ℕ)
  have beyond (n b : ℕ) : ∃ ℓ, (demand n).2 ≤ ℓ ∧ b < (K (demand n).1 ℓ).val ∧ b < horizon (K (demand n).1 ℓ).val := by
    obtain ⟨m, hm⟩ := eventually_atTop.1 ((eventually_gt_atTop b).and (grows.eventually_gt_atTop b))
    exact ⟨max (demand n).2 m, le_max_left .., hm _ ((le_max_right ..).trans (large ..))⟩
  choose next long above far using beyond
  let last (n : ℕ) : ℕ := n.rec 0 fun n b => (K (demand n).1 (next n b)).val
  let job (n : ℕ) : I × ℕ := ((demand n).1, next n (last n))
  let place (n : ℕ) : Param := K (job n).1 (job n).2
  have increasing : StrictMono last := strictMono_nat_of_lt_succ fun n => above n (last n)
  have distinct : Function.Injective place := fun m n h =>
    Nat.succ_injective (increasing.injective (congrArg Subtype.val h :))
  let task : Param → Option (I × ℕ) := Function.extend place (some ∘ job) fun _ => none
  have used {κ : Param} (h : (task κ).isSome) : ∃ n, place n = κ :=
    by_contra fun free => Option.isSome_iff_ne_none.1 h (Function.extend_apply' _ _ κ free)
  have task_place (n : ℕ) : task (place n) = some (job n) := distinct.extend_apply ..
  refine ⟨task, fun {κ i ℓ} h => ?_, fun {κ κ'} h h' lt => ?_, fun i => frequently_atTop.2 fun b => ?_⟩
  · obtain ⟨n, rfl⟩ := used (κ := κ) (by rw [h]; rfl)
    exact congrArg (fun p => K p.1 p.2) (Option.some.inj (h.symm.trans (task_place n)))
  · obtain ⟨n, rfl⟩ := used h
    obtain ⟨m, rfl⟩ := used h'
    have : m + 1 < n + 1 := increasing.lt_iff_lt.1 lt
    exact (increasing.monotone (Nat.le_of_lt_succ this)).trans_lt (far n (last n))
  · obtain ⟨n, hn⟩ := all (i, b)
    obtain ⟨rfl, rfl⟩ : (demand n).1 = i ∧ (demand n).2 = b := Prod.mk.inj hn
    exact ⟨(job n).2, long n _, task_place n⟩

/-- Any function, however fast it grows, can be undone by one that still tends to infinity. -/
theorem exists_slow (f : ℕ → ℕ) : ∃ h : ℕ → ℕ, Tendsto h atTop atTop ∧ ∀ n, f 0 ≤ n → f (h n) ≤ n :=
  ⟨fun n => n.findGreatest (f · ≤ n),
    tendsto_atTop_atTop.2 fun b =>
      ⟨max b (f b), fun _ le => Nat.le_findGreatest (le_of_max_le_left le) (le_of_max_le_right le)⟩,
    fun n => Nat.findGreatest_spec (P := (f · ≤ n)) n.zero_le⟩

end OneWayHelp
