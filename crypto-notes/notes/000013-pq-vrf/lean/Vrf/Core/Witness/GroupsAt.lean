import Vrf.Core.Witness.GroupNeeds
import Vrf.Core.Statement.PinsGroupsAt
/-! # The witnesses for many users, tags and committees: rules, costs and numbers -/
noncomputable section
namespace Vrf.Core.Table
open Classical Common Function Pins Common.Hop Quantum Vrf.Core.Proof

theorem full_iff {n : ℕ} (s : Set (Fin n)) : n ≤ s.ncard ↔ s = .univ :=
  ⟨fun h => Set.eq_of_subset_of_ncard_le (Set.subset_univ s) (by simpa [Set.ncard_univ] using h), by rintro rfl; simp [Set.ncard_univ]⟩
theorem groupRules : GroupRules := by
  refine ⟨?_, fun n N K C Y _ _ _ _ _ _ i x => ⟨fun _ _ => rfl, fun l => ⟨?_, ?_⟩, fun may => ⟨rfl, fun k l => ?_, fun v y => ⟨fun h => ?_, ?_⟩⟩⟩⟩
  · have a : √((9 : ℕ) : ℝ) = 3 := by rw [Real.sqrt_eq_iff_mul_self_eq] <;> norm_num
    have b : √(((2 : ℕ) : ℝ) * (8 : ℕ)) = 4 := by rw [Real.sqrt_eq_iff_mul_self_eq] <;> norm_num
    have c : √((3 + 2 * 4 : ℝ) ^ 2 / (4 : ℕ)) = 11 / 2 := by rw [Real.sqrt_eq_iff_mul_self_eq] <;> norm_num
    rw [guessBound, work, a, b, Fintype.card_fin, Fintype.card_fin, c]; norm_num
  · rintro ⟨l', s, ⟨l'', s', -⟩ | ⟨y, a, m, rfl | f⟩⟩
    exacts [.inl ((s'.trans s).subset (.head _)), .inr (s.subset m), f.elim]
  · rintro (m | m)
    · obtain ⟨a, b, e⟩ := List.append_of_mem m
      exact ⟨_, List.suffix_rfl, .inl ⟨b, e ▸ List.suffix_append _ _, trivial⟩⟩
    · exact ⟨_, List.suffix_rfl, .inr ⟨x, (), m, .inl rfl⟩⟩
  · exact (full_iff _).trans (by simp [Set.eq_univ_iff_forall])
  · by_cases a : ∀ j, (v j).isSome
    · refine ⟨fun j => (v j).getD 0, funext fun j => ?_, (Option.some.inj ((if_pos a).symm.trans h)).symm⟩
      have := a j; cases e : v j <;> simp_all
    · exact nomatch (if_neg a).symm.trans h
  · rintro ⟨f, rfl, rfl⟩; exact total_some fun _ => rfl
theorem groupCosts : GroupCosts := by
  intro n N K C Y _ _ _ _ _ _
  refine ⟨fun α => ⟨fun _ => trivial, fun _ _ => rfl, ?_, fun _ _ => rfl⟩, fun may m => ⟨fun _ => trivial, fun _ _ => rfl, ?_, fun a s => ?_⟩⟩
  · rintro (e | (⟨i, r⟩ | ⟨i, j, x, a⟩) | p) s
    · exact calls_map_call _ _ le_rfl
    · trivial
    · simp only [links]
      cases (s i)[j]?
      exacts [trivial, calls_map_call _ _ le_rfl]
    · exact p.elim
  · have p : 1 ≤ n := Nat.pos_of_neZero n
    rintro (e | (⟨i, r⟩ | r | ⟨i, x⟩ | i) | p) s
    · exact Hop.calls_ite (Many.calls_fmap _ (calls_mono (Hop.calls_each (n := 1) fun x => ⟨le_rfl, fun _ => trivial⟩) (mul_one _).le)) trivial
    exacts [trivial, trivial, calls_map_call _ _ p, Hop.calls_ite (calls_map_call _ _ p) trivial, p.elim]
  · refine calls_mono (a := (a.take m).length * n) ?_ (Nat.mul_le_mul_right _ (List.length_take_le _ _))
    simp only [subtracts]
    induction a.take m with
    | nil => trivial
    | cons g l ih =>
      exact Hop.calls_le (Hop.calls_each (n := 1) fun x => Hop.calls_ite trivial ⟨le_rfl, fun _ => trivial⟩) (fun _ => Many.calls_fmap _ ih)
        (by rw [List.length_cons, Nat.succ_mul, mul_one, add_comm])
theorem guess_mono {n m q d c c' : ℕ} {K Y : Type} [Fintype K] [Fintype Y] (h : c ≤ c') :
    guessBound n K Y m q d c ≤ guessBound n K Y m q d c' := by
  simp only [guessBound, work]; gcongr
theorem groupsAt : GroupsAt := by
  intro n N K C Y _ _ _ _ _ _ hn hN hK hC hY E ε hides
  obtain ⟨all, s₁, s₂, s₃⟩ := groupClaim
  obtain ⟨many, tags, rest⟩ := all n N K C Y
  have g (c : ℕ) (h : c ≤ 2 ^ 10 * 2 ^ 20 + 2 ^ 10 * 2 ^ 40 + 2 ^ 40 * 2 ^ 10 + 2 ^ 64) :
      guessBound n K Y (2 ^ 40) (2 ^ 64) (2 ^ 64) c ≤ 1 / 2 ^ 50 := by
    refine (guess_mono h).trans (le_of_eq_of_le ?_ s₁)
    simp only [guessBound, hn, hK, hY, Fintype.card_fin]
  have e : clash N K C = ε := by rw [← show _ = ε from s₂]; simp only [clash, hN, hK, hC, Fintype.card_fin]
  refine ⟨fun A a b => (many _ _ _ _ _ A a b).trans (g _ (by rw [hn, hN]; norm_num)),
    ⟨fun A a b => (tags.2.2.2.2.2 _ _ _ _ _ A a b).trans (g _ (by rw [hn, hN]; norm_num)), tags.1,
      fun A => ⟨e ▸ tags.2.1 A, e ▸ tags.2.2.1 A, fun W a b => (tags.2.2.2.1 _ W _ A (by positivity) a b).trans (by norm_num)⟩⟩, fun may => ?_⟩
  obtain ⟨⟨a₁, a₂, a₃, a₄, a₅, a₆, a₇, a₈⟩, hid⟩ := rest.1 may
  have q : Threshold.atLeast n (∅ : Set (Fin n)) = (· = .univ) := funext fun s => propext (by rw [Threshold.atLeast, Set.empty_union, full_iff])
  exact ⟨fun A a b => (hid.2 _ _ _ _ _ A a b).trans (g _ (by rw [hn, hN])), a₁ _, a₂, a₃ _, q ▸ e ▸ a₄, e ▸ a₅, e ▸ a₆, e ▸ a₇, e ▸ a₈⟩
end Vrf.Core.Table
