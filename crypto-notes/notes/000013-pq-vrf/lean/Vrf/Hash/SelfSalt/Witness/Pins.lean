import Vrf.Hash.SelfSalt.Statement.Witness
import Vrf.Hash.SelfSalt.Proof.Correct
import Vrf.Hash.Bias.Proof.Chance
import Vrf.Hash.Delay.Proof.Base
/-! Pins of the games, the content of the ideal of bias, and members of the types. -/
noncomputable section
namespace Vrf.Hash.SelfSalt
open Classical Common Quantum.Textbook Vrf.Core Vrf.Hash.Bias

theorem pr_ret {X : Type} (a : Prop) : (rom X).Pr (pure a) = if a then 1 else 0 := by
  rw [Env.Pr, Env.law_pure, PMF.pure_apply]; by_cases h : a <;> simp [h]
theorem sound_two {n : ℕ} (hn : n ≤ 31) : Sound {h | ∃ x < n, h = [0, x]} := by
  have two (t) : values {h | ∃ x < n, h = [0, x]} (t + 2) = ∅ := by
    ext; simp only [values, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]; rintro ⟨_, ⟨x, -, rfl⟩, h⟩; simp at h
  have zero : (values {h | ∃ x < n, h = [0, x]} 0).Subsingleton := by
    rintro _ ⟨_, ⟨x, -, rfl⟩, h⟩ _ ⟨_, ⟨y, -, rfl⟩, k⟩; simp at h k; omega
  rintro (_ | _ | t)
  · exact ⟨fun _ => zero, (Set.encard_le_one_iff_subsingleton.2 zero).trans (by norm_num)⟩
  · refine ⟨by simp [two 0], (Set.encard_le_encard (t := Finset.range n) ?_).trans ?_⟩
    · rintro _ ⟨_, ⟨x, l, rfl⟩, h⟩; simp at h; simpa [← h] using l
    · rw [Set.encard_coe_eq_coe_finsetCard, Finset.card_range]; exact_mod_cast hn
  · simp [two t]
theorem not_sound : ¬ Sound {[0, 0], [1]} := fun h =>
  absurd ((h 0).1 ⟨0, [0, 0], by simp, rfl⟩ (x := 0) ⟨[0, 0], by simp, rfl⟩ (y := 1) ⟨[1], by simp, rfl⟩) (by decide)
theorem pins : Pins := by
  refine ⟨?_, not_sound, fun h => ?_, sound_two le_rfl, fun h => ?_, fun X => ?_, fun X => ?_, rfl⟩
  · have one (t) : values {[0], [1]} (t + 1) = ∅ := by
      ext; simp only [values, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]; rintro ⟨_, rfl | rfl, h⟩ <;> simp at h
    rintro (_ | t)
    · refine ⟨by simp [one 0], (Set.encard_le_encard (t := {0, 1}) ?_).trans ?_⟩
      · rintro _ ⟨_, rfl | rfl, h⟩ <;> simp at h <;> simp [← h]
      · rw [Set.encard_pair (by decide)]; norm_num
    · simp [one t]
  · exact absurd ((h 1).1 ⟨0, [0, 0, 0], by simp, rfl⟩ (x := 0) ⟨[0, 0], by simp, rfl⟩ (y := 1) ⟨[0, 1], by simp, rfl⟩) (by decide)
  · have : ((Finset.range 32 : Finset ℕ) : Set ℕ) ⊆ values {h | ∃ x < 32, h = [0, x]} 1 := fun x hx =>
      ⟨[0, x], ⟨x, by simpa using hx, rfl⟩, rfl⟩
    have := (Set.encard_le_encard this).trans (h 1).2
    rw [Set.encard_coe_eq_coe_finsetCard, Finset.card_range] at this
    exact absurd this (by decide)
  · refine (pr_ret (True ∧ none ∉ [some [0, 0], some [1]] ∧ ¬ Sound {h | some h ∈ [some [0, 0], some [1]]})).trans (if_pos ?_)
    refine ⟨trivial, by simp, ?_⟩
    convert not_sound using 2
    ext; simp
  · exact (pr_ret (True ∧ none ∉ [(none : Option (List ℕ))] ∧ True)).trans (if_neg (by simp))

theorem pr_coord {ι Y : Type} [Fintype ι] [Fintype Y] [Nonempty Y] [k : Fintype (ι → Y)] (c : ι) (E : Y → Prop) :
    pr (unif (ι → Y)) (fun R => E (R c)) = pr (unif Y) E := by
  obtain rfl : k = Pi.instFintype := Subsingleton.elim ..
  rw [pr_mean, pr_mean, ← Delay.mean_redraw c]; simp
theorem pr_coords {ι Y : Type} [Fintype ι] [Fintype Y] [Nonempty Y] [k : Fintype (ι → Y)] {c c' : ι} (h : c' ≠ c) (E : Y → Prop) :
    pr (unif (ι → Y)) (fun R => E (R c) ∧ E (R c')) = pr (unif Y) E ^ 2 := by
  rw [sq]; conv_rhs => rw [← pr_coord (k := k) c' E]; enter [1]; rw [pr_coord]
  obtain rfl : k = Pi.instFintype := Subsingleton.elim ..
  rw [pr_mean, pr_mean, pr_mean, ← ENNReal.toReal_mul, ← Delay.mean_redraw c, ← mean_mul]
  simp only [Function.update_self, Function.update_of_ne h, ind_and, mean_mul_const]
theorem sound_single {V : Type} (h : List V) : Sound {h} := fun t => by
  have : (values {h} t).Subsingleton := by
    rintro x ⟨_, rfl, a⟩ y ⟨_, rfl, b⟩; exact Option.some.inj (a.symm.trans b)
  exact ⟨fun _ => this, (Set.encard_le_one_iff_subsingleton.2 this).trans (by norm_num)⟩
theorem menu : Menu := by
  intro w m L D _ i t d T
  refine ⟨fun k β C hC => ?_, fun ε h => ?_, fun t' lt k β C hC => ?_⟩
  · let S := (values (C i) t).toFinite.toFinset
    have c : (S.card : ℝ) ≤ 31 := by
      have := (hC i t).2
      rw [(values (C i) t).toFinite.encard_eq_coe_toFinset_card] at this
      exact_mod_cast this
    refine (pr_mono _ (E' := fun R : Fin m × Fin L × Str w × D → Node => ∃ x ∈ S, R (i, t, x, d) ∈ T) ?_).trans
      ((pr_exists S _ _ fun x _ => (pr_coord (i, t, x, d) (· ∈ T)).le).trans (mul_le_mul_of_nonneg_right c (pr_pos ..)))
    rintro R ⟨l, a, y, hy, b⟩
    obtain ⟨⟨i', t', x, d'⟩, hc, e⟩ := List.mem_map.1 b
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl, rfl, rfl⟩ := e
    exact ⟨x, (Set.Finite.mem_toFinset _).2 (a _ hc), hy⟩
  · refine le_trans ?_ (h (fun _ => ⟨0, 0, 0⟩) 0 (fun _ => {List.replicate (t + 1) 0}) fun _ => sound_single _)
    refine (pr_coord (i, t, (0 : Str w), d) (· ∈ T)).ge.trans (pr_mono _ fun R hR => ⟨[(i, t, 0, d)], ?_, _, hR, .head _⟩)
    rintro _ (_ | ⟨_, ⟨⟩⟩)
    exact ⟨_, rfl, by simp⟩
  · let S := (values (C i) t').toFinite.toFinset
    have c : (S.card : ℝ) ≤ 31 := by
      have := (hC i t').2
      rw [(values (C i) t').toFinite.encard_eq_coe_toFinset_card] at this
      exact_mod_cast this
    let a : Str w := if h : (values (C i) t).Nonempty then h.choose else 0
    refine (pr_mono _ (E' := fun R : Fin m × Fin L × Str w × D → Node => ∃ x ∈ S, R (i, t, a, d) ∈ T ∧ R (i, t', x, d) ∈ T) ?_).trans
      ((pr_exists S _ _ fun x _ => (pr_coords (c := (i, t, a, d)) (c' := (i, t', x, d)) (by simp [lt.ne']) (· ∈ T)).le).trans
        (mul_le_mul_of_nonneg_right c (sq_nonneg _)))
    rintro R ⟨l, v, ⟨y, hy, b⟩, y', hy', b'⟩
    obtain ⟨⟨i₁, t₁, x, d₁⟩, hc, e⟩ := List.mem_map.1 b
    obtain ⟨⟨i₂, t₂, x', d₂⟩, hc', e'⟩ := List.mem_map.1 b'
    simp only [Prod.mk.injEq] at e e'
    obtain ⟨rfl, rfl, rfl, rfl⟩ := e
    obtain ⟨rfl, rfl, rfl, rfl⟩ := e'
    obtain ⟨h, hh, z⟩ := v _ hc'
    have n : (t₁ : ℕ) + 1 < h.length := (Nat.succ_le_of_lt lt).trans_lt (List.getElem?_eq_some_iff.1 z).1
    have ne : (values (C i₂) t₁).Nonempty := ⟨x, v _ hc⟩
    have : a = x := (hC _ t₁).1 ⟨_, h, hh, List.getElem?_eq_getElem n⟩ (by simp only [a, dif_pos ne]; exact ne.choose_spec) (v _ hc)
    exact ⟨x', (Set.Finite.mem_toFinset _).2 (v _ hc'), this ▸ hy, hy'⟩
theorem wired : Wired := ⟨fun _ _ _ _ _ _ => ⟨rfl, rfl, fun _ => rfl⟩, fun _ _ _ _ _ _ _ => Iff.rfl⟩
theorem vectors : Vectors := by constructor <;> decide
theorem inhabited : Inhabited :=
  ⟨⟨⟨_, sizes.2.2.2 17⟩⟩, fun _ _ _ _ => ⟨⟨Unit, pure (fun _ => ⟨0, 0, 0⟩, ()), fun _ _ => pure []⟩⟩,
    fun _ => ⟨⟨⟨0, 0, 0, 0, 0, 0⟩⟩, ⟨⟨0, 0, 0⟩⟩, ⟨.next 0⟩⟩, fun _ _ => ⟨fun i β d => (i, β, d), by simp⟩⟩
end Vrf.Hash.SelfSalt
