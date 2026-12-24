import Tanner.Twists.Filtration

/-!
# The lower central series and the order of the group (Lemma B.2)

Commutators with the generators produce every traceless leading part of every height, and an element of determinant `1`
can have no other. So such an element can be reduced to the identity one height at a time. This identifies `G` and its
lower central series, and three consecutive heights contribute `q³ · q³ · q²` to its order. The characteristic plays no
part here.
-/

noncomputable section

namespace Tanner.Twists
open Finset Periodic
open scoped commutatorElement

variable {F : Type} [Field F] {m n l : ℕ} {g : (Periodic F m)ˣ} {v w : ZMod 3 → F}

variable (F m) in
/-- The paper's `Gₙ₊₁`, a term of the lower central series of `G`, as a group of matrices. -/
abbrev centralTerm (n : ℕ) : Subgroup (Periodic F m)ˣ := (group F m).lowerCentralSeries n

theorem centralTerm_le_group : centralTerm F m n ≤ group F m := Subgroup.lowerCentralSeries_le_self _ n

theorem centralTerm_succ_le : centralTerm F m (n + 1) ≤ centralTerm F m n :=
  Subgroup.lowerCentralSeries_antitone _ n.le_succ

variable (m) in
/-- `v` is the leading part, of height `n + 1`, of an element of `Gₙ₊₁`. -/
def Occurs (n : ℕ) (v : ZMod 3 → F) : Prop := ∃ g ∈ centralTerm F m n, HasLeadingPart g (n + 1) v

theorem Occurs.add (hv : Occurs m n v) (hw : Occurs m n w) : Occurs m n (v + w) :=
  let ⟨g, hg, hv⟩ := hv
  let ⟨h, hh, hw⟩ := hw
  ⟨g * h, mul_mem hg hh, hv.mul hw n.succ_pos⟩

theorem occurs_of_single (h : ∀ a (x : F), Occurs m n (Pi.single a x)) (v : ZMod 3 → F) : Occurs m n v := by
  rw [← univ_sum_single v, sum_mod_three]
  exact ((h _ _).add (h _ _)).add (h _ _)

/-- The generators supply every leading part of height `1`. -/
theorem occurs_zero (hm : 1 ≤ m) (v : ZMod 3 → F) : Occurs m 0 v :=
  occurs_of_single (n := 0) (fun a (x : F) => ⟨_, (u m (a + 1) x).2, hasLeadingPart_u hm a x⟩) v

/-- The bracket with a part `w` of height `1` occurs in the next term of the series. -/
theorem Occurs.bracket (hv : Occurs m n v) (hm : n + 2 ≤ m) (w : ZMod 3 → F) {v' : ZMod 3 → F}
    (h : ∀ a, v a * w (a + (n + 1 : ℕ)) - w a * v (a + 1) = v' a) : Occurs m (n + 1) v' := by
  obtain ⟨g, hg, hv⟩ := hv
  obtain ⟨g', hg', hw⟩ := occurs_zero (m := m) (by omega) w
  refine ⟨⁅g, g'⁆, Subgroup.commutator_mem_commutator hg hg', ?_⟩
  simpa only [Nat.zero_add, Nat.cast_one, h] using hv.commutator hw n.succ_pos le_rfl hm

/-- **Every member of `𝔤ₗ` is the leading part of an element of `Gₗ`.** -/
theorem occurs_of_traceless (hm : n + 1 ≤ m) (hv : Traceless (n + 1) v) : Occurs m n v := by
  induction n generalizing v with
  | zero => exact occurs_zero hm v
  | succ n ih =>
    replace ih := fun v => ih (v := v) (by omega)
    obtain height | height | height := cases_mod_three (n + 1 : ℕ)
    · refine occurs_of_single (fun a x => ?_) v
      refine (ih (Pi.single a x - Pi.single (a + 2) x) fun _ => by simp).bracket hm (Pi.single a 1) fun b => ?_
      rw [height]
      obtain rfl | rfl | rfl := cases_mod_three a <;> obtain rfl | rfl | rfl := cases_mod_three b <;>
        simp +decide [Pi.single_apply]
    · refine occurs_of_single (fun a x => ?_) v
      refine (ih (Pi.single a x) fun h => absurd (height ▸ h) (by decide)).bracket hm (Pi.single (a + 1) 1) fun b => ?_
      rw [height]
      obtain rfl | rfl | rfl := cases_mod_three a <;> obtain rfl | rfl | rfl := cases_mod_three b <;>
        simp +decide [Pi.single_apply]
    · have sum : v 0 + v 1 + v 2 = 0 := sum_mod_three v ▸ hv (by rw [Nat.cast_succ, height]; decide)
      refine (ih (fun a => if a = 0 then v 0 else if a = 1 then 0 else -v 1)
        fun h => absurd (height ▸ h) (by decide)).bracket hm 1 fun b => ?_
      obtain rfl | rfl | rfl := cases_mod_three b <;> simp +decide
      linear_combination -sum

theorem centralTerm_le_level : centralTerm F m n ≤ level F m (n + 1) := by
  induction n with
  | zero => exact group_le_level
  | succ n ih => exact Subgroup.commutator_le.2 fun g hg h hh => commutator_mem_level (ih hg) (group_le_level hh)

/-- An element of determinant `1` in `1 + ℛₙ₊₁` lies in `Gₙ₊₁`: cancel its leading part and go on to the next height. -/
theorem mem_centralTerm (hg : g ∈ level F m (n + 1)) (hdet : det g.val = 1) : g ∈ centralTerm F m n := by
  obtain ⟨k, hk⟩ : ∃ k, m - n = k := ⟨_, rfl⟩
  induction k generalizing n g with
  | zero =>
    rw [show g = 1 from Units.ext (sub_eq_zero.1 ((mem_level.1 hg).eq_zero (by omega)))]
    exact one_mem _
  | succ k ih =>
    have leading : HasLeadingPart g (n + 1) _ := ⟨hg, fun _ => rfl⟩
    obtain ⟨h, hh, same⟩ := occurs_of_traceless (m := m) (by omega) (leading.traceless n.succ_pos hdet)
    have rest : h⁻¹ * g ∈ centralTerm F m (n + 1) := by
      refine ih (same.inv_mul_mem leading n.succ_pos) ?_ (by omega)
      rw [Units.val_mul, map_mul, hdet, mul_one]
      exact det_mat ⟨h⁻¹, inv_mem (centralTerm_le_group hh)⟩
    rw [← mul_inv_cancel_left h g]
    exact mul_mem hh (centralTerm_succ_le rest)

/-- **Lemma B.2: the lower central series.** `Gₗ` consists of the elements of determinant `1` in `1 + ℛₗ`. -/
theorem mem_centralTerm_iff : g ∈ centralTerm F m n ↔ g ∈ level F m (n + 1) ∧ det g.val = 1 :=
  ⟨fun hg => ⟨centralTerm_le_level hg, det_mat ⟨g, centralTerm_le_group hg⟩⟩, fun hg => mem_centralTerm hg.1 hg.2⟩

/-- **Lemma B.2: the group.** `G` consists of the unitriangular periodic matrices of determinant `1`. -/
theorem mem_group_iff : g ∈ group F m ↔ g ∈ level F m 1 ∧ det g.val = 1 :=
  ⟨fun hg => ⟨group_le_level hg, det_mat ⟨g, hg⟩⟩, fun hg => centralTerm_le_group (mem_centralTerm (n := 0) hg.1 hg.2)⟩

/-! ## The order -/

/-- `|Gₗ| = |𝔤ₗ| |Gₗ₊₁|`, because there is one coset of `Gₗ₊₁` in `Gₗ` for each leading part. -/
theorem card_centralTerm (hm : n + 1 ≤ m) :
    Nat.card (centralTerm F m n) =
      Nat.card {v : ZMod 3 → F // Traceless (n + 1) v} * Nat.card (centralTerm F m (n + 1)) := by
  choose σ mem leading using fun v : {v : ZMod 3 → F // Traceless (n + 1) v} => occurs_of_traceless hm v.2
  have leading_mul : ∀ v (h : centralTerm F m (n + 1)), HasLeadingPart (σ v * h.1) (n + 1) v.1 := fun v h =>
    add_zero v.1 ▸ (leading v).mul (hasLeadingPart_zero_iff.2 (centralTerm_le_level h.2)) n.succ_pos
  rw [← Nat.card_prod]
  refine (Nat.card_eq_of_bijective (fun p => ⟨σ p.1 * p.2.1,
    mul_mem (mem p.1) (centralTerm_succ_le p.2.2)⟩) ⟨?_, ?_⟩).symm
  · rintro ⟨v, h⟩ ⟨v', h'⟩ same
    replace same : σ v * h.1 = σ v' * h'.1 := congrArg Subtype.val same
    obtain rfl : v = v' := Subtype.ext <| funext fun a => by
      rw [← (leading_mul v h).entry_eq, ← (leading_mul v' h').entry_eq, same]
    rw [Subtype.ext (mul_left_cancel same)]
  · rintro ⟨g, hg⟩
    obtain ⟨below, hdet⟩ := mem_centralTerm_iff.1 hg
    have own : HasLeadingPart g (n + 1) _ := ⟨below, fun _ => rfl⟩
    let v : {v : ZMod 3 → F // Traceless (n + 1) v} := ⟨_, own.traceless n.succ_pos hdet⟩
    have rest := mem_centralTerm ((leading v).inv_mul_mem own n.succ_pos)
      (mem_centralTerm_iff.1 (mul_mem (inv_mem (mem v)) hg)).2
    exact ⟨(v, ⟨_, rest⟩), Subtype.ext (mul_inv_cancel_left _ g)⟩

variable [Fintype F]

theorem card_traceless (l : ℕ) :
    Nat.card {v : ZMod 3 → F // Traceless l v} = Fintype.card F ^ if (l : ZMod 3) = 0 then 2 else 3 := by
  split_ifs with three
  · rw [pow_two, ← Fintype.card_prod, ← Nat.card_eq_fintype_card]
    refine Nat.card_eq_of_bijective (fun v => (v.1 0, v.1 1)) ⟨fun v w same => ?_, fun (x, y) => ?_⟩
    · obtain ⟨first, second⟩ := Prod.mk.inj same
      have third := (v.2 three).trans (w.2 three).symm
      rw [sum_mod_three, sum_mod_three, first, second, add_right_inj] at third
      exact Subtype.ext (funext fun a => by obtain rfl | rfl | rfl := cases_mod_three a <;> assumption)
    · refine ⟨⟨fun a => if a = 0 then x else if a = 1 then y else -(x + y), fun _ => ?_⟩, rfl⟩
      exact (sum_mod_three _).trans (add_neg_cancel (x + y))
  · rw [Nat.card_congr (Equiv.subtypeUnivEquiv (p := Traceless (F := F) l) fun _ h => absurd h three),
      Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card]

/-- **Lemma B.2: the order** of `G` is `q ^ (8 ν)`. -/
theorem card_group (ν : ℕ) : Fintype.card (group F (3 * ν)) = Fintype.card F ^ (8 * ν) := by
  have index : ∀ j ≤ ν, Nat.card (centralTerm F (3 * ν) 0) =
      Fintype.card F ^ (8 * j) * Nat.card (centralTerm F (3 * ν) (3 * j)) := fun j hj => by
    induction j with
    | zero => simp
    | succ j ih =>
      have residues : ∀ a : ZMod 3, 3 * a + 1 ≠ 0 ∧ 3 * a + 1 + 1 ≠ 0 ∧ 3 * a + 1 + 1 + 1 = 0 := by decide
      obtain ⟨first, second, third⟩ := residues j
      rw [ih (by omega), card_centralTerm (n := 3 * j) (by omega), card_centralTerm (n := 3 * j + 1) (by omega),
        card_centralTerm (n := 3 * j + 1 + 1) (by omega), show 3 * (j + 1) = 3 * j + 1 + 1 + 1 from rfl]
      simp only [card_traceless, Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat, ite_eq_right first, ite_eq_right second,
        ite_eq_left third]
      ring
  have last : centralTerm F (3 * ν) (3 * ν) = ⊥ := eq_bot_iff.2 fun g hg =>
    Units.ext (sub_eq_zero.1 ((mem_level.1 (centralTerm_le_level hg)).eq_zero (by omega)))
  rw [← Nat.card_eq_fintype_card, ← (group F (3 * ν)).lowerCentralSeries_zero, index ν le_rfl, last,
    Subgroup.card_bot, mul_one]

end Tanner.Twists
