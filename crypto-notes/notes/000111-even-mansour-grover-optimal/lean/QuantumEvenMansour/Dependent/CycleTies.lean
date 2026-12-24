import QuantumEvenMansour.Ties
import QuantumEvenMansour.Majority.Ties
import QuantumEvenMansour.Cycle.Coupling

/-! # Ties in the cyclic case

This is Proposition 12.4 for one key and one pair of paths. With three swap rounds, round 0 supplies the third hit. A
classical query is itself in round 0, and matters only if two swap rounds have been seen. A permutation query matters only
if one more swap round has been seen, and its pair is joined by an entry of round 0. -/

noncomputable section
namespace QuantumEvenMansour.Dependent
open Finset Function Equiv Ties Majority Cycle
open Fintype (card)
open scoped BigOperators
variable {r w : ℕ} {R : Finset (Fin r)}

/-- There are three swap rounds, far enough from both ends of the cipher. -/
structure Centered (w : ℕ) (R : Finset (Fin r)) : Prop where
  three : #R = 3
  long : 3 ≤ w ∧ 2 * w ≤ r + 3
  middle : ∀ c ∈ R, w ≤ c.val + 3 ∧ c.val < w

theorem Centered.odd (h : Centered w R) : #R % 2 = 1 := by rw [h.three]

/-- Round 0 and two swap rounds, on the paths before or after it, span at least `w` rounds. -/
theorem Centered.apart (h : Centered w R) {c c' : Fin r} (hc : c ∈ R) (hc' : c' ∈ R) (ne : c ≠ c') (a b : Fin 2) :
    Apart w (fun _ => True) r (index r a c) (index r b c') := by
  have long := h.long
  have first := h.middle c hc
  have second := h.middle c' hc'
  have ne := Fin.val_ne_of_ne ne
  have two (a : Fin 2) (c : ℕ) : index r a c = c ∨ index r a c = r + 1 + c := by
    obtain h | h : a.val = 0 ∨ a.val = 1 := by omega
    all_goals simp [index, h]
  have := two a c
  have := two b c'
  exact ⟨by omega, by omega, by omega, .inl (by omega)⟩

variable {X : Type} [Fintype X] [DecidableEq X] [AddCommGroup X] {t : ℕ} {e : X × X} {g : Database (Fin r) X → ℝ}

omit [Fintype X] [AddCommGroup X] in
theorem covers_pair : ∀ a ∈ members e, ∃ i : Fin (0 + 2), ![e.2, e.1] i = a :=
  fun _ ha => (mem_members.1 ha).elim (fun h => ⟨1, h.symm⟩) fun h => ⟨0, h.symm⟩

/-- The part of the state in which a query at `x` can upset the vote of the pair `e`. -/
def upset (k : ℕ → X) (R : Finset (Fin r)) (x : Point (Fin r) X) (e : X × X) (g : Database (Fin r) X → ℝ)
    (H : Layers r X) : ℝ :=
  onPaths k x (members e) H * component k (fun H I => x.1 ∈ R ∧ ∃ c ∈ R.erase x.1, c ∈ seen k (members e) H I) g H

/-- On the rest of the state, the majority commutes with the query. -/
theorem commutator_eq_upset (three : #R = 3) (k : ℕ → X) (x : Point (Fin r) X) (φ : X → ℝ) (e : X × X)
    (g : Database (Fin r) X → ℝ) :
    commutatorWith (majority R e) (phase k x φ) (fun H => expand g (rounds k H)) =
      commutatorWith (majority R e) (phase k x φ) (upset k R x e g) := by
  rw [apply_eq_component (U := members e) _ fun S => x.1 ∈ R ∧ ∃ c ∈ R.erase x.1, c ∈ S]
  · funext H
    unfold upset
    generalize component k _ g = f
    have closed : e.1 ∈ members e ↔ e.2 ∈ members e := by simp [mem_members]
    rw [← onPaths_mul_commutator k x φ (subset_refl (members e))]
    simp only [commutatorWith_apply, mul_left_comm (phase k x φ _) (onPaths k x _ _), majority_onPaths k x closed, mul_sub]
  · intro S f few fixed
    by_cases inside : x.1 ∈ R
    · simpa using commutator_eq_zero_of_unseen (s := 1) (μ := ∅) k x φ three ⟨by simp, by simp⟩ (by simp)
        (subset_refl (members e)) f ∅ (by simp) fun c hc _ => funext fun H =>
          sub_eq_zero.2 (average_of_fixed (act := twist c) fun σ hσ => fixed c (fun h => few ⟨inside, c, hc, h⟩) σ hσ H).symm
    · exact commutator_majority_of_notMem k x φ inside f

/-- If moreover the transcript joins the two paths, there is a tie. -/
theorem expect_upset_sq_le (k : ℕ → X) (x : Point (Fin r) X) (τ : Table X) (few : Few X t) (centered : Centered w R)
    (ne : e.1 ≠ e.2) (bounded : ∀ I, g I ≠ 0 → Bounded t I) :
    𝔼 H : Layers r X, (ind (ends k H e ∈ τ) * upset k R x e g H) ^ 2 ≤
      walkFactor r / card X * ∑ I, g I ^ 2 * risk 0 w (fun _ => True) k x.2 τ I := by
  let Q (H : Layers r X) (I : Database (Fin r) X) := (ends k H e ∈ τ ∧ ∃ a ∈ members e, Passes k (path H a) x) ∧
    x.1 ∈ R ∧ ∃ c ∈ R.erase x.1, c ∈ seen k (members e) H I
  have same (H : Layers r X) : ind (ends k H e ∈ τ) * upset k R x e g H = component k Q g H := by
    refine Eq.trans ?_ (ind_mul_component (fun H => ends k H e ∈ τ ∧ ∃ a ∈ members e, Passes k (path H a) x) _ g)
    rw [upset, onPaths, ind_and, exists_passes_iff, mul_assoc]
    split_ifs with h
    exacts [by rw [ind_pos h], by rw [ind_neg h]]
  simp only [same]
  rw [div_mul_eq_mul_div, le_div_iff₀' (Nat.cast_pos.2 Fintype.card_pos)]
  refine expect_component_sq_le (m := 0) (by norm_num) few (injective_pair_iff_ne.2 ne.symm) bounded _ x.2 τ
    (Nat.cast_nonneg _) Q ?_ ?_
  · rintro H H' I same ⟨⟨joined, a, ha, passes⟩, rest⟩
    have ends_eq : ends k H e = ends k H' e := Prod.ext (congrArg (· + k r) (congrFun (same 0) _)) (congrFun (same 1) 0)
    have same (a) (ha : a ∈ members e) : path H a = path H' a := by obtain ⟨i, rfl⟩ := covers_pair a ha; exact same i
    exact ⟨⟨ends_eq ▸ joined, a, ha, same a ha ▸ passes⟩, seen_congr (k := k) (I := I) same ▸ rest⟩
  · rintro H I ⟨⟨joined, lies⟩, hx, c, hc, saw⟩
    obtain ⟨a, passes⟩ := on_line covers_pair lies
    obtain ⟨b, hit⟩ := recorded_of_seen covers_pair τ saw
    obtain ⟨h₁, h₂, h₃, far⟩ := centered.apart hx (mem_of_mem_erase hc) (ne_of_mem_erase hc).symm a b
    refine ⟨?_, _, r, _, ⟨index_lt a x.1, closing_lt, index_lt b c⟩, trivial,
      ⟨h₁.symm, h₃, h₂, by rwa [min_left_comm, max_left_comm]⟩, passes, ?_, hit⟩
    · show _ ≤ 1 + _ * ind (ends k H e ∈ τ)
      rw [ind_pos joined]
      linarith
    · rw [unroll_closing I τ (Nat.mod_succ r)]
      exact recorded_iff.2 ⟨_, joined, (congrArg Prod.fst (link_closing k (bundle (m := 0) ![e.2, e.1] H))).symm⟩

/-- The majority moves only the part of the state that has seen two swap rounds. -/
theorem sub_majority_eq (three : #R = 3) (k : ℕ → X) (e : X × X) (g : Database (Fin r) X → ℝ) :
    (1 - majority R e) (fun H => expand g (rounds k H)) =
      (1 - majority R e) (component k (fun H I => 1 < #(R ∩ seen k (members e) H I)) g) := by
  refine apply_eq_component _ (fun S => 1 < #(R ∩ S)) (fun S f few fixed => ?_) g
  have := card_sdiff_add_card_inter R S
  exact sub_eq_zero.2 (majority_eq_self (unseen := R \ S) sdiff_subset (by omega) fun c hc =>
    fixed c (mem_sdiff.1 hc).2 _ (swap_mem_permsOfFinset (by simp [mem_members]) (by simp [mem_members]))).symm

/-- If moreover one of the paths starts or ends at the classical query `x`, there is a tie. -/
theorem expect_moved_sq_le (k : ℕ → X) (x : Bool × X) (τ : Table X) (few : Few X t) (centered : Centered w R)
    (ne : e.1 ≠ e.2) (bounded : ∀ I, g I ≠ 0 → Bounded t I) :
    𝔼 H : Layers r X, (ind (side x.1 (ends k H (e.1, e.1)) = x.2) *
        (expand g (rounds k H) - majority R e (fun H => expand g (rounds k H)) H)) ^ 2 ≤
      4 * walkFactor r * ∑ I, g I ^ 2 * risk 0 w (fun _ => True) k x τ I := by
  let S := component k (fun H I => 1 < #(R ∩ seen k (members e) H I)) g
  have small (d : X × X) (ne : d.1 ≠ d.2) (same : members d = members e) :
      𝔼 H : Layers r X, (ind (side x.1 (ends k H d) = x.2) * S H) ^ 2 ≤
        walkFactor r * ∑ I, g I ^ 2 * risk 0 w (fun _ => True) k x τ I := by
    simp only [S, ← same, ind_mul_component fun H => side x.1 (ends k H d) = x.2]
    refine (one_mul _).ge.trans (expect_component_sq_le (m := 0) (by norm_num) few (injective_pair_iff_ne.2 ne.symm)
      bounded _ x τ zero_le_one _ ?_ ?_)
    · rintro H H' I same ⟨at_x, two⟩
      have ends_eq : ends k H d = ends k H' d := Prod.ext (congrArg (· + k r) (congrFun (same 0) _)) (congrFun (same 1) 0)
      have same (a) (ha : a ∈ members d) : path H a = path H' a := by obtain ⟨i, rfl⟩ := covers_pair a ha; exact same i
      exact ⟨ends_eq ▸ at_x, seen_congr (k := k) (I := I) same ▸ two⟩
    · rintro H I ⟨at_x, two⟩
      obtain ⟨c, hc, c', hc', ne⟩ := one_lt_card.1 two
      rw [mem_inter] at hc hc'
      obtain ⟨a, hit⟩ := recorded_of_seen covers_pair τ hc.2
      obtain ⟨b, hit'⟩ := recorded_of_seen covers_pair τ hc'.2
      exact ⟨one_le_weight _ _, r, _, _, ⟨closing_lt, index_lt a c, index_lt b c'⟩, trivial,
        centered.apart hc.1 hc'.1 ne a b, by rw [link_closing]; exact at_x, hit, hit'⟩
  have real : 𝔼 H : Layers r X, (ind (side x.1 (ends k H (e.1, e.1)) = x.2) * S H) ^ 2 ≤
      walkFactor r * ∑ I, g I ^ 2 * risk 0 w (fun _ => True) k x τ I := by
    obtain ⟨_ | _, x⟩ := x
    exacts [small e.swap ne.symm (pair_comm _ _), small e ne rfl]
  have ideal := small e ne rfl
  rw [← expect_majority_sq (R := R) (by rw [centered.three]) e fun H => ind (side x.1 (ends k H e) = x.2) * S H,
    majority_mul (u := fun H => ind (side x.1 (ends k H e) = x.2))
      (u' := fun H => ind (side x.1 (ends k H (e.1, e.1)) = x.2))
      fun c H => by simp only [ends, twist_first, twist_last, Perm.mul_apply, swap_apply_right]] at ideal
  calc _ ≤ 𝔼 H : Layers r X, (2 * (ind (side x.1 (ends k H (e.1, e.1)) = x.2) * S H) ^ 2 +
        2 * (ind (side x.1 (ends k H (e.1, e.1)) = x.2) * majority R e S H) ^ 2) := expect_le_expect fun H _ => by
        rw [show expand g (rounds k H) - majority R e (fun H => expand g (rounds k H)) H = S H - majority R e S H from
          congrFun (sub_majority_eq centered.three k e g) H]
        linarith [sq_nonneg (ind (side x.1 (ends k H (e.1, e.1)) = x.2) * (S H + majority R e S H))]
    _ ≤ _ := by
        rw [expect_add_distrib, ← mul_expect, ← mul_expect]
        linarith

end QuantumEvenMansour.Dependent
