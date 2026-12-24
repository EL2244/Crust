import LargeCoefficients.Adversary.Safe
import LargeCoefficients.Adversary.DenseColumns
import LargeCoefficients.Adversary.SpreadLemma
/-!
# The extension lemma (Lemma 4.7)

From a state, the adversary can answer safely at `2w` further vertices, even if their choice depends on the row. It fixes
the new gaps first. Each row then wishes for the entries that produce these gaps, and by the spread lemma some column of
the state grants one of the wishes.
-/
noncomputable section
namespace LargeCoefficients.Game
open Finset
open Set (EqOn)
variable {G : Game} {x : G.Row} {y : G.Column} {I J : Finset G.Vertex}

/-! ## The answers -/

/-- `z` prescribes gaps for new vertices that fit the remembered vertices `I`. -/
structure NewGaps (x : G.Row) (y : G.Column) (I : Finset G.Vertex) (z : G.Vertex → ℕ) : Prop where
  le : ∀ v, z v ≤ G.M
  root : z G.root = 0
  arc : ∀ u ∈ I, ∀ v, Points x y u v → z v = gap x y u
  last : ∀ v, G.layer v = G.w + 1 → 0 < z v

/-- The root gets gap 0, the successor of a remembered vertex inherits its gap, and all others get gap 1. Gap 0 stays out of
the last layer, because a remembered chain from the root is too short to bring it there. -/
theorem exists_newGaps (safe : Safe x y I) (rooted : Rooted x y I) (small : #I ≤ G.w) : ∃ z, NewGaps x y I z := by
  have each (v) : ∃ z : ℕ, z ≤ G.M ∧ (G.layer v = 0 → z = 0) ∧ (∀ u ∈ I, Points x y u v → z = gap x y u) ∧
      (G.layer v = G.w + 1 → 0 < z) := by
    by_cases h : ∃ u ∈ I, Points x y u v
    · obtain ⟨u, hu, points⟩ := h
      have := safe.gap_mem u hu
      have := points.1
      have short := fun zero => (rooted u hu zero).layer_lt
      refine ⟨(gap x y u).toNat, by omega, by omega, fun u' hu' points' => ?_, by omega⟩
      rw [safe.no_merge u' hu' u hu v points' points]; omega
    · have : 0 < G.M := Nat.two_pow_pos _
      exact ⟨min (G.layer v) 1, by omega, by omega, fun u hu points => (h ⟨u, hu, points⟩).elim, by omega⟩
  choose z le root arc last using each
  exact ⟨z, le, root _ rfl, fun u hu v => arc v u hu, last⟩

/-- There is room to give the vertices of `J` distinct numbers that avoid a set of `taken` ones. -/
theorem exists_fresh_numbers [NeZero G.n] (taken : Finset ℕ) (room : #J + #taken ≤ G.n) :
    ∃ s : G.Vertex → Fin G.n, Set.InjOn s J ∧ ∀ v ∈ J, (s v).val ∉ taken := by
  let blocked : Finset (Fin G.n) := {s | s.val ∈ taken}
  have few : #blocked ≤ #taken := card_le_card_of_injOn Fin.val (by simp [blocked, Set.MapsTo]) Fin.val_injective.injOn
  have enough : #J ≤ #blockedᶜ := by rw [card_compl, Fintype.card_fin]; omega
  obtain ⟨s, avoids, distinct⟩ := J.finite_toSet.exists_injOn_of_encard_le (β := Fin G.n) (t := ↑blockedᶜ) <| by
    simpa only [Set.encard_coe_eq_coe_finsetCard, Nat.cast_le] using enough
  exact ⟨s, distinct, fun v hv => by simpa [blocked] using avoids hv⟩

/-- There are entries for the new vertices `J` that have the prescribed gaps and keep the pair safe. Their successors are
unrelated to all the vertices in sight, so every new arc leads from `I` to `J`. -/
theorem NewGaps.exists_answers [NeZero G.n] {z : G.Vertex → ℕ} (hz : NewGaps x y I z) (adm : G.Admissible)
    (safe : Safe x y I) (hI : #I ≤ G.w) (hJ : #J ≤ 2 * G.w) (x' : G.Row) :
    ∃ answer : G.Vertex → Fin G.n × Fin (2 * G.M), (∀ v, (answer v).2.val = (x' v).2 + z v) ∧
      ∀ y', EqOn x' x I → EqOn (entry x' y') (entry x y) I → EqOn (entry x' y') answer J → Safe x' y' (I ∪ J) := by
  have fits (v) : (x' v).2 + z v < 2 * G.M := by have := hz.le v; omega
  obtain ⟨fresh, distinct, unrelated⟩ := exists_fresh_numbers (J := J)
    ((I ∪ J).image number ∪ I.image fun u => (entry x y u).1.val) <| by
      grw [card_union_le, card_image_le, card_image_le, card_union_le, ← adm.six_mul_w_le]
      omega
  have choice (v) : ∃ s : Fin G.n, (G.layer v ≠ G.w + 1 → s = fresh v) ∧
      (G.layer v = G.w + 1 → OneAhead s (x' v).2 ((x' v).2 + z v)) := by
    by_cases last : G.layer v = G.w + 1
    · obtain ⟨s, hs, ahead⟩ := exists_oneAhead (k := G.k + 1) (Nat.lt_add_of_pos_right (hz.last v last))
        (pow_succ' 2 G.k ▸ fits v)
      exact ⟨⟨s, hs.trans_le adm.k_lt_n⟩, fun h => (h last).elim, fun _ => ahead⟩
    · exact ⟨fresh v, fun _ => rfl, fun h => (last h).elim⟩
  choose s inner ahead using choice
  refine ⟨fun v => (s v, ⟨_, fits v⟩), fun _ => rfl, fun y' same_label same_entry answered => ?_⟩
  have old_gap (u) (hu : u ∈ I) : gap x' y' u = gap x y u := by rw [gap, gap, same_label hu, same_entry hu]
  have new_gap (v) (hv : v ∈ J) : gap x' y' v = z v := by simp [gap, answered hv]
  have old_points (u) (hu : u ∈ I) (v) : Points x' y' u v ↔ Points x y u v := by rw [Points, Points, same_entry hu]
  have new_points (u) (hu : u ∈ J) (v) (points : Points x' y' u v) :
      number v = fresh u ∧ v ∉ I ∪ J ∧ ∀ u' ∈ I, ¬Points x y u' v := by
    have : G.layer v ≤ G.w + 1 := by obtain _ | ⟨i, _⟩ := v <;> simp only [layer] <;> omega
    have is_fresh : number v = fresh u := by rw [points.2, answered hu, ← inner u (by have := points.1; omega)]
    have := is_fresh ▸ unrelated u hu
    exact ⟨is_fresh, fun h => this (mem_union_left _ (mem_image_of_mem _ h)),
      fun u' hu' h => this (mem_union_right _ (mem_image.2 ⟨u', hu', h.2.symm⟩))⟩
  refine ⟨fun u hu => ?_, fun ho => ?_, fun u hu v hv points => ?_, fun u hu last => ?_, fun u hu u' hu' v h h' => ?_⟩
  · obtain hu | hu := mem_union.1 hu
    · exact old_gap u hu ▸ safe.gap_mem u hu
    · have := hz.le u
      rw [new_gap u hu]; omega
  · obtain ho | ho := mem_union.1 ho
    · rw [old_gap _ ho, safe.root ho]
    · rw [new_gap _ ho, hz.root]; rfl
  · have hu := (mem_union.1 hu).resolve_right fun hu => (new_points u hu v points).2.1 hv
    rw [old_points u hu] at points
    obtain hv | hv := mem_union.1 hv
    · rw [old_gap u hu, old_gap v hv, safe.arc u hu v hv points]
    · rw [old_gap u hu, new_gap v hv, hz.arc u hu v points]
  · obtain hu | hu := mem_union.1 hu
    · rw [same_label hu, same_entry hu]; exact safe.last u hu last
    · rw [answered hu]; exact ahead u last
  · obtain hu | hu := mem_union.1 hu <;> obtain hu' | hu' := mem_union.1 hu'
    · exact safe.no_merge u hu u' hu' v ((old_points u hu v).1 h) ((old_points u' hu' v).1 h')
    · exact ((new_points u' hu' v h').2.2 u hu ((old_points u hu v).1 h)).elim
    · exact ((new_points u hu v h).2.2 u' hu' ((old_points u' hu' v).1 h')).elim
    · exact distinct hu hu' (Fin.ext ((new_points u hu v h).1.symm.trans (new_points u' hu' v h').1))

/-! ## Some column gives the answers -/

/-- The true copies of the vertices in `I`. -/
def trueCopies (x : G.Row) (I : Finset G.Vertex) : Finset (G.Vertex × Fin G.L) := I.image fun u => (u, (x u).1)

/-- Answers with prescribed gaps reveal the labels of the row. So the answers of spread rows are spread. -/
theorem spreadWishes_answers {ν : Law G.Row} {δ : ℝ} {d : ℕ} (hδ : 0 ≤ δ)
    (spread : ∀ J γ, Disjoint J I → ν.pr (EqOn · γ J) ≤ δ ^ #J) {J : G.Row → Finset G.Vertex} (small : ∀ x, #(J x) ≤ d)
    (new : ∀ x, Disjoint (J x) I) {z : G.Vertex → ℕ} {answer : G.Row → G.Vertex → Fin G.n × Fin (2 * G.M)}
    (gaps : ∀ x v, (answer x v).2.val = (x v).2 + z v) :
    SpreadWishes ν (fun x => trueCopies x (J x)) (fun x c => answer x c.1) d δ := by
  refine ⟨fun x => card_image_le.trans (small x), fun T γ => ?_⟩
  have member {x : G.Row} {c} (h : c ∈ trueCopies x (J x)) : c.1 ∈ J x ∧ c.2 = (x c.1).1 := by
    obtain ⟨u, hu, rfl⟩ := mem_image.1 h
    exact ⟨hu, rfl⟩
  by_cases some : ∃ x, T ⊆ trueCopies x (J x) ∧ EqOn (fun c => answer x c.1) γ T
  swap
  · exact (ν.pr_eq_zero (not_exists.1 some)).trans_le (pow_nonneg hδ _)
  obtain ⟨x₀, sub₀, agree₀⟩ := some
  rw [← card_image_of_injOn (s := T) (f := Prod.fst) fun c hc c' hc' h =>
    Prod.ext h (by rw [(member (sub₀ hc)).2, (member (sub₀ hc')).2, h])]
  refine le_trans (ν.pr_mono fun x ⟨sub, agree⟩ => forall_mem_image.2 fun c hc => ?_)
    (spread _ x₀ ((new x₀).mono_left (image_subset_iff.2 fun c hc => (member (sub₀ hc)).1)))
  have same := congrArg (·.2.val) ((agree hc).trans (agree₀ hc).symm)
  simp only [gaps, Nat.add_right_cancel_iff] at same
  exact Prod.ext ((member (sub hc)).2.symm.trans (member (sub₀ hc)).2) (Fin.ext same)

/-- The density below which a set of columns counts as negligible. -/
def θ (G : Game) : ℝ := 1 / (4 * G.N * G.L + 4) ^ G.w

theorem θ_pos : 0 < G.θ := by rw [θ]; positivity

variable [NeZero G.n]

/-- Lemma 4.4 with the paper's `L / 8nw` colors. This is where the number of copies comes from. -/
theorem Admissible.pr_not_grants_le [NeZero G.L] (adm : G.Admissible) {ν : Law G.Row} {dom} {wish : G.Row → G.Column}
    (h : SpreadWishes ν dom wish (2 * G.w) (2 / (G.L * G.M))) :
    ((unif G.Column).pr fun y => ¬Grants ν dom wish y) ≤ G.θ := by
  obtain ⟨colors, hL⟩ := adm.dvd_L
  have : NeZero colors := ⟨right_ne_zero_of_mul (hL ▸ NeZero.ne G.L)⟩
  replace hL : (G.L : ℝ) = 8 * G.n * G.w * colors := by exact_mod_cast hL
  have hLM : (0 : ℝ) < G.L * G.M := by exact_mod_cast NeZero.pos (G.L * G.M)
  have hnw : (0 : ℝ) < G.n * G.w := by exact_mod_cast Nat.mul_pos (NeZero.pos G.n) (Nat.zero_lt_of_lt adm.four_le_w)
  refine (spread_lemma h (by positivity) colors ?_).trans ?_
  · rw [← mul_div_assoc, ← mul_div_assoc, div_le_one hLM, hL]
    simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, Nat.cast_ofNat]
    exact le_of_eq (by ring)
  · have large := adm.le_L
    have base : (1 : ℝ) ≤ 4 * G.N * G.L + 4 := by have : (0 : ℝ) ≤ 4 * G.N * G.L := (by positivity); linarith
    rw [θ]
    generalize (4 * G.N * G.L + 4 : ℝ) = Q at large base
    have enough : 22 * (G.w * Real.log Q) ≤ 8 * colors := le_of_mul_le_mul_left (by rw [hL] at large; linarith) hnw
    have e_le := mul_le_mul_of_nonneg_left (Real.exp_one_lt_d9.le.trans (by norm_num : _ ≤ (22 / 8 : ℝ)))
      (mul_nonneg G.w.cast_nonneg (Real.log_nonneg base))
    rw [one_div, ← Real.exp_log (pow_pos (one_pos.trans_le base) G.w), ← Real.exp_neg, Real.log_pow, Real.exp_le_exp,
      neg_le_neg_iff, le_div_iff₀ (Real.exp_pos 1)]
    linarith

/-- The adversary has a state in the rectangle `X × Y`: a safe and rooted pair on at most `w` vertices, over which `X` is
spread and `Y` is dense. -/
def HasState (X : Set G.Row) (Y : Set G.Column) : Prop :=
  ∃ x y I, #I ≤ G.w ∧ Safe x y I ∧ Rooted x y I ∧ Spread X I x ∧ G.θ < density Y (trueCopies x I) y

/-- **Lemma 4.7.** Let every row name at most `2w` vertices. In a rectangle with a state, some pair is safe on the vertices
that its row names. -/
theorem extension_lemma [NeZero G.L] (adm : G.Admissible) {X : Set G.Row} {Y : Set G.Column} (state : HasState X Y)
    (J : G.Row → Finset G.Vertex) (hJ : ∀ x, #(J x) ≤ 2 * G.w) : ∃ x ∈ X, ∃ y ∈ Y, Safe x y (J x) := by
  obtain ⟨x₀, y₀, I, hI, safe, rooted, ⟨ν, inside, spread⟩, dense⟩ := state
  obtain ⟨z, hz⟩ := exists_newGaps safe rooted hI
  have small (x) : #(J x \ I) ≤ 2 * G.w := (card_le_card sdiff_subset).trans (hJ x)
  choose answer gaps answers_safe using fun x => hz.exists_answers adm safe hI (small x) x
  simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul] at spread
  have wishes := spreadWishes_answers (by positivity) spread small (fun _ => sdiff_disjoint) gaps
  -- `Y` is denser than the set of columns that refuse every wish.
  obtain ⟨y, -, hy, grants⟩ := Law.exists_of_pr_lt _ ((adm.pr_not_grants_le wishes).trans_lt dense)
  obtain ⟨x, hx, granted⟩ := not_not.1 grants
  obtain ⟨hX, agree⟩ := inside x hx
  refine ⟨x, hX, _, hy, (answers_safe x _ agree (fun u hu => ?_) fun v hv => ?_).mono (by simp)⟩
  · rw [entry, agree hu]
    exact piecewise_eq_of_mem _ _ _ (mem_image_of_mem _ hu)
  · rw [entry, piecewise_eq_of_notMem _ _ _ (by simp [trueCopies, (mem_sdiff.1 hv).2])]
    exact granted (mem_image_of_mem _ hv)

end LargeCoefficients.Game
