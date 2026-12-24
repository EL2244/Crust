import BraidConjugacy.Outer.Split
import BraidConjugacy.Loops.Veering

/-!
# The loops that several braids all fix

A positive braid moves every loop to the same side, so a product of conjugates of such braids fixes only what all its
factors fix. We replace each braid by one of this kind with the same fixed simple loops, and multiply. Cutting along the
fixed loops of the product gives the tubes that the braids have in common.
-/

noncomputable section

namespace BraidConjugacy

open FreeGroup Complexity Finset

variable {n : ℕ} {zs zs' : List Word} {g : Word} {φ : Braid} {x : F}

/-- A conjugate of a positive braid that fixes the same simple loops as `g`. It stirs each tube of `g` once. -/
def veer (n : ℕ) (g : Word) : Word :=
  ((List.range n).filter fun i => i + 1 ∉ (splitFrame n g).2).flatMap fun i =>
    (splitFrame n g).1 ++ [(i, true)] ++ invRev (splitFrame n g).1

/-- A single braid whose fixed simple loops are the common ones of a list of braids. -/
def veerAll (n : ℕ) (gs : List Word) : Word := gs.flatMap (veer n)

@[polytime] theorem polyTime_veerAll : PolyTime fun p : ℕ × List Word => veerAll p.1 p.2 := by polytime

theorem veering_flatMap {α : Type*} {l : List α} {f : α → Word} (h : ∀ a ∈ l, Veering (braid (f a))) :
    Veering (braid (l.flatMap f)) ∧ ∀ x : F, braid (l.flatMap f) • x = x ↔ ∀ a ∈ l, braid (f a) • x = x := by
  have all : ∀ β ∈ (l.map f).map braid, Veering β := by simpa only [List.forall_mem_map] using h
  rw [List.flatMap_def, braid_flatten]
  exact ⟨veering_prod all, fun x => by simp only [prod_smul_eq_iff_of_veering all, List.forall_mem_map]⟩

theorem veer_spec (hg : OnStrands 0 n g) : OnStrands 0 n (veer n g) ∧ Veering (braid (veer n g)) ∧
    ∀ x, IsLoop n x → (braid (veer n g) • x = x ↔ braid g • x = x) := by
  obtain ⟨hT, fixed⟩ := splitFrame_spec hg
  unfold veer
  generalize splitFrame n g = T at hT fixed
  have value (i : ℕ) : braid (T.1 ++ [(i, true)] ++ invRev T.1) = braid T.1 * σ i * (braid T.1)⁻¹ := by
    simp [braid_cons, mul_assoc]
  have on {i} (lt : i < n) (h : i + 1 ∉ T.2) : OnStrands 0 n (T.1 ++ [(i, true)] ++ invRev T.1) := by
    simpa [hT.onStrands] using lt_of_le_of_ne (Nat.succ_le_of_lt lt) fun eq => h (eq.symm ▸ hT.last_mem : i.succ ∈ T.2)
  obtain ⟨veers, common⟩ := veering_flatMap (l := (List.range n).filter fun i => i + 1 ∉ T.2)
    (f := fun i => T.1 ++ [(i, true)] ++ invRev T.1) fun i _ => value i ▸ (veering_σ i).conj _
  refine ⟨onStrands_flatMap.2 fun i hi => by simp at hi; exact on hi.1 hi.2, veers, fun x hx => ?_⟩
  rw [common, ← fixed x hx, hT.inside_le_iff]
  simp only [List.mem_filter, List.mem_range, decide_eq_true_eq, and_imp, ← value, MulAction.mem_stabilizer_iff]

theorem veerAll_spec {gs : List Word} (h : ∀ g ∈ gs, OnStrands 0 n g) : OnStrands 0 n (veerAll n gs) ∧
    Veering (braid (veerAll n gs)) ∧ ∀ x, IsLoop n x → (braid (veerAll n gs) • x = x ↔ ∀ g ∈ gs, braid g • x = x) :=
  let ⟨veers, common⟩ := veering_flatMap fun g hg => (veer_spec (h g hg)).2.1
  ⟨onStrands_flatMap.2 fun g hg => (veer_spec (h g hg)).1, veers,
    fun x hx => (common x).trans (forall₂_congr fun g hg => (veer_spec (h g hg)).2.2 x hx)⟩

/-! ## The common frame -/

/-- A frame has more than one tube if an essential loop stays outside its tubes. -/
theorem Frame.Valid.two_lt_card {T : Frame} (hT : T.Valid n) (essential : Essential n x)
    (h : T.inside n ≤ MulAction.stabilizer Braid x) : 2 < #T.2 := by
  by_contra few
  refine essential.lt_turn.ne' (h (Frame.mem_inside.2 ⟨turn_mem n, fun c hc => ?_⟩))
  obtain rfl | rfl : c = 0 ∨ c = n := by
    by_contra inner
    have := hT.le_last c hc
    exact few (Finset.two_lt_card.2 ⟨0, hT.zero_mem, c, hc, n, hT.last_mem, by omega⟩)
  · simp
  · rw [smul_around hT.onStrands.mem le_rfl le_rfl, smul_around (turn_mem _) le_rfl le_rfl]

/-- The finest frame inside whose tubes all the braids of a list act. -/
def commonFrame (n : ℕ) (zs : List Word) : Frame := splitFrame n (veerAll n zs)

@[polytime] theorem polyTime_commonFrame : PolyTime fun p : ℕ × List Word => commonFrame p.1 p.2 := by polytime

/-- The simple loops that all the braids of a list fix. -/
def commonLoops (n : ℕ) (zs : List Word) : Set F := {x | IsLoop n x ∧ ∀ z ∈ zs, braid z • x = x}

section
variable (h : ∀ z ∈ zs, OnStrands 0 n z)
include h

theorem valid_commonFrame : (commonFrame n zs).Valid n := (splitFrame_spec (veerAll_spec h).1).1

theorem mem_commonLoops (hx : IsLoop n x) :
    x ∈ commonLoops n zs ↔ (commonFrame n zs).inside n ≤ MulAction.stabilizer Braid x :=
  (and_iff_right hx).trans (((splitFrame_spec (veerAll_spec h).1).2 x hx).trans ((veerAll_spec h).2.2 x hx)).symm

theorem loop_mem_commonLoops {c : ℕ} (hc : c ∈ (commonFrame n zs).2) (pos : 0 < c) :
    braid (commonFrame n zs).1 • around 0 c ∈ commonLoops n zs :=
  (mem_commonLoops h ((isLoop_around pos ((valid_commonFrame h).le_last c hc)).smul
    (valid_commonFrame h).onStrands.mem)).2 fun _ hp => (Frame.mem_inside.1 hp).2 c hc

/-- **The braids that fix all the common loops are those that act inside the tubes.** -/
theorem inside_commonFrame : (commonFrame n zs).inside n = fixing n (commonLoops n zs) := by
  refine le_antisymm (fun p hp => mem_fixing.2 ⟨hp.1, fun x hx => (mem_commonLoops h hx.1).1 hx hp⟩)
    fun p hp => Frame.mem_inside.2 ⟨hp.1, fun c hc => ?_⟩
  rcases c.eq_zero_or_pos with rfl | pos
  exacts [by simp, hp.2 ⟨_, loop_mem_commonLoops h hc pos⟩]

theorem mem_inside_commonFrame (hg : g ∈ zs) : braid g ∈ (commonFrame n zs).inside n :=
  (inside_commonFrame h).ge ⟨(h g hg).mem, fun x => x.2.2 g hg⟩

/-- The frame has more than one tube exactly when the braids fix a common essential loop. -/
theorem two_lt_card_commonFrame : 2 < #(commonFrame n zs).2 ↔ ∃ x ∈ commonLoops n zs, Essential n x := by
  have hT := valid_commonFrame h
  constructor
  · intro many
    obtain ⟨c, hc, inner⟩ := not_subset.1 fun sub : (commonFrame n zs).2 ⊆ {0, n} =>
      ((card_le_card sub).trans (card_insert_le ..)).not_gt many
    have := hT.le_last c hc
    simp only [mem_insert, mem_singleton] at inner
    exact ⟨_, loop_mem_commonLoops h hc (by omega), (essential_around (by omega) this (by omega)).smul hT.onStrands.mem⟩
  · exact fun ⟨x, hx, essential⟩ => hT.two_lt_card essential ((mem_commonLoops h hx.1).1 hx)

/-- A braid that takes the list into the tubes of another list takes the tubes there too. -/
theorem conj_mem_commonFrame (h' : ∀ z ∈ zs', OnStrands 0 n z) (hφ : φ ∈ Br 0 n)
    (maps : ∀ z ∈ zs, φ * braid z * φ⁻¹ ∈ (commonFrame n zs').inside n) :
    ∀ p ∈ (commonFrame n zs).inside n, φ * p * φ⁻¹ ∈ (commonFrame n zs').inside n := by
  simp only [inside_commonFrame h, inside_commonFrame h', mem_fixing, mul_smul, ← eq_inv_smul_iff (g := φ)] at maps ⊢
  exact fun p hp => ⟨mul_mem (mul_mem hφ hp.1) (inv_mem hφ),
    fun x hx => hp.2 _ ⟨hx.1.smul (inv_mem hφ), fun z hz => (maps z hz).2 x hx⟩⟩

end

end BraidConjugacy
