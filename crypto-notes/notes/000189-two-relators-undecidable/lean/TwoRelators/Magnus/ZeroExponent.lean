import TwoRelators.Magnus.BrittonReduction
import TwoRelators.Magnus.Rewriting

/-!
# A letter whose exponents sum to zero is a stable letter

If the exponents of `a` in `r` sum to zero, then `r` is a shorter word `s` in marked letters. Following Moldavanskii, we view
the group as an HNN extension of the group with the relator `s`, in which `a` shifts the levels. To this end we choose
another letter `b`, and allow it only on the levels from the lowest to the highest on which `s` needs it. The two subgroups
that `a` conjugates omit `b` on one of these two levels each. So they are Magnus subgroups, and Britton's lemma applies as an
algorithm.

The marked letters that are not allowed stay in the base group as free generators. They do no harm.
-/

namespace TwoRelators.Magnus

open Complexity Function
open FreeGroup hiding map_mul map_inv map_one

variable {X : Type} [Coded X] [DecidableEq X] {a b : X} {ν : ℤ} {r : FreeGroup X} {s : FreeGroup (X × ℤ)}

/-- The marked letters that are allowed when `b` is confined to the levels from `0` to `ν`. -/
def window (a b : X) (ν : ℤ) : Set (X × ℤ) := {p | p.1 ≠ a ∧ (p.1 = b → 0 ≤ p.2 ∧ p.2 ≤ ν)}

variable (a b ν s) in
/-- `s` needs `b` on the levels `0` and `ν` and nowhere beyond them, and the induction hypothesis holds for it. -/
structure FillsWindow : Prop where
  inside : support s ⊆ window a b ν
  lowest : (b, 0) ∈ support s
  highest : (b, ν) ∈ support s
  solved : IsSolved s

variable (a b ν s) in
/-- The allowed letters other than `(b, ν)`, raised by `j` levels. The stable letter conjugates `side 1` to `side 0`. -/
def side (j : ℤ) : span (window a b (ν - 1)) →* PresentedGroup {s} := ((residue s).comp (shift j)).comp (span _).subtype

namespace FillsWindow

/-- The two conjugate subgroups lie in Magnus subgroups. -/
theorem rewrites_side (h : FillsWindow a b ν s) {j : ℤ} (hj : j = 0 ∨ j = 1) :
    Rewrites s ((span (window a b (ν - 1))).map (shift j)) := by
  obtain ⟨i, hi, out⟩ : ∃ i, (b, i) ∈ support s ∧ (i < j ∨ ν + j ≤ i) :=
    hj.elim (fun _ => ⟨ν, h.highest, by omega⟩) fun _ => ⟨0, h.lowest, by omega⟩
  refine (h.solved _ hi).mono ?_
  rintro _ ⟨v, hv, rfl⟩
  refine map_mem_of_span _ hv fun p hp => move_of _ p ▸ of_mem_span fun e => ?_
  obtain ⟨eb, ei⟩ := Prod.mk.inj e
  have := hp.2 eb
  omega

theorem side_injective (h : FillsWindow a b ν s) {j : ℤ} (hj : j = 0 ∨ j = 1) : Injective (side a b ν s j) := fun c d e =>
  Subtype.ext <| by simpa using congrArg (shift (-j)) ((h.rewrites_side hj).injOn ⟨c, c.2, rfl⟩ ⟨d, d.2, rfl⟩ e)

/-- The HNN extension of the group with the relator `s`. -/
abbrev Extension (h : FillsWindow a b ν s) : Type := HNN (h.side_injective (.inr rfl)) (h.side_injective (.inl rfl))

/-- Sends `a` to the stable letter, and every other letter to its copy on level `0`. -/
noncomputable def toExtension (h : FillsWindow a b ν s) : FreeGroup X →* h.Extension :=
  lift fun x => if x = a then .t else .of (residue s (of (x, 0)))

/-- The stable letter carries each letter to all the levels on which it is allowed. -/
theorem toExtension_unmark (h : FillsWindow a b ν s) {v : FreeGroup (X × ℤ)} (hv : v ∈ span (window a b ν)) :
    h.toExtension (unmark a v) = .of (residue s v) := by
  refine map_eq_of_span (h.toExtension.comp (unmark a)) (HNNExtension.of.comp (residue s)) hv ?_
  rintro ⟨x, i⟩ ⟨hx, hi⟩
  let lowered (i : ℤ) : h.Extension := .of (residue s (of (x, i))) ^ᶜ (HNNExtension.t ^ i)
  have step (i : ℤ) (hi : x = b → 0 ≤ i ∧ i ≤ ν - 1) : lowered (i + 1) = lowered i := by
    have := HNN.of_conj_t (h.side_injective (.inr rfl)) (h.side_injective (.inl rfl)) ⟨of (x, i), of_mem_span ⟨hx, hi⟩⟩
    simp only [lowered]
    rw [add_comm i 1, zpow_add, zpow_one, ← conj_conj, add_comm 1 i]
    exact congrArg (· ^ᶜ _) (this.trans (congrArg _ (by simp [side])))
  have all : lowered i = lowered 0 := by
    dsimp only at hx hi
    induction i using Int.induction_on with
    | zero => rfl
    | succ i ih => rw [step i (by grind), ih (by grind)]
    | pred i ih => rw [← step _ (by grind), sub_add_cancel, ih (by grind)]
  simpa [lowered, conj, toExtension, show x ≠ a from hx, mul_assoc] using congrArg (· ^ᶜ (HNNExtension.t ^ i)⁻¹) all.symm

/-- The one-relator group is a retract of the extension, so an equation in the latter holds in the former. -/
theorem residue_eq_of_toExtension_eq (h : FillsWindow a b ν s) (hr : IsConj (unmark a s) r) {g : FreeGroup X}
    {v : FreeGroup (X × ℤ)} (e : h.toExtension g = .of (residue s v)) : residue r (unmark a v) = residue r g := by
  obtain ⟨φ, hφ⟩ := exists_comp_residue (r := s) ((residue r).comp (unmark a))
    (map_eq_one_of_isConj (residue r) hr.symm (residue_self r))
  obtain ⟨ρ, base, stable⟩ := HNN.exists_lift (h.side_injective (.inr rfl)) (h.side_injective (.inl rfl)) φ (residue r (of a))
    fun c => by simp [side, hφ, unmark_shift, conj, mul_assoc]
  have retract : ρ.comp h.toExtension = residue r := ext_hom _ _ fun x => by
    by_cases hx : x = a <;> simp [toExtension, base, stable, hx, hφ]
  rw [← DFunLike.congr_fun retract g, ρ.comp_apply, e, base, hφ]
  rfl

/-- To move an element across the stable letter, rewrite it into the Magnus subgroup and shift it. -/
theorem solvable_pass (h : FillsWindow a b ν s) {j : ℤ} (hj : j = 0 ∨ j = 1) (j' : ℤ) :
    Solvable fun g g' => ∃ c, residue s g = side a b ν s j c ∧ residue s g' = side a b ν s j' c := by
  classical
  obtain ⟨f, hf, sound, complete⟩ := h.rewrites_side hj
  refine ⟨fun g => if shift (-j) (f g) ∈ span (window a b (ν - 1)) then some (shift j' (shift (-j) (f g))) else none,
    ?_, fun g g' result => ?_, ?_⟩
  · have := isDecidable_span (Y := window a b (ν - 1)) (by unfold window; computable)
    have := computable_move (X := X) (φ := (· + -j)) (by computable)
    have := computable_move (X := X) (φ := (· + j')) (by computable)
    unfold shift
    computable
  · obtain ⟨mem, ⟨⟩⟩ := Option.ite_none_right_eq_some.1 result
    exact ⟨⟨_, mem⟩, by simp [side, sound], rfl⟩
  · rintro g g' result ⟨c, hc, -⟩
    simp [complete g _ ⟨c, c.2, rfl⟩ hc] at result

/-- We can tell which words lie in the base group, and write them in marked letters. -/
theorem solvable_base (h : FillsWindow a b ν s) : Solvable fun g v => h.toExtension g = .of (residue s v) := by
  obtain ⟨f, hf, yes, no⟩ := solvable_mem_base (h.side_injective (.inr rfl)) (h.side_injective (.inl rfl))
    (π := residue s) (by computable) (PresentedGroup.mk_surjective _)
    (Bool.forall_bool.2 ⟨h.solvable_pass (.inr rfl) 0, h.solvable_pass (.inl rfl) 1⟩)
  let letter (l : X × Bool) : Bool ⊕ FreeGroup (X × ℤ) :=
    if l.1 = a then .inl l.2 else .inr (cond l.2 (of (l.1, 0)) (of (l.1, 0))⁻¹)
  have same (g : FreeGroup X) : h.toExtension g = wordValue _ _ (residue s) (g.toWord.map letter) := by
    conv_lhs => rw [← mk_toWord (x := g), toExtension, lift_mk]
    rw [wordValue, List.map_map]
    congr 2 with ⟨x, _ | _⟩ <;> by_cases hx : x = a <;> simp [letter, hx, sign]
  exact ⟨fun g => f (g.toWord.map letter), by unfold letter; computable, fun g v e => (same g).trans (yes _ v e),
    fun g v e hg => no _ v e ((same g).symm.trans hg)⟩

/-- **Words can be rewritten into the Magnus subgroups of the base group.** -/
theorem rewrites (h : FillsWindow a b ν s) (hr : IsConj (unmark a s) r) {y : X × ℤ} (hy : y ∈ support s) :
    Rewrites r ((span (window a b ν \ {y})).map (unmark a)) := by
  obtain ⟨test, htest, yes, no⟩ := h.solvable_base
  obtain ⟨f, hf, sound, complete⟩ := h.solved y hy
  have relator : h.toExtension r = 1 := by
    obtain ⟨v, hv, hs⟩ := support_subset_iff.1 h.inside
    refine map_eq_one_of_isConj _ (((unmark a).map_isConj hs).trans hr) ?_
    rw [h.toExtension_unmark hv, map_eq_one_of_isConj _ hs.symm (residue_self s), map_one]
  refine ⟨fun g => (test g).elim g fun v => unmark a (f v), by computable [computable_unmark a], fun g => ?_, ?_⟩
  · dsimp only
    rcases e : test g with _ | v
    exacts [rfl, h.residue_eq_of_toExtension_eq hr (sound v ▸ yes g v e)]
  · rintro g _ ⟨u, hu, rfl⟩ hg
    replace hg := (map_eq_of_residue_eq _ relator hg).trans (h.toExtension_unmark (span_mono Set.sdiff_subset hu))
    dsimp only
    rcases e : test g with _ | v
    · exact (no g u e hg).elim
    · exact congrArg (unmark a) <| complete v u (span_mono (fun _ hp => hp.2) hu) <|
        HNNExtension.of_injective _ ((yes g v e).symm.trans hg)

end FillsWindow

/-- A word that needs `b` on some level can be shifted to fill a window. -/
theorem exists_fillsWindow {i : ℤ} (hb : (b, i) ∈ support (mark a r)) (ih : ∀ j, IsSolved (shift j (mark a r))) :
    ∃ j ν, FillsWindow a b ν (shift j (mark a r)) := by
  let levels := ((support_finite (mark a r)).toFinset.filter (·.1 = b)).image Prod.snd
  have mem (i : ℤ) : i ∈ levels ↔ (b, i) ∈ support (mark a r) := by simp [levels]
  obtain ⟨μ, hμ, least⟩ := levels.exists_min_image id ⟨i, (mem i).2 hb⟩
  obtain ⟨ν, hν, greatest⟩ := levels.exists_max_image id ⟨i, (mem i).2 hb⟩
  refine ⟨-μ, ν - μ, fun p hp => ?_, by simpa [mem_support_shift, mem] using hμ,
    by simpa [mem_support_shift, mem] using hν, ih _⟩
  rw [mem_support_shift] at hp
  refine ⟨(support_subset (mark_mem_span a (mem_span_univ r)) hp).2, fun e => ?_⟩
  rw [e, ← mem] at hp
  have : μ ≤ p.2 - -μ ∧ p.2 - -μ ≤ ν := ⟨least _ hp, greatest _ hp⟩
  omega

/-- **The induction step, when the exponents of some letter sum to zero.** -/
theorem isSolved_of_height_zero (zero : height a r = 0) (ih : ∀ j, IsSolved (shift j (mark a r))) : IsSolved r := by
  intro z hz
  have hr : unmark a (mark a r) = r := by simp [unmark_mark, zero]
  obtain ⟨⟨b, i⟩, hb, occurs⟩ := exists_mem_support (unmark a) (hr.symm ▸ hz)
  obtain ⟨j, ν, h⟩ := exists_fillsWindow hb ih
  have hs : IsConj (unmark a (shift j (mark a r))) r := (isConj_iff.2 ⟨of a ^ j, by rw [unmark_shift, hr]⟩).symm
  obtain rfl | ne := eq_or_ne a z
  · -- The words without `a` are those on level `0`, and the relator needs a letter `y` on some other level.
    obtain ⟨y, hy, off⟩ := exists_mem_support (z := a) (unmark a) fun ⟨u, hu, e⟩ => hz ⟨u, hu, e.trans hs⟩
    refine (h.rewrites hs hy).mono fun u hu => map_mem_of_span (.id _) hu fun x hx => ?_
    refine ⟨of (x, 0), of_mem_span ⟨⟨hx, fun _ => (h.inside h.lowest).2 rfl⟩, fun (e : _ = y) => off ?_⟩, by simp⟩
    simpa [← e] using of_mem_span hx
  · -- A word without `b` is a power of `a` times a word that has `b` on no level.
    obtain rfl : b = z := by_contra fun hb => occurs <| by
      have := zpow_mem (of_mem_span (Y := {z}ᶜ) ne) i
      rw [unmark_of]
      exact mul_mem (mul_mem this (of_mem_span hb)) (inv_mem this)
    obtain ⟨f, hf, sound, complete⟩ := h.rewrites hs h.lowest
    refine ⟨fun g => f (g * (of a ^ height a g)⁻¹) * of a ^ height a g, by computable [computable_height a],
      fun g => by simp [sound], fun g u hu e => ?_⟩
    have level : height a g = height a u := map_eq_of_residue_eq (heightHom a) zero e
    have marked : mark a u ∈ span (window a b ν \ {(b, 0)}) := by
      refine span_mono ?_ (mark_mem_span a hu)
      exact fun p hp => ⟨⟨hp.2, fun e => (hp.1 e).elim⟩, fun e => hp.1 (congrArg Prod.fst e)⟩
    dsimp only
    rw [complete _ _ ⟨_, marked, unmark_mark a u⟩ (by simp [e, level]), level, inv_mul_cancel_right]

end TwoRelators.Magnus
