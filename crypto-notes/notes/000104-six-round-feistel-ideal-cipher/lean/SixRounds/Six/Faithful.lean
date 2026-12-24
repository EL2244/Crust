import SixRounds.Six.Sound
import SixRounds.Six.Configuration

/-!
# Tables whose variables are truly free

A table is *faithful* if its variables stand for values that can be perturbed independently. Barring a coincidence, two of its
formal sums are then equal as soon as their true values are. So the rules and the checks that the simulator applies to the formal
table see everything that holds of the true one.
-/

noncomputable section
namespace SixRounds.Six
open Cryptography Complexity

namespace Scene
variable {K W : Type} [AddCommGroup W] [Module F2 W] {M : ℕ} (R : Scene K W M) (shift : (Point K W → F2) → W → F2)

/-- The invariant holds before the attempt, and there is no coincidence among the used points and those of the attempt. -/
structure Generic : Prop extends Invariant R.F R.T R.C, Tracks R.F R.T R.C (used R.F R.T R.C ∪ R.points R.final) shift where
  input : ∀ {u}, u ∈ R.final → ∀ δ, Perturbs R.F R.T R.C δ →
    u.1.input.2 ⬝ᵥ R.motion δ = shift δ (u.1.input.eval R.truth)

/-- Each variable of the table can be changed without changing the earlier ones. -/
structure Faithful (T : Table K (Formal W M)) : Prop extends R.Sound T where
  table_subset : R.T ⊆ R.points T
  free : ∀ v, Drawn T v → ∃ δ, Perturbs R.F R.T R.C δ ∧ R.motion δ v = 1 ∧ ∀ v' : Fin M, v'.val < v.val → R.motion δ v' = 0
  separated : Separated R.F (R.points T) R.C

/-- The checks of the attempt find no further chain: neither those of the first kind, nor those of the second kind at the chains
that have been queried. -/
def AllFound [DecidableEq K] [DecidableEq W] (found : List (Equation K W)) : Prop :=
  ∀ t ∈ checks R.final, t.2 = none ∨ t.1 ∈ R.C ∧ t.2 = some (t.1.word R.F 6) → ∃ e ∈ found, e.1 = t.1

variable {R shift} {T : Table K (Formal W M)} {f g : Formal W M} {w w' : W} {m m' : (Point K W → F2) → F2}
  {δ : Point K W → F2} {c : Side K W} {found : List (Equation K W)}

namespace Sound
variable (h : R.Sound T)
include h

theorem means {v : Fin M} {u} (hu : T[v.val]? = some u) :
    meaning R.final v = .call u.1.1 u.1.2.1 (u.1.input.expr (meaning R.final)) :=
  meaning_eq (getElem?_of_prefix h.pre hu) fun v n => (h.input hu v n).2

theorem motion_eq {v : Fin M} (lt : v.val < T.length) : R.motion δ v = δ (R.site T[v.val].1) := by
  rw [motion, h.means (List.getElem?_eq_getElem lt), Expr.change, Formal.val_expr]; rfl

theorem motion_eq_zero (hδ : Perturbs R.F (R.points T) R.C δ) {v : Fin M} (lt : v.val < T.length) : R.motion δ v = 0 :=
  (h.motion_eq lt).trans (hδ.table ⟨_, List.getElem_mem lt, rfl⟩)

theorem stands_shift (gen : R.Generic shift) {u} (hu : u ∈ T) :
    R.Stands T u.1.input (R.site u.1).input fun δ => shift δ (R.site u.1).input :=
  ⟨h.drawn_input hu, rfl, gen.input (h.pre.subset hu)⟩

theorem mem_all {p} (hp : p ∈ R.points T) : p ∈ used R.F R.T R.C ∪ R.points R.final := .inr (points_mono h.pre hp)

variable [DecidableEq K]

theorem row_final {d k j u} (hu : u ∈ row T d k j) : u ∈ row R.final d k j := mem_row.2 (h.pre.subset (mem_row.1 hu))

/-- The entry that stands for a given point. -/
theorem lift (gen : R.Generic shift) {d k j x} (hp : (nthRound d j, k, x) ∈ R.points T) : ∃ u ∈ row T d k j,
    (R.Stands T u.1 x fun δ => shift δ x) ∧ R.Stands T u.2 (R.F (nthRound d j, k, x)) fun δ => δ (nthRound d j, k, x) := by
  obtain ⟨⟨⟨i, k', f⟩, y⟩, hu, e⟩ := hp
  cases e
  exact ⟨(f, y), mem_row.2 hu, h.stands_shift gen hu, h.output hu⟩

end Sound

namespace Faithful
variable (h : R.Faithful T)
include h

/-- A formal sum that no perturbation changes is a word. -/
theorem concrete (hf : R.Stands T f w m) (zero : ∀ δ, Perturbs R.F R.T R.C δ → m δ = 0) : f = .const w := by
  have : f.2 = 0 := funext fun v₀ => by_contra fun n => by
    obtain ⟨v, hv, last⟩ := Finset.exists_max_image (Finset.univ.filter fun v => f.2 v ≠ 0) Fin.val ⟨v₀, by simpa using n⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv last
    obtain ⟨δ, hδ, one, earlier⟩ := h.free v (hf.drawn v hv)
    have := (hf.change δ hδ).trans (zero δ hδ)
    rw [dotProduct, Finset.sum_eq_single v (fun v' _ ne => ?_) (by simp), one, mul_one] at this
    · exact hv this
    by_cases e : f.2 v' = 0
    · rw [e, zero_mul]
    · rw [earlier v' ((last v' e).lt_of_ne fun e => ne (Fin.ext e)), mul_zero]
  exact Prod.ext ((Formal.eval_concrete _ this).symm.trans hf.value) this

/-- Two formal sums are equal if they stand for the same word and change in the same way. -/
theorem unique (hf : R.Stands T f w m) (hg : R.Stands T g w' m') (hw : w = w')
    (hm : ∀ δ, Perturbs R.F R.T R.C δ → m δ = m' δ) : f = g :=
  xor_eq_zero.1 ((h.concrete (hf.add hg) fun δ hδ => xor_eq_zero.2 (hm δ hδ)).trans (by rw [xor_eq_zero.2 hw]; rfl))

variable (gen : R.Generic shift)
include gen

/-- Distinct formal points stand for distinct points. -/
theorem site_injective {u u'} (hu : u ∈ T) (hu' : u' ∈ R.final) (drawn : ∀ v, u'.1.input.2 v ≠ 0 → Drawn T v)
    (e : R.site u.1 = R.site u'.1) : u.1 = u'.1 :=
  Prod.ext (congrArg (·.1) e) <| Prod.ext (congrArg (·.2.1) e) <|
    h.unique (h.stands_shift gen hu) ⟨drawn, rfl, gen.input hu'⟩ (congrArg (·.2.2) e) fun δ _ => congrArg (shift δ ·.2.2) e

theorem nodup_sites : ((T.map (·.1)).map R.site).Nodup := h.nodup.map_on fun p hp q hq => by
  obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hp
  obtain ⟨u', hu', rfl⟩ := List.mem_map.1 hq
  exact h.site_injective gen hu (h.pre.subset hu') (h.drawn_input hu')

/-- Three entries that stand for consecutive points of a chain are consecutive as formal entries. -/
theorem consecutive {j : ℕ} {x y z} (h₁ : c.point R.F j ∈ R.points T) (h₂ : c.point R.F (j + 1) ∈ R.points T)
    (h₃ : c.point R.F (j + 2) ∈ R.points T) (hx : R.Stands T x (c.word R.F j) fun δ => shift δ (c.word R.F j))
    (hy : R.Stands T y (R.F (c.point R.F (j + 1))) fun δ => δ (c.point R.F (j + 1)))
    (hz : R.Stands T z (c.word R.F (j + 2)) fun δ => shift δ (c.word R.F (j + 2))) : x + y = z :=
  h.unique (hx.add hy) hz rfl fun δ hδ => by
    rw [gen.two hδ (h.mem_all h₂) (h.mem_all h₁) (h.mem_all h₃) (c.output_eq R.F j)]
    exact add_add_cancel_left _ _

variable [DecidableEq K] [DecidableEq W]

/-- A table with no room left stands for all of `S`. -/
theorem points_eq_of_full (small : R.S.card ≤ M) (full : M ≤ T.length) : R.points T = R.S := by
  have mem (p) : p ∈ ((T.map (·.1)).map R.site).toFinset ↔ p ∈ R.points T := by
    rw [List.mem_toFinset, List.map_map, List.mem_map]; rfl
  have := Finset.eq_of_subset_of_card_le (s := ((T.map (·.1)).map R.site).toFinset) (t := R.S)
    (fun p hp => by obtain ⟨u, hu, rfl⟩ := (mem p).1 hp; exact h.mem hu)
    (by rw [List.toFinset_card_of_nodup (h.nodup_sites gen)]; simpa using small.trans full)
  exact Set.ext fun p => by rw [← mem, this]; rfl

/-- An entry may be added at a point that is interior to no queried chain, with a new variable if its value is still free. -/
protected theorem put (small : R.S.card ≤ M) {p y} (pre : put T p y <+: R.final) (drawn : ∀ v, p.input.2 v ≠ 0 → Drawn T v)
    (mem : R.site p ∈ R.S) (adapted : ∀ a, y = some a → R.Stands T a (R.F (R.site p)) fun δ => δ (R.site p))
    (outside : Defined R.final p → ∀ c ∈ R.C, ∀ j, Interior R.F (R.points T) c j → c.point R.F j ≠ R.site p)
    (free : y = none → R.site p ∉ R.points T → ∃ δ, Perturbs R.F (R.points T) R.C δ ∧ δ (R.site p) = 1) :
    R.Faithful (put T p y) ∧ R.points (put T p y) = insert (R.site p) (R.points T) := by
  have sound := h.toSound.put pre drawn mem adapted
  unfold put at sound ⊢
  split_ifs at sound ⊢ with full
  · refine ⟨h, (Set.insert_eq_of_mem ?_).symm⟩
    rcases full with ⟨u, hu, rfl⟩ | full
    exacts [⟨u, hu, rfl⟩, h.points_eq_of_full gen small full ▸ mem]
  have last : (p, y.getD (.var T.length)) ∈ R.final := sound.pre.subset (by simp)
  have points : R.points (T ++ [(p, y.getD (.var T.length))]) = insert (R.site p) (R.points T) := Set.ext fun q => by
    simp only [points, Set.mem_insert_iff, Set.mem_ofPred_eq, List.mem_append, List.mem_singleton]
    grind
  refine ⟨⟨sound, points ▸ fun _ m => .inr (h.table_subset m), ?_, points ▸ h.separated.insert (outside ⟨_, last, rfl⟩)⟩, points⟩
  rintro v ⟨q, hq⟩
  by_cases lt : v.val < T.length
  · exact h.free v ⟨q, by rwa [List.getElem?_append_left lt] at hq⟩
  have hv : v.val = T.length := by have := (List.getElem?_eq_some_iff.1 hq).1; simp at this; omega
  obtain ⟨rfl, hy⟩ : p = q ∧ y.getD (.var T.length) = .var T.length := by simpa [hv] using hq
  obtain ⟨δ, hδ, one⟩ := free (Option.eq_none_iff_forall_ne_some.2 fun a ha =>
      lt ((adapted a ha).drawn v (by rw [ha, Option.getD_some] at hy; simp [hy, Formal.var, hv])).lt)
    fun ⟨u, hu, e⟩ => full (.inl ⟨u, hu, h.site_injective gen hu last drawn e⟩)
  refine ⟨δ, hδ.anti h.table_subset fun _ => id, ?_, fun v' lt => h.motion_eq_zero hδ (hv ▸ lt)⟩
  rwa [motion, sound.means hq, Expr.change, Formal.val_expr]

/-- A chain with three points in the table and a known first side is found by a check of the first kind. -/
theorem first_check (h₁ : c.point R.F 1 ∈ R.points T) (h₂ : c.point R.F 2 ∈ R.points T) (h₃ : c.point R.F 3 ∈ R.points T)
    (known : ∀ δ, Perturbs R.F R.T R.C δ → shift δ (c.word R.F 2) + δ (c.point R.F 1) = 0 ∧ shift δ (c.word R.F 1) = 0) :
    (c, none) ∈ checks R.final := by
  obtain ⟨u₁, m₁, i₁, o₁⟩ := h.lift gen h₁
  obtain ⟨u₂, m₂, i₂, o₂⟩ := h.lift gen h₂
  obtain ⟨u₃, m₃, i₃, -⟩ := h.lift gen h₃
  have outer := h.concrete (i₂.add o₁) fun δ hδ => (known δ hδ).1
  have inner := h.concrete i₁ fun δ hδ => (known δ hδ).2
  simp only [checks, List.mem_flatMap, List.mem_append, List.mem_ite_nil_right, List.mem_singleton]
  refine ⟨_, mem_frames (h.row_final m₁), u₁, h.row_final m₁, u₂, h.row_final m₂,
    .inl ⟨u₃, h.row_final m₃, ⟨h.consecutive gen h₁ h₂ h₃ i₁ o₂ i₃, outer ▸ rfl, inner ▸ rfl⟩, ?_⟩⟩
  rw [outer, inner]
  simp [Formal.const, Side.word, add_assoc, ZModModule.add_self]

/-- If the checks find nothing new, then every queried chain that they could find is complete. Compare Lemma 13.11. -/
theorem checked (all : R.AllFound found) (done : ∀ e ∈ found, e.1.LiesIn R.F (R.points T)) : Checked R.F (R.points T) R.C := by
  constructor
  · intro c hc h₁ h₂ h₃
    obtain ⟨e, he, rfl⟩ := all _ (h.first_check gen h₁ h₂ h₃ fun δ hδ => by
      simp [gen.chain hδ hc, Side.drift, ZModModule.add_self]) (.inl rfl)
    exact done e he
  intro c x₂ x₆ hc h₁ h₆ h₂ h₆' relation
  obtain ⟨u₁, m₁, i₁, o₁⟩ := h.lift gen h₁
  obtain ⟨u₂, m₂, i₂, -⟩ := h.lift gen h₂
  obtain ⟨u₆, m₆, i₆, -⟩ := h.lift gen h₆
  obtain ⟨u₆', m₆', i₆', -⟩ := h.lift gen h₆'
  have outer : u₆.1 + u₆'.1 + u₂.1 + u₁.2 = .const (c.word R.F 0) := by
    refine h.unique (((i₆.add i₆').add i₂).add o₁) (stands_const _) ?_ fun δ hδ => ?_
    · show _ + R.F (c.point R.F 1) = _
      xor [relation, c.word_step R.F 0]
    · have : shift δ (c.word R.F 2) + shift δ (c.word R.F 6) = shift δ x₂ + shift δ x₆ :=
        (gen.freiman hδ).add_eq_add (input_mem_words (gen.used_subset (point_mem_used hc 2))) (input_mem_words (h.mem_all h₆))
          (input_mem_words (h.mem_all h₂)) (input_mem_words (h.mem_all h₆')) relation
      have second : shift δ (c.word R.F 2) = 0 + δ (c.point R.F 1) := gen.chain hδ hc 2 (by omega)
      show _ + δ (c.point R.F 1) = 0
      xor [this, second]
  have inner := h.concrete i₁ fun δ hδ => gen.chain hδ hc 1 (by omega)
  have target := h.concrete i₆ fun δ hδ => (gen.chain hδ hc 6 (by omega)).trans (hδ.drift_rev hc (i := 1) rfl).symm
  suffices (c, some (c.word R.F 6)) ∈ checks R.final by
    obtain ⟨e, he, rfl⟩ := all _ this (.inr ⟨hc, rfl⟩)
    exact done e he
  simp only [checks, List.mem_flatMap, List.mem_append, List.mem_ite_nil_right, List.mem_singleton]
  refine ⟨_, mem_frames (h.row_final m₁), u₁, h.row_final m₁, u₂, h.row_final m₂,
    .inr ⟨u₆, h.row_final m₆, u₆', h.row_final m₆', ?_⟩⟩
  rw [outer, inner, target]
  exact ⟨⟨rfl, rfl, rfl⟩, rfl⟩

/-- If the formal table requires nothing, then the true one is closed. -/
theorem closed (done : ∀ p ∈ required T, Defined T p) : Closed R.F (R.points T) := by
  have conclude {i k f x m} (hf : R.Stands T f x m) (req : (i, k, f) ∈ required T) : (i, k, x) ∈ R.points T := by
    obtain ⟨u, hu, e⟩ := done _ req
    exact ⟨u, hu, e ▸ hf.value ▸ rfl⟩
  simp only [required, List.mem_flatMap, List.mem_append, List.mem_ite_nil_right, List.mem_singleton] at conclude
  constructor
  · intro c j hj h₁ h₂ h₃
    obtain ⟨u₁, m₁, i₁, -⟩ := h.lift gen h₁
    obtain ⟨u₂, m₂, i₂, o₂⟩ := h.lift gen h₂
    obtain ⟨u₃, m₃, i₃, o₃⟩ := h.lift gen h₃
    exact conclude (i₂.add o₃) ⟨_, mem_frames m₁,
      .inl ⟨j, List.mem_range.2 hj, u₁, m₁, u₂, m₂, u₃, m₃, h.consecutive gen h₁ h₂ h₃ i₁ o₂ i₃, rfl⟩⟩
  intro c c' e h₁ h₂ h₄ h₅
  obtain ⟨u₁, m₁, i₁, -⟩ := h.lift gen h₁
  obtain ⟨u₂, m₂, -, o₂⟩ := h.lift gen h₂
  obtain ⟨u₄, m₄, -, o₄⟩ := h.lift gen h₄
  obtain ⟨u₅, m₅, i₅, -⟩ := h.lift gen h₅
  rw [← Side.forward_eq e, ← Side.key_eq e] at m₄ m₅
  have meet : c.word R.F 1 + R.F (c.point R.F 2) = c'.word R.F 5 + R.F (c'.point R.F 4) := by
    xor [c.word_step R.F 1, c'.word_step R.F 3, Side.word_eq e]
  refine conclude (i₁.add o₂) ⟨_, mem_frames m₁,
    .inr ⟨u₁, m₁, u₂, m₂, u₄, m₄, u₅, m₅, h.unique (i₁.add o₂) (i₅.add o₄) meet fun δ hδ => ?_, rfl⟩⟩
  have := (gen.freiman hδ).add_eq_add (input_mem_words (h.mem_all h₁)) (output_mem_words (h.mem_all h₂))
    (input_mem_words (h.mem_all h₅)) (output_mem_words (h.mem_all h₄)) meet
  rwa [gen.output hδ (h.mem_all h₂), gen.output hδ (h.mem_all h₄)] at this

end Faithful
end Scene

end SixRounds.Six
