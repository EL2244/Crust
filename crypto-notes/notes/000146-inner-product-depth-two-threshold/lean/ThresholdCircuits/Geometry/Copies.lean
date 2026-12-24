import ThresholdCircuits.Geometry.Game
import ThresholdCircuits.Reductions.Loads

/-!
# A game with copies of a network

Fix a load `y` in the plane, with terminals `P`. The other nodes of a copy of `y` can be put anywhere, and we may wait
before we decide where. So a position consists of a number of copies that have not yet been drawn, and a load. One
position reduces to a set of others if, in every context, success from all of those implies success from it.
-/

noncomputable section

namespace ThresholdCircuits.Geometry

open Finset

variable (S : System) (P : Finset Plane) (y : Load Plane) {V X : Type}

/-- The load `σ`, with its terminals at `t`, reduces to loads that can be moved onto `P` with length at most `ℓ`. -/
def Collapses (t : Plane → X) (ℓ : ℝ) (σ : Load X) : Prop :=
  S.Reduces σ {β | ∃ π : X → Plane, (∀ p ∈ P, π (t p) = p) ∧ (∀ v, π v ∈ P) ∧ len dist (push π β) ≤ ℓ}

/-- Success: in some larger space, `σ` and `n` copies of `y` together collapse. -/
def Succeeds (t : Plane → V) (ℓ : ℝ) (n : ℕ) (σ : Load V) : Prop :=
  ∃ (X : Type) (ι : V → X) (copy : ℕ → Plane → X), (∀ i, ∀ p ∈ P, copy i p = ι (t p)) ∧
    Collapses S P (fun p => ι (t p)) ℓ (push ι σ + ∑ i ∈ range n, push (copy i) y)

/-- Each wire can make a detour through the images of its ends. -/
theorem detour (f : V → V) (σ : Load V) : ∃ links : Load V, (∀ e ∈ links, e.1 = f e.2) ∧
    S.Reduces σ {push f σ + links} := by
  induction σ using Multiset.induction_on with
  | empty => exact ⟨0, by simp, S.of_mem rfl⟩
  | cons e σ ih =>
    obtain ⟨links, short, red⟩ := ih
    obtain ⟨u, v⟩ := e
    refine ⟨(f u, u) ::ₘ (f v, v) ::ₘ links, by simpa only [Multiset.forall_mem_cons, true_and] using short,
      S.both (S.subdivide u v (f v)) red ?_⟩
    rintro _ rfl _ rfl
    rw [Multiset.insert_eq_cons, Multiset.cons_add, ← Multiset.singleton_add]
    refine S.mono (S.add _ (S.subdivide (f v) u (f u))) ?_
    rintro _ ⟨_, rfl, rfl⟩
    simp only [Set.mem_singleton_iff, push_cons]
    simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]
    abel

variable {S P y} {t : Plane → V} {ℓ : ℝ} {n : ℕ} {σ : Load V}

/-- Points that have been merged can be kept apart until the end, when the links between them shrink to nothing. -/
theorem Collapses.of_surjective {q : V → X} (onto : q.Surjective) (h : Collapses S P (fun p => q (t p)) ℓ (push q σ)) :
    Collapses S P t ℓ σ := by
  choose e he using onto
  obtain ⟨links, short, red⟩ := detour S (fun v => e (q v)) σ
  refine S.trans red ?_
  rintro _ rfl
  rw [← push_push]
  refine S.mono (S.add links (S.push (B' := push e '' _) e h fun β hβ => ⟨e, fun _ _ => ⟨rfl, rfl⟩, β, hβ, rfl⟩)) ?_
  rintro _ ⟨_, ⟨β, ⟨π, fixes, into, le⟩, rfl⟩, rfl⟩
  refine ⟨fun v => π (q v), fixes, fun _ => into _, ?_⟩
  have := len_le_len (ρ := fun u v => dist (π (q u)) (π (q v))) (ρ' := fun _ _ => 0) (y := links) fun l hl => by
    simp [short l hl, he]
  simp only [len_push, len_add, he, len_const] at le this ⊢
  linarith

namespace Succeeds

theorem of_push {t' : Plane → X} (π : V → X) (agree : ∀ p ∈ P, π (t p) = t' p) (h : Succeeds S P y t' ℓ n (push π σ)) :
    Succeeds S P y t ℓ n σ := by
  obtain ⟨Y, ι, copy, glued, h⟩ := h
  rw [push_push] at h
  exact ⟨Y, fun v => ι (π v), copy, fun i p hp => by simp only [glued i p hp, agree p hp],
    S.mono h fun β ⟨π', fixes, rest⟩ => ⟨π', fun p hp => by simpa only [agree p hp] using fixes p hp, rest⟩⟩

theorem draw (f : Plane → V) (agree : ∀ p ∈ P, f p = t p) (h : Succeeds S P y t ℓ n (push f y + σ)) :
    Succeeds S P y t ℓ (n + 1) σ := by
  obtain ⟨Y, ι, copy, glued, h⟩ := h
  refine ⟨Y, ι, fun | 0 => fun p => ι (f p) | i + 1 => copy i,
    fun | 0 => fun p hp => congrArg ι (agree p hp) | i + 1 => glued i, ?_⟩
  rw [push_add, push_push, add_assoc, add_comm, add_assoc] at h
  rwa [sum_range_succ']

/-- The spaces for the different outcomes are combined in their product. -/
theorem of_reduces {B : Set (Load V)} (red : S.Reduces σ B) (h : ∀ β ∈ B, Succeeds S P y t ℓ n β) :
    Succeeds S P y t ℓ n σ := by
  classical
  choose Y ι copy glued h using fun β : B => h β β.2
  refine ⟨∀ β, Y β, fun v β => ι β v, fun i p β => copy β i p, fun i p hp => funext fun β => glued β i p hp,
    S.trans (S.add _
      (S.push (B' := push (fun v β => ι β v) '' B) _ red fun β hβ => ⟨_, fun _ _ => ⟨rfl, rfl⟩, β, hβ, rfl⟩)) ?_⟩
  rintro _ ⟨_, ⟨β, hβ, rfl⟩, rfl⟩
  refine Collapses.of_surjective (q := fun x : ∀ β, Y β => x ⟨β, hβ⟩)
    (fun x => ⟨Function.update (fun β => ι β (t 0)) _ x, Function.update_self ..⟩) ?_
  simpa only [push_add, push_sum, push_push] using h ⟨β, hβ⟩

end Succeeds

variable (S P y)

/-- The game whose positions are a number of undrawn copies and a load. -/
def copiesGame : Game (ℕ × Load Plane) where
  Reduces x B := ∃ B' ⊆ B, B'.Finite ∧ ∀ (V : Type) (t : Plane → V) (ℓ : ℝ) (m : ℕ) (τ : Load V),
    (∀ b ∈ B', Succeeds S P y t ℓ (b.1 + m) (push t b.2 + τ)) → Succeeds S P y t ℓ (x.1 + m) (push t x.2 + τ)
  finite := fun ⟨B', sub, fin, h⟩ => ⟨B', sub, fin, B', subset_rfl, fin, h⟩
  pad {x B} x' mem := ⟨{x + x'}, Set.singleton_subset_iff.2 mem, Set.finite_singleton _, fun V t ℓ m τ h => by
    obtain ⟨X, ι, copy, glued, h⟩ := h _ rfl
    refine ⟨X, ι, copy, glued, S.trans (S.pad ?_ (Set.mem_singleton _)) (by rintro _ rfl; exact h)⟩
    exact add_le_add (push_mono (add_le_add (push_mono (Multiset.le_add_right ..)) le_rfl))
      (sum_le_sum_of_subset (range_mono (by simp)))⟩
  add x' := fun ⟨B', sub, fin, h⟩ => ⟨_, Set.image_mono sub, fin.image _, fun V t ℓ m τ all => by
    simp only [Set.forall_mem_image, Prod.fst_add, Prod.snd_add, push_add, add_assoc] at all ⊢
    exact h V t ℓ _ _ all⟩
  trans := fun ⟨B', sub, fin, h⟩ next => by
    choose C below finite hC using fun b : B' => next b (sub b.2)
    have := fin.to_subtype
    exact ⟨⋃ b, C b, Set.iUnion_subset below, Set.finite_iUnion finite, fun V t ℓ m τ all =>
      h V t ℓ m τ fun b hb => hC ⟨b, hb⟩ V t ℓ m τ fun c hc => all c (Set.mem_iUnion.2 ⟨_, hc⟩)⟩

variable {S P y}

/-- A reduction of the wires is a move. -/
theorem copiesGame_wires {σ : Load Plane} {B} (red : S.Reduces σ B) :
    (copiesGame S P y).Reduces (0, σ) ((0, ·) '' B) := by
  obtain ⟨B', sub, fin, red⟩ := S.finite red
  refine ⟨_, Set.image_mono sub, fin.image _, fun V t ℓ m τ all =>
    .of_reduces (S.add τ (S.push (B' := push t '' B') t red fun β hβ => ⟨t, fun _ _ => ⟨rfl, rfl⟩, β, hβ, rfl⟩)) ?_⟩
  rintro _ ⟨_, ⟨β, hβ, rfl⟩, rfl⟩
  exact all _ ⟨β, hβ, rfl⟩

/-- Drawing a copy is a move. -/
theorem copiesGame_draw (f : Plane → Plane) (fixes : ∀ p ∈ P, f p = p) :
    (copiesGame S P y).Reduces (1, 0) {(0, push f y)} :=
  ⟨_, subset_rfl, Set.finite_singleton _, fun V t ℓ m τ all => by
    rw [add_comm _ m]
    exact .draw (fun p => t (f p)) (fun p hp => congrArg t (fixes p hp)) (by simpa using all _ rfl)⟩

/-- A point that is not in use can be moved after the outcome is known. -/
theorem copiesGame_retract [DecidableEq Plane] {x : ℕ × Load Plane} {B C} {new : Plane} (inner : new ∉ P)
    (unused : ∀ e ∈ x.2, e.1 ≠ new ∧ e.2 ≠ new) (red : (copiesGame S P y).Reduces x B)
    (moved : ∀ b ∈ B, ∃ z, (b.1, push (fun p => if p = new then z else p) b.2) ∈ C) :
    (copiesGame S P y).Reduces x C := by
  choose! z hz using moved
  obtain ⟨B', sub, fin, h⟩ := red
  refine ⟨(fun b => (b.1, push (fun p => if p = new then z b else p) b.2)) '' B', by
    rintro _ ⟨b, hb, rfl⟩; exact hz b (sub hb),
    fin.image _, fun V t ℓ m τ all => ?_⟩
  have terminal (p) (hp : p ∈ P) : p ≠ new := ne_of_mem_of_not_mem hp inner
  refine .of_push (t' := fun p => if p = new then none else some (t p)) some (fun p hp => by simp [terminal p hp]) ?_
  rw [push_add, push_push, push_congr (π' := fun p => if p = new then none else some (t p)) fun e he => by
    simp [unused e he]]
  refine h _ _ ℓ m _ fun b hb => .of_push (t' := t) (·.getD (t (z b))) (fun p hp => by simp [terminal p hp]) ?_
  have same (p : Plane) : (if p = new then none else some (t p)).getD (t (z b)) = t (if p = new then z b else p) := by
    split_ifs <;> rfl
  simpa only [push_add, push_push, same, Option.getD_some, push_id'] using all _ ⟨b, hb, rfl⟩

end ThresholdCircuits.Geometry
