import Vrf.Vole.Quantum.Proof.Views
import Vrf.Vole.Sound.Lawful
/-! # The transcript of the verifier's run -/
noncomputable section
namespace Vrf.Vole
open Classical Common Qrom Select Vole.Count Function
variable {S : Shape} {R : Rel S.K S.Wit S.Pad}

namespace Chain
variable {Z Salt F : Type} {V : Z → Type} {C : Chain R V Salt F} {g u : Table V} {s : R.St} {σ : Salt} {f : F} {q : S.Tags} {π : C.Later}
theorem seen_rounds (k r : ℕ) (e : r + k = R.more) (a : Fin k → List R.Ch → R.Msg) (ha : ∀ j l, a j l = π.msgs ⟨r + j, by omega⟩)
    (h : Seen g u (C.rounds k a (C.stage g s σ f q π r).1 (C.stage g s σ f q π r).2)) (i) (hi : r ≤ i) (hi' : i < R.more) :
    Seen g u (C.ask (R.more - 1 - i) (C.stage g s σ f q π i).1) ∧
      Seen g u (C.next (R.more - 1 - i) (C.stage g s σ f q π i).1 (π.msgs ⟨i, hi'⟩)) := by
  induction k generalizing r with
  | zero => omega
  | succ k ih =>
    simp only [rounds, seen_bind, ha, Fin.val_zero, Nat.add_zero] at h
    rcases hi.eq_or_lt with rfl | l
    · rw [show R.more - 1 - r = k by omega]; exact ⟨h.1, h.2.1⟩
    · refine ih (r + 1) (by omega) (fun j => a j.succ) (fun j l => by rw [ha]; congr 2; simp; omega) ?_ l
      rw [stage_succ (h := by omega), show R.more - 1 - r = k by omega]
      simpa only [ha, Fin.val_zero, Nat.add_zero] using h.2.2
/-- The calls of a run. -/
structure Saw (C : Chain R V Salt F) (g u : Table V) (s : R.St) (σ : Salt) (f : F) (q : S.Tags) (π : C.Later) : Prop where
  first : Seen g u (C.first s σ f π.m0)
  one : Seen g u (C.one (C.h₁ g s σ f π))
  second : Seen g u (C.second (C.h₁ g s σ f π) π.α (C.β g s σ f q π) π.m1)
  round : ∀ i (hi : i < R.more), Seen g u (C.ask (R.more - 1 - i) (C.stage g s σ f q π i).1) ∧
      Seen g u (C.next (R.more - 1 - i) (C.stage g s σ f q π i).1 (π.msgs ⟨i, hi⟩))
  chi : Seen g u (C.chi (C.stage g s σ f q π R.more).1)
  third : Seen g u (C.third (C.stage g s σ f q π R.more).1 π.a (C.a₀ g s σ f q π))
  last : Seen g u (C.last (C.h₃ g s σ f q π) π.ctr)
theorem saw_replay (h : Seen g u (C.replay s σ f q π)) (hl : Seen g u (C.last (C.h₃ g s σ f q π) π.ctr)) : C.Saw g u s σ f q π := by
  have e := C.val_rounds g s σ f q π R.more 0 (by simp) (fun r _ => π.msgs r) (by simp)
  simp only [replay, seen_bind] at h
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  erw [e] at h5
  exact ⟨h1, h2, h3, fun i hi => seen_rounds R.more 0 (by simp) (fun r _ => π.msgs r) (by simp) h4 i (Nat.zero_le _) hi, h5.1, h5.2, hl⟩
theorem saw (h : Seen g u (C.accepts s σ f q π)) : C.Saw g u s σ f q π := by
  simp only [accepts, seen_bind, val_replay] at h
  exact saw_replay h.1 h.2.1
variable (w : C.Saw g u s σ f q π)
include w
theorem Saw.h₁ : C.h₁ u s σ f π = C.h₁ g s σ f π := w.first.val
theorem Saw.c₁ : C.c₁ u s σ f π = C.c₁ g s σ f π := by rw [Chain.c₁, w.h₁]; exact w.one.val
theorem Saw.β : C.β u s σ f q π = C.β g s σ f q π := by rw [Chain.β, w.c₁]; rfl
theorem Saw.stage (r) : C.stage u s σ f q π r = C.stage g s σ f q π r := by
  induction r with
  | zero => rw [Chain.stage, w.h₁, w.β, w.c₁, w.second.val]; rfl
  | succ r ih =>
    by_cases h : r < R.more
    · rw [stage_succ (h := h), stage_succ (h := h), ih, (w.round r h).1.val, (w.round r h).2.val]
    · simp only [Chain.stage, dif_neg h, ih]
theorem Saw.a₀ : C.a₀ u s σ f q π = C.a₀ g s σ f q π := by rw [Chain.a₀, Chain.φ, Chain.χ, w.stage, w.chi.val]; rfl
theorem Saw.h₃ : C.h₃ u s σ f q π = C.h₃ g s σ f q π := by rw [Chain.h₃, w.stage, w.a₀, w.third.val]; rfl
end Chain

variable {X : Space (S := S)} {C : X.Chain R} (d : C.D → X.D)
/-- The challenges are hashes at the names that d gives. -/
structure Asked : Prop where
  one : ∀ h, C.one h = at' (.one (d h))
  ask : ∀ k h, C.ask k h = at' (.ask (Fin.ofNat _ k) (d h))
  counters : C.counters = X.counters
structure Named : Prop extends Asked d where
  chi : ∀ h, C.chi h = at' (.chi (d h))
  last : ∀ h i, C.last h i = lastCall (d h) (i.cast counters)
variable {d} (N : Asked d) (g : Tab R X) (s : R.St) (sent : X.Sent) (σ : X.Salt) (f : S.First) (q : S.Tags) (π : C.Later)
/-- The states of a run. -/
def state : ℕ → C.D
  | 0 => C.h₁ g s σ f π
  | i + 1 => if i ≤ R.more then (C.stage g s σ f q π i).1 else C.h₃ g s σ f q π
def Asked.view : View R X := ⟨s, sent, σ, f, π.m0, π.α, C.β g s σ f q π, π.m1, π.msgs, π.a, C.a₀ g s σ f q π,
  fun i => d (state g s σ f q π i), π.ctr.cast N.counters⟩
theorem state_le {i} (h : i ≤ R.more) : state g s σ f q π (i + 1) = (C.stage g s σ f q π i).1 := if_pos h
theorem state_last : state g s σ f q π (R.more + 2) = C.h₃ g s σ f q π := if_neg (by omega)
theorem Asked.nm_le {i} (h : i ≤ R.more) : (N.view g s sent σ f q π).nm (i + 1) = d (C.stage g s σ f q π i).1 := congrArg d (if_pos h)
theorem Asked.nm_last : (N.view g s sent σ f q π).nm (R.more + 2) = d (C.h₃ g s σ f q π) := congrArg d (if_neg (by omega))
theorem val_at (z : Pt R X) : val g (at' z) = g z := rfl
theorem seen_at {u : Tab R X} {z : Pt R X} : Seen g u (at' z) ↔ u z = g z := seen_call
theorem Asked.list (r) : (N.view g s sent σ f q π).list g r = (C.stage g s σ f q π r).2 := by
  induction r with
  | zero => simp only [View.list, Chain.stage, Chain.c₁, N.one]; rfl
  | succ r ih =>
    by_cases h : r < R.more
    · rw [View.list, dif_pos h, ih, Chain.stage_succ (h := h), N.ask, N.nm_le (h := h.le)]; rfl
    · simp only [View.list, Chain.stage, dif_neg h, ih]
variable {g s σ f q π}
theorem Asked.same {u} (w : C.Saw g u s σ f q π) : N.view u s sent σ f q π = N.view g s sent σ f q π := by
  have this (i) : state u s σ f q π i = state g s σ f q π i := by cases i <;> simp only [state, w.h₁, w.stage, w.h₃]
  simp only [Asked.view, w.β, w.a₀, this]
variable (N : Named d)
theorem Named.valid (acc : val g (C.accepts s σ f q π) = true) : let v := N.view g s sent σ f q π
    (g (.grind (v.nm (R.more + 2)) v.ctr)).val < X.num ∧ g (.delta (v.nm (R.more + 2)) v.ctr) = π.c := by
  have := ((C.val_accepts ..).1 acc).2
  rw [N.last, lastCall, val_bind, val_ite] at this
  intro v
  rw [N.nm_last]
  split_ifs at this with h
  · exact ⟨h, Option.some.inj this⟩
  · cases this
/-- An accepted false statement has a lucky last call. -/
theorem Named.found {ε} {D : R.Doom ε} {P} (inj : Injective S.lift) (gr : R.Graded (S.dm + 1)) (hP : (π.c, q) ∈ P)
    (acc : val g (C.accepts s σ f q π) = true) (no : D.False s π.m0 π.m1) :
    ∃ k ∈ (N.view g s sent σ f q π).names, (N.view g s sent σ f q π).Wins g P D k := by
  have l := (unlucky S R _ _ _ _ C g s σ f q π ε D P inj gr hP ((C.val_accepts ..).1 acc).1).2.2 no
  have e1 : g (.one ((N.view g s sent σ f q π).nm 0)) = C.c₁ g s σ f π := by rw [Chain.c₁, N.one]; rfl
  have eA : (N.view g s sent σ f q π).passed g P = C.passed g s σ f q π P := by rw [View.passed, e1]; rfl
  have eχ : g (.chi ((N.view g s sent σ f q π).nm (R.more + 1))) = C.χ g s σ f q π := by
    rw [Chain.χ, N.chi, N.nm_le (h := le_rfl)]; rfl
  rcases l with l | ⟨r, hr, l⟩ | l | l
  · exact ⟨_, Finset.mem_insert_self .., by rw [View.Wins, e1]; exact l⟩
  · refine ⟨askAt r ((N.view g s sent σ f q π).nm (r + 1)), by
      simp only [View.names, Finset.mem_insert, Finset.mem_image, Finset.mem_range]; exact .inr (.inr (.inr ⟨r, hr, rfl⟩)), ?_⟩
    rw [askAt, View.Wins, View.ofNat_val, eA, N.list, show R.more - 1 - (R.more - 1 - r) = r by omega]
    dsimp only at l
    rw [N.ask] at l
    rw [N.nm_le (h := hr.le)]
    exact ⟨by omega, l⟩
  · exact ⟨_, Finset.mem_insert_of_mem (Finset.mem_insert_self ..), by rw [View.Wins, eA, eχ, N.list]; exact l⟩
  · refine ⟨_, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self ..)), (N.valid sent acc).1, ?_⟩
    rw [eA, eχ, N.list, (N.valid sent acc).2]; exact l
/-- The run reads the cells of its last calls. -/
theorem Named.reads {u} (w : C.Saw g u s σ f q π) (acc : val g (C.accepts s σ f q π) = true) (z : Pt R X)
    (hz : z.cell ∈ (N.view g s sent σ f q π).names) : u z = g z := by
  have v := (N.valid sent acc).1
  have l := w.last
  rw [N.nm_last] at v
  rw [N.last, lastCall, seen_bind, val_at, if_pos (by exact v), seen_map, seen_at, seen_at] at l
  simp only [View.names, Finset.mem_insert, Finset.mem_image, Finset.mem_range, N.nm_last, N.nm_le (h := le_rfl)] at hz
  rcases hz with e | e | e | ⟨r, hr, e⟩
  · obtain rfl : z = _ := by cases z <;> first | exact e | cases e
    exact (seen_at _).1 (N.one _ ▸ w.one)
  · obtain rfl : z = _ := by cases z <;> first | exact e | cases e
    exact (seen_at _).1 (N.chi _ ▸ w.chi)
  · cases z <;> cases e <;> [exact l.1; exact l.2]
  · obtain rfl : _ = z := by cases z <;> first | exact e | cases e
    rw [N.nm_le (h := hr.le)]
    exact (seen_at _).1 (N.ask .. ▸ (w.round r hr).1)
end Vrf.Vole
