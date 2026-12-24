import Vrf.Hash.KeyGen.Proof.Lazy
/-! # Programs with the table of their own calls, and real against simulated runs -/
noncomputable section
namespace Vrf.Hash.KeyGen
open Classical Common Vrf.Bounds Function
open scoped ENNReal
variable {P α β D : Type} {Y : P → Type} {ν : (x : P) → PMF (Y x)} {T T' L V W : Table P Y} {p : Prog P Y α} {a : α}

def from' (p : Prog P Y α) (L : Table P Y) : Prog P Y (α × Table P Y) :=
  p.serve (fun x T => (fun y => (y, update T x (some y))) <$> call x) L
theorem from_ask (x : P) (k : Y x → Prog P Y α) : from' (.ask x k) L = .ask x fun y => from' (k y) (update L x (some y)) := rfl
theorem reach_from (h : Reach (from' p L) T (a, V) T') :
    Reach p T a T' ∧ dom T' ⊆ dom T ∪ dom V ∧ dom L ⊆ dom V ∧ (Le L T → Le V T' ∧ Reach (from' p L) L (a, V) V) := by
  induction p generalizing T L with
  | ret b => obtain ⟨e, rfl⟩ := h; cases e; exact ⟨⟨rfl, rfl⟩, Set.subset_union_left, le_rfl, fun h => ⟨h, rfl, rfl⟩⟩
  | draw μ k ih =>
    obtain ⟨b, hb, h⟩ := h; obtain ⟨h1, h2, h3, h4⟩ := ih b h
    exact ⟨⟨b, hb, h1⟩, h2, h3, fun l => ⟨(h4 l).1, b, hb, (h4 l).2⟩⟩
  | ask x k ih =>
    obtain ⟨b, hb, h⟩ := h; obtain ⟨h1, h2, h3, h4⟩ := ih b h
    rw [dom_update] at h2 h3
    refine ⟨⟨b, hb, h1⟩, fun z hz => ?_, (Set.subset_insert ..).trans h3, fun l => ⟨(h4 (l.update x b)).1, b, ?_, (h4 (l.update x b)).2⟩⟩
    · rcases h2 hz with (rfl | c) | c
      exacts [.inr (h3 (Set.mem_insert ..)), .inl c, .inr c]
    · cases c : L x with
      | none => exact .inl rfl
      | some u => have := l _ _ c; rcases hb with hb | hb <;> simp_all
theorem le_none (T : Table P Y) : Le (fun _ => none) T := fun _ _ h => nomatch h
theorem Reach.of_noted (h : Reach (noted p) T (a, V) T') : Reach p T a T' := (reach_from h).1
theorem Reach.noted_dom (h : Reach (noted p) T (a, V) T') : dom T' ⊆ dom T ∪ dom V := (reach_from h).2.1
theorem Reach.noted_le (h : Reach (noted p) T (a, V) T') : Le V T' := ((reach_from h).2.2.2 (le_none _)).1
theorem Reach.noted_self (h : Reach (noted p) T (a, V) T') : Reach (noted p) (fun _ => none) (a, V) V :=
  ((reach_from h).2.2.2 (le_none _)).2
theorem ex_from (F : α → Table P Y → ℝ≥0∞) : ex ν (from' p L) T (fun r U => F r.1 U) = ex ν p T F := by
  induction p generalizing T L with
  | ret a => rfl
  | draw μ k ih => exact congrArg (mean μ) (funext fun b => ih b)
  | ask x k ih =>
    rw [from_ask]
    cases e : T x with
    | none => simp only [ex_none e, ih]
    | some v => simp only [ex_some e, ih]
theorem ex_noted (F : α → Table P Y → ℝ≥0∞) : ex ν (noted p) T (fun r U => F r.1 U) = ex ν p T F := ex_from F
theorem Asks.noted {n : ℕ} (h : Asks p n) : Asks (noted p) n := by
  have := Prog.Calls.serve (h := fun x T => (fun y => (y, update T x (some y))) <$> call x) (k := 1) (o' := fun _ => true)
    (fun x _ => (Prog.Calls.call_one x).map) h fun _ => none
  rwa [one_mul] at this
theorem Asks.helped {n : ℕ} (h : Asks p n) (T : Table P Y) : Asks (helped T p) n := by
  have := Prog.Calls.via (g := fun x => (T x).elim (call x) pure) (k := 1) (o' := fun _ => true) (fun x => by
    cases T x
    exacts [Prog.Calls.call_one x, trivial]) h
  rwa [one_mul] at this
theorem helped_some {x : P} {k : Y x → Prog P Y α} {v} (h : T x = some v) : helped T (.ask x k) = helped T (k v) := by
  simp only [helped, Prog.via, h]; rfl
theorem helped_none {x : P} {k : Y x → Prog P Y α} (h : T x = none) : helped T (.ask x k) = .ask x fun y => helped T (k y) := by
  simp only [helped, Prog.via, h]; rfl

/-- A real run is a simulated one until it asks a hidden point. -/
theorem real_le_sim (C : Table P Y) (Z : Set P) {f : α → ℝ≥0∞} (hf : ∀ a, f a ≤ 1) (hW : Le W T) (hZ : dom T \ dom W ⊆ Z) :
    ex ν (from' (helped C p) L) T (fun r _ => f r.1) ≤ ex ν p (C.union W) (fun a _ => f a) +
      ex ν (from' (helped C p) L) T fun r _ => ind (∃ z ∈ Z, z ∈ dom r.2) := by
  induction p generalizing T W L with
  | ret a => exact le_self_add
  | draw μ k ih => exact (mean_mono μ fun b _ => ih b hW hZ).trans (mean_add ..).le
  | ask x k ih =>
    cases c : C x with
    | some v => rw [helped_some c, ex_some (v := v) (by simp [Table.union, c])]; exact ih v hW hZ
    | none =>
      rw [helped_none c, from_ask]
      cases d : W x with
      | some v =>
        rw [ex_some (hW _ _ d), ex_some (hW _ _ d), ex_some (v := v) (by simp [Table.union, c, d])]; exact ih v hW hZ
      | none =>
        cases e : T x with
        | some v =>
          rw [ex_some e, ex_some e]
          refine le_add_left (ex_mono fun r U h => (hf _).trans (ind_pos ⟨x, hZ ⟨by simp [dom, e], by simp [dom, d]⟩, ?_⟩).ge)
          exact (reach_from h).2.2.1 (by simp [dom])
        | none =>
          rw [ex_none e, ex_none e, ex_none (by simp [Table.union, c, d]), ← mean_add]
          refine mean_mono _ fun v _ => ?_
          have : update (C.union W) x (some v) = C.union (update W x (some v)) := by
            funext z; by_cases h : z = x
            · subst h; simp [Table.union, c]
            · simp [Table.union, h]
          rw [this]
          refine ih v (hW.update x v) (le_trans ?_ hZ)
          rw [dom_update, dom_update]; intro z; simp; tauto
end Vrf.Hash.KeyGen
