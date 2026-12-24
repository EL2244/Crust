import Vrf.Vole.Quantum.Proof.Links
/-! # Tools for adaptive soundness on any trees -/
noncomputable section
namespace Vrf.Vole
open Classical Common Qrom Select Vole.Count Function Fintype
section Any
variable {Z β : Type} {V : Z → Type} {g g' : Table V} {p : Prog Z V β}
theorem seen_logged (h : Seen g g' p) : val g' (logged p) = val g (logged p) := by
  induction p with
  | ret a => rfl
  | draw p k ih => exact ih _ h
  | ask z k ih => obtain ⟨e, h⟩ := seen_ask.1 h; simp only [Qrom.logged, val_ask, val_map, e, ih _ h]
/-- The answers that p reads. -/
def cutTo [∀ z, Nonempty (V z)] (g : Table V) (p : Prog Z V β) : Table V :=
  fun z => if z ∈ (val g (logged p)).2 then g z else Classical.arbitrary _
theorem seen_cutTo [∀ z, Nonempty (V z)] : Seen g (cutTo g p) p := fun _ h => if_pos h
theorem Seen.cutTo [∀ z, Nonempty (V z)] (h : Seen g g' p) : cutTo g' p = cutTo g p := funext fun z => by
  simp only [Vole.cutTo, seen_logged h]; split_ifs with e <;> [exact h z e; rfl]
theorem lawCalls_of_all {o : Z → Bool} {n} (h : p.Calls (fun _ => true) n) : Law.Calls o p n := by
  induction p generalizing n with
  | ret a => trivial
  | draw p k ih => exact fun b _ => ih b (h b)
  | ask z k ih =>
    have : (o z).toNat ≤ 1 := Bool.toNat_le _
    exact ⟨this.trans h.1, fun v => lawCalls_mono (ih v (h.2 v)) (Nat.sub_le_sub_left this _)⟩
theorem lawCalls_of {o : Z → Bool} {n} (h : p.Calls o n) : Law.Calls o p n := by
  induction p generalizing n with
  | ret a => trivial
  | draw p k ih => exact fun b _ => ih b (h b)
  | ask z k ih => exact ⟨h.1, fun v => ih v (h.2 v)⟩
theorem val_free {m : Z → Bool} (h : Law.Calls (fun z => !m z) p 0) (e : ∀ z, m z → g' z = g z) : val g' p = val g p := by
  induction p with
  | ret a => rfl
  | draw p k ih => exact ih _ (h _ p.support_nonempty.some_mem)
  | ask z k ih =>
    have : m z := by have := h.1; cases e : m z <;> simp_all
    rw [val_ask, val_ask, e z this]; exact ih _ (by simpa using h.2 _)
theorem Planted.mark {Y ν m m'} {win : Table V → Y → Prop} {ε ε'} (h : Planted ν m win ε ε') (l : ∀ z, m z → m' z) (fin : {z | m' z}.Finite) :
    Planted ν m' win ε ε' := ⟨fin, fun Ω τ tab put o f mo =>
  let ⟨P, s⟩ := h.2 Ω τ tab put o f fun z hz => mo z (l z hz); ⟨P, s.1, fun w z hz => s.2.1 w z fun k => hz (l z k), s.2.2⟩⟩

variable {S : Shape} {R : Rel S.K S.Wit S.Pad} (O : Ops R Z V) (g) (x : R.St × Proof O)
def Ops.saltOf : O.Salt := val g (O.salt x.1 x.2.sent)
def Ops.firstOf : S.First × S.Tags := (val g (O.recover (O.saltOf g x) x.2)).getD ((fun _ _ => default, 0, 0), 0)
theorem Ops.accepted (h : val g (O.verify x.1 x.2) = true) : val g (O.recover (O.saltOf g x) x.2) = some (O.firstOf g x) ∧
    val g (O.C.accepts x.1 (O.saltOf g x) (O.firstOf g x).1 (O.firstOf g x).2 x.2.later) = true ∧ ∀ u, Vole.Seen g u (O.verify x.1 x.2) →
      O.saltOf u x = O.saltOf g x ∧ Vole.Seen g u (O.recover (O.saltOf g x) x.2) ∧ O.firstOf u x = O.firstOf g x ∧
      Vole.Seen g u (O.C.accepts x.1 (O.saltOf g x) (O.firstOf g x).1 (O.firstOf g x).2 x.2.later) := by
  simp only [Ops.verify, val_bind, seen_bind] at h ⊢
  unfold Ops.firstOf Ops.saltOf
  cases e : val g (O.recover (val g (O.salt x.1 x.2.sent)) x.2) with
  | none => rw [e] at h; cases h
  | some y => rw [e] at h; exact ⟨rfl, h, fun u ⟨a, b, c⟩ => ⟨a.val, b, by rw [a.val, b.val, e], c⟩⟩
end Any

variable {S : Shape} {R : Rel S.K S.Wit S.Pad} {z : Sizes} {N NO Tops : Type} [Fintype NO] [Nonempty NO] [Fintype Tops] [Nonempty Tops]
  {T : Trees S (Pt.Ans (R := R) (X := z.space S N NO Tops)) z.Salt} {e : Tops ≃ T.Tops} {sa : Salting R.St z.Sent z.Salt}
  {co : Coins z.Key z.Sent}
/-- What the trees give: a set of at most n points for each first message, but for a game that a planting covers. -/
structure Counts (O : Ops R (Pt R (z.space S N NO Tops)) Pt.Ans) (n ε₀ : ℝ) where
  (m : Pt R (z.space S N NO Tops) → Bool) (r₀ : ℕ) (win : Tab R (z.space S N NO Tops) → (R.St × Proof O) × Tab R (z.space S N NO Tops) → Prop)
  (PS : Tab R (z.space S N NO Tops) → O.Salt → S.First → Set (Point S))
  (free : ∀ y, m y → y.free) (planted : Planted Pt.law m win ε₀ (r₀ * ε₀)) (few : r₀ + R.more + 3 ≤ nv S R) (small : O.Small)
  near : ∀ g g', (∀ y, m y → g' y = g y) → PS g' = PS g ∧ ∀ y, win g' y ↔ win g y
  fit : ∀ g u x, val g (O.recover (O.saltOf g x) x.2) = some (O.firstOf g x) → O.saltOf u x = O.saltOf g x →
    Vole.Seen g u (O.recover (O.saltOf g x) x.2) → O.firstOf u x = O.firstOf g x → win g (x, u) ∨
      (x.2.later.c, (O.firstOf g x).2) ∈ PS g (O.saltOf g x) (O.firstOf g x).1 ∧ ((PS g (O.saltOf g x) (O.firstOf g x).1).ncard : ℝ) ≤ n
theorem roundErr_nonneg (n ε : ℝ) : 0 ≤ roundErr S z n ε := le_max_of_le_right (le_max_of_le_left (by positivity))
theorem work_le (q d : ℝ) {c c' : ℝ} (h : c ≤ c') : Core.work q d c ≤ Core.work q d c' :=
  pow_le_pow_left₀ (by positivity) (add_le_add_left (Real.sqrt_le_sqrt h) _) 2
variable {C : (z.space S N NO Tops).Chain R} {n ε₀ : ℝ} (K : Counts (hashed T e C sa co) n ε₀)
theorem Counts.apart (y) (h : K.m y) : ¬ (!(Pt.cell y).free) = true := by
  have := K.free y h; cases y <;> first | (cases this; done) | simp [Pt.cell, Pt.free]
theorem chainBound_mono {W W' ε M : ℝ} (h0 : 0 ≤ W) (l : W ≤ W') (hM : 0 < M) (J) : chainBound W ε M J ≤ chainBound W' ε M J := by
  have := h0.trans l; unfold chainBound; gcongr
end Vrf.Vole
