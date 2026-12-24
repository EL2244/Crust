import Vrf.Vole.Sound.Lawful
/-! # The trees call the hashes of nodes alone, and the counts have room -/
noncomputable section
namespace Vrf.Vole
open Classical Common Finset Gadget Shape
variable {Z : Type} {V : Z → Type} {o : Z → Bool}

theorem calls_zero_all {ι β : Type} [Fintype ι] {f : ι → Prog Z V β} (h : ∀ i, (f i).Calls o 0) : (all f).Calls o 0 := by
  simpa using calls_all h
theorem calls_zero_allD {ι : Type} {β : ι → Type} [Fintype ι] {f : (i : ι) → Prog Z V (β i)} (h : ∀ i, (f i).Calls o 0) :
    (allD f).Calls o 0 := by simpa using calls_allD h
theorem none_regrowTree {H : Type} {T : (n : ℕ) → Idx n → Bits H → Prog Z V (Bits H)} (hT : ∀ n p s, (T n p s).Calls o 0)
    (n hid sib) : (regrowTree T n hid sib).Calls o 0 := by
  induction n with
  | zero => trivial
  | succ n ih =>
    have hs : ∀ skip x, (split T n skip x).Calls o 0 := fun skip x =>
      (calls_zero_all fun p => .ite (.pure _ _) (hT n p _)).bind (b := 0) fun _ => .pure _ _
    exact ((ih ..).bind (b := 0) fun _ => hs ..).bind (b := 0) fun _ => .pure _ _
namespace Tr
variable {P ι Seed : Type} {X : P → Seed → Prog Z V (Seed × Seed)} (hX : ∀ p s, (X p s).Calls o 0)
include hX
theorem none_grow (t : Tr P ι) (s) : (t.grow X s).Calls o 0 := by
  induction t generalizing s with
  | leaf x => trivial
  | node p l r a b => exact (hX ..).bind (b := 0) fun _ => (a _).bind (b := 0) fun _ => (b _).bind (b := 0) fun _ => trivial
theorem none_regrow (hid) (t : Tr P ι) (l) : (t.regrow X hid l).Calls o 0 := by
  induction t generalizing l with
  | leaf x => trivial
  | node p l' r a b =>
    refine .ite ?_ ((a l).bind (b := 0) fun y => ?_)
    · cases l.head? with
      | none => trivial
      | some s => exact (none_grow hX _ s).map
    · rcases y with _ | ⟨x, l⟩
      · trivial
      · refine (b l).bind (b := 0) fun y => ?_
        rcases y with _ | ⟨x, l⟩ <;> trivial
end Tr

/-- The verifier's pass over the trees calls nodes under its salt and nothing else. -/
theorem LeanForm.regrow_nodes (F : LeanForm) {o} (σ c op) (h : ∀ p s, o (.node σ p s) = false) : (F.ops.T.regrow σ c op).Calls o 0 :=
  (calls_zero_allD fun i => none_regrowTree (fun n p s => by
    beta_reduce; split; exacts [.call_zero (h ..) 0, trivial]) ..).map
theorem Whole.regrow_nodes (F : Whole) {o} (σ c op) (h : ∀ p s, o (.node σ p s) = false) : (F.ops.T.regrow σ c op).Calls o 0 := by
  have hX : ∀ p s, (at' (R := F.R) (X := wholeSpace F.G F.Tail F.Pad F.Seed F.Com F.dm F.ln F.z F.P) (.node σ p s)).Calls o 0 :=
    fun _ _ => .call_zero (h ..) 0
  refine .ite trivial ((Tr.none_regrow hX ..).bind (b := 0) fun y => ?_)
  rcases y with _ | ⟨x, l⟩
  · trivial
  · refine (Tr.none_regrow hX ..).bind (b := 0) fun y => ?_
    rcases y with _ | ⟨x, l⟩ <;> trivial
theorem LeanForm.noDraw_regrow (F : LeanForm) (σ c op) : NoDraw (F.ops.T.regrow σ c op) := (F.small.regrow σ c op).1
theorem Whole.noDraw_regrow (F : Whole) (σ c op) : NoDraw (F.ops.T.regrow σ c op) := (F.small.regrow σ c op).1

theorem le_nv_sub (S : Shape) (R : Rel S.K S.Wit S.Pad) {k : ℕ} (h : k ≤ 8) :
    4 * S.width + Fintype.card S.E + 2 * R.more + 8 ≤ nv S R - k := by unfold nv Shape.width; omega
theorem sixteen_le_nv (S : Shape) (R : Rel S.K S.Wit S.Pad) : 16 ≤ nv S R := by unfold nv; omega
/-- The verifier and the simulator leave up to eight calls unused. -/
theorem leanLawful' (F : LeanForm) {St W K : Type} (U : Outer (S := F.S) F.R St W K) {k : ℕ} (h : k ≤ 8) :
    (F.system U).Lawful F.t (np F.S F.R F.z) (nv F.S F.R - k) (nv F.S F.R - k) :=
  F.small.lawful _ (fun σ π => (F.small.labels σ π).2) U _ _ _ _ (le_nv_sub F.S F.R h) (le_np F.S F.R F.z)
theorem wholeLawful' (F : Whole) {St W K : Type} (U : Outer (S := F.S) F.R St W K) {k : ℕ} (h : k ≤ 8) :
    (F.system U).Lawful F.t (np F.S F.R F.z) (nv F.S F.R - k) (nv F.S F.R - k) :=
  F.small.lawful _ (fun σ π => (F.small.labels σ π).2) U _ _ _ _ (le_nv_sub F.S F.R h) (le_np F.S F.R F.z)
end Vrf.Vole
