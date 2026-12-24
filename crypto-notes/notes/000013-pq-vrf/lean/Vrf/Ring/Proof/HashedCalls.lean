import Vrf.Vole.Proof.Val
import Vrf.Vole.Statement.Claims
/-! # Only the salt and the first digest reach the marked points -/
noncomputable section
namespace Vrf.Vole
open Classical Common Finset Gadget Shape
variable {Z α β : Type} {V : Z → Type} {o : Z → Bool} {S : Shape} {R : Rel S.K S.Wit S.Pad}
theorem quiet_then {p : Prog Z V α} {f : α → Prog Z V β} {n} (h : p.Calls o 0) (h' : ∀ x, (f x).Calls o n) : (p >>= f).Calls o n :=
  h.bind_le h' (by omega)
theorem val_congr {g g' : (z : Z) → V z} (e : ∀ z, o z = false → g z = g' z) {p : Prog Z V α} (h : p.Calls o 0) : val g p = val g' p := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact ih _ (h _)
  | ask z k ih =>
    rw [val_ask, val_ask, e z (by have := h.1; cases e : o z <;> simp_all)]
    exact ih _ (by simpa using h.2 _)
structure Ops.Quiet (O : Ops R Z V) (o : Z → Bool) : Prop where
  grow : ∀ σ a δ, (O.T.grow σ a δ).Calls o 0
  reveal : ∀ σ a δ c, (O.T.reveal σ a δ c).Calls o 0
  regrow : ∀ σ c x, (O.T.regrow σ c x).Calls o 0
  nonce : O.nonce.Calls o 0
  coins : ∀ s σ w, (O.coins s σ w).Calls o 0
  leaf : ∀ σ i j s, (O.leaf σ i j s).Calls o 0
  hash : ∀ σ c e l, (O.hash σ c e l).Calls o 0
  one : ∀ h, (O.C.one h).Calls o 0
  second : ∀ h a b m, (O.C.second h a b m).Calls o 0
  ask : ∀ k h, (O.C.ask k h).Calls o 0
  next : ∀ k h m, (O.C.next k h m).Calls o 0
  chi : ∀ h, (O.C.chi h).Calls o 0
  third : ∀ h a b, (O.C.third h a b).Calls o 0
  last : ∀ h i, (O.C.last h i).Calls o 0
namespace Ops.Quiet
variable {O : Ops R Z V} (H : O.Quiet o) {a b : ℕ} {s : R.St}
include H
theorem tapes (σ) (c : (i : Fin S.τ) → Idx (S.n i)) (d : Fin S.τ → S.Com) (s : S.Leaves S.Seed) :
    (allD fun x : Σ i, Idx (S.n i) => if x.2 = c x.1 then pure (d x.1, 0, 0) else O.leaf σ x.1 x.2 (s x.1 x.2)).Calls o 0 :=
  calls_allD (a := 0) fun _ => .ite trivial (H.leaf ..)
theorem rounds (k a h l) : (O.C.rounds k a h l).Calls o 0 := by
  induction k generalizing h l with
  | zero => trivial
  | succ k ih => exact quiet_then (H.ask ..) fun _ => quiet_then (H.next ..) fun _ => ih ..
theorem recover (σ π) : (O.recover σ π).Calls o 0 := by
  refine quiet_then (H.regrow ..) fun s => ?_
  cases s with
  | none => trivial
  | some s => exact quiet_then (H.tapes ..) fun _ => quiet_then (calls_all (a := 0) fun _ => H.hash ..) fun _ => trivial
theorem labels (σ π) : (O.labels σ π).Calls o 0 := by
  refine quiet_then (H.regrow ..) fun s => ?_
  cases s with
  | none => trivial
  | some s => exact quiet_then (H.tapes ..) fun _ => trivial
theorem search (h) {rv} (hr : ∀ c, (rv c).Calls o 0) (l) : (O.search h rv l).Calls o 0 := by
  induction l with
  | nil => trivial
  | cons i l ih =>
    refine quiet_then (H.last h i) fun c => ?_
    rcases c with _ | c
    · exact ih
    · refine .ite ih (quiet_then (hr c) fun x => ?_)
      rcases x with _ | x
      exacts [ih, trivial]
variable (hs : ∀ r, (O.salt s r).Calls o a) (hf : ∀ σ f m, (O.C.first s σ f m).Calls o b)
include hs hf
theorem verify (π) : (O.verify s π).Calls o (a + b) := by
  refine (hs _).bind fun σ => quiet_then (H.recover σ π) fun y => ?_
  rcases y with _ | ⟨F, q⟩
  · trivial
  · exact Prog.Calls.bind (b := 0) ((hf ..).bind (b := 0) fun _ => quiet_then (H.one _) fun _ => quiet_then (H.second ..) fun _ =>
      quiet_then (H.rounds ..) fun _ => quiet_then (H.chi _) fun _ => H.third ..) fun _ => quiet_then (H.last ..) fun _ => trivial
theorem prove (x w) : (O.prove (s, x) w).Calls o (a + b) := by
  obtain ⟨m0, tell⟩ := x
  refine quiet_then H.nonce fun _ => (hs _).bind fun σ => quiet_then (H.coins ..) fun y => quiet_then (H.grow ..) fun _ =>
    quiet_then (calls_allD (a := 0) fun _ => H.leaf ..) fun _ => quiet_then (calls_all (a := 0) fun _ => H.hash ..) fun _ =>
    quiet_then (calls_all (a := 0) fun _ => H.hash ..) fun _ => (hf ..).bind (b := 0) fun _ => quiet_then (H.one _) fun _ =>
    quiet_then (H.second ..) fun _ => quiet_then (H.rounds ..) fun _ => quiet_then (H.chi _) fun _ => quiet_then (H.third ..) fun _ =>
    quiet_then (H.search _ (H.reveal _ _ _) _) fun r => ?_
  rcases r with _ | ⟨i, c, o⟩ <;> trivial
theorem fake (F : Faker O) (hn : ∀ σ π, (F.note σ π).Calls o 0) (x) : (O.fake F (s, x)).Calls o (a + b) := by
  obtain ⟨m0, tell⟩ := x
  refine quiet_then H.nonce fun _ => (hs _).bind fun σ => .sample_bind fun plan => ?_
  rcases F.found plan with _ | ⟨i, c⟩
  · trivial
  · iterate 7 refine .sample_bind fun _ => ?_
    refine quiet_then (H.recover ..) fun y => ?_
    rcases y with _ | ⟨f, q⟩
    · trivial
    · exact (hf ..).bind (b := 0) fun _ => quiet_then (H.one _) fun _ => quiet_then (H.second ..) fun _ => quiet_then (H.rounds ..)
        fun _ => quiet_then (H.chi _) fun _ => quiet_then (H.third ..) fun _ => quiet_then (hn ..) fun _ => trivial
end Ops.Quiet
theorem Ops.Quiet.candidates {O : Ops R Z V} (H : O.Quiet o) {s} (hs : ∀ r, (O.salt s r).Calls o 0)
    (hf : ∀ σ f m, (O.C.first s σ f m).Calls o 0) (F : Faker O) {L L' : Nizk.Log V} (e : ∀ z, o z = false → L.dlookup z = L'.dlookup z)
    (e' : F.seed L = F.seed L') (π) : O.candidates F L s π = O.candidates F L' s π := by
  have g : ∀ z, o z = false → (L.dlookup z).getD (F.blank z) = (L'.dlookup z).getD (F.blank z) := fun z h => by rw [e z h]
  have c : O.candidate F L = O.candidate F L' := by unfold Ops.candidate; rw [e']
  simp only [Ops.candidates, c, val_congr g (hs _), val_congr g (H.recover ..),
    fun σ f m => val_congr g (quiet_then (hf σ f m) H.one)]

namespace Tr
variable {P ι Seed : Type} {X : P → Seed → Prog Z V (Seed × Seed)} (hX : ∀ p s, (X p s).Calls o 0)
include hX
theorem silent_grow (t : Tr P ι) (s) : (t.grow X s).Calls o 0 := by
  induction t generalizing s with
  | leaf x => trivial
  | node p l r a b => exact quiet_then (hX ..) fun _ => quiet_then (a _) fun _ => quiet_then (b _) fun _ => trivial
theorem silent_reveal (hid) (t : Tr P ι) (s) : (t.reveal X hid s).Calls o 0 := by
  induction t generalizing s with
  | leaf x => trivial
  | node p l r a b => exact .ite trivial (quiet_then (hX ..) fun _ => quiet_then (a _) fun _ => quiet_then (b _) fun _ => trivial)
theorem silent_regrow (hid) (t : Tr P ι) (x) : (t.regrow X hid x).Calls o 0 := by
  induction t generalizing x with
  | leaf x => trivial
  | node p l r a b =>
    refine .ite ?_ (quiet_then (a _) fun y => ?_)
    · cases x.head?
      exacts [trivial, (silent_grow hX ..).map]
    · rcases y with _ | ⟨_, _⟩
      · trivial
      · refine quiet_then (b _) fun y => ?_
        rcases y with _ | ⟨_, _⟩ <;> trivial
end Tr
theorem Whole.quiet (F : Whole) (hc : F.co = .fresh) {o : Pt (S := F.S) F.R _ → Bool}
    (h : ∀ z, o z → z matches .salt .. | .first ..) : F.ops.Quiet o := by
  have q : ∀ z, ¬ (z matches .salt .. | .first ..) → (at' z).Calls o 0 := fun z n => .call_zero (by_contra fun c => n (h z (by simpa using c))) 0
  have hX : ∀ σ p s, (at' (R := F.R) (X := wholeSpace F.G F.Tail F.Pad F.Seed F.Com F.dm F.ln F.z F.P) (.node σ p s)).Calls o 0 :=
    fun _ _ _ => q _ Bool.false_ne_true
  refine ⟨fun σ _ _ => quiet_then (Tr.silent_grow (hX σ) ..) fun _ => quiet_then (Tr.silent_grow (hX σ) ..) fun _ => trivial,
    fun σ _ _ _ => .ite trivial (quiet_then (Tr.silent_reveal (hX σ) ..) fun _ => quiet_then (Tr.silent_reveal (hX σ) ..) fun _ => trivial),
    fun σ _ _ => .ite trivial (quiet_then (Tr.silent_regrow (hX σ) ..) fun y => ?_), ?_, fun _ _ _ => .map ?_,
    fun _ _ _ _ => q _ Bool.false_ne_true, fun _ _ _ _ => q _ Bool.false_ne_true, fun _ => q _ Bool.false_ne_true, fun _ _ _ _ => q _ Bool.false_ne_true, fun _ _ => q _ Bool.false_ne_true,
    fun _ _ _ => q _ Bool.false_ne_true, fun _ => q _ Bool.false_ne_true, fun _ _ _ => q _ Bool.false_ne_true,
    fun h i => quiet_then (q (.grind h i) Bool.false_ne_true) fun _ => .ite (q (.delta h i) Bool.false_ne_true).map trivial⟩
  · rcases y with _ | ⟨_, _⟩
    · trivial
    · refine quiet_then (Tr.silent_regrow (hX σ) ..) fun y => ?_
      rcases y with _ | ⟨_, _⟩ <;> trivial
  · simp only [Whole.ops, wholeOps, hashed, hc]; exact fun _ => trivial
  · rw [hc]; exact fun _ => trivial
end Vrf.Vole
