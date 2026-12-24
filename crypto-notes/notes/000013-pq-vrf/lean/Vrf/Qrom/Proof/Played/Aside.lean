import Vrf.Qrom.Statement.Played
import Vrf.Qrom.Proof.Counted.Budgets
import Quantum.Proof.Side
/-! # Private oracles are drawn before each layer -/
noncomputable section
namespace Vrf.Qrom
open Classical Common Quantum Function
variable {Q Z α β : Type} {R : Q → Type} {V : Z → Type} {S : Regs} {ν : (z : Z) → PMF (V z)} {a o : Q → Bool}

theorem low_early (z : Z) (p : Prog (Q ⊕ Z) (Two R V) α) {T : Side V} (e : T z = none) :
    Same (low ν p T) (.draw (ν z) fun v => low ν p (update T z (some v))) := by
  induction p generalizing T with
  | ret b => exact (Same.drop _ fun _ _ => .refl _).symm
  | draw q k ih => exact (Same.draw q fun b _ => ih b e).trans fun _ _ _ => PMF.bind_comm ..
  | ask x k ih =>
    rcases x with x | y
    · exact (Same.ask x fun r => ih r e).trans fun _ _ _ => PMF.bind_comm ..
    · by_cases hy : y = z
      · subst hy
        rw [low_none ν k e]
        exact .draw _ fun v _ => .of_eq (low_some ν k (update_self ..)).symm
      · cases u : T y with
        | some v =>
          rw [low_some ν k u]
          exact (ih v e).trans (.draw _ fun w _ => .of_eq (low_some ν k ((update_of_ne hy ..).trans u)).symm)
        | none =>
          rw [low_none ν k u]
          refine (Same.draw _ fun v _ => ih v ((update_of_ne (Ne.symm hy) ..).trans e)).trans (.trans
            (p' := .draw (ν z) fun w => .draw (ν y) fun v => low ν (k v) (update (update T y (some v)) z (some w)))
            (fun _ _ _ => PMF.bind_comm ..) (.draw _ fun w _ => ?_))
          rw [low_none ν k ((update_of_ne hy ..).trans u)]
          exact .draw _ fun v _ => .of_eq (by rw [update_comm hy])
def Ext (T T' : Side V) : Prop := ∀ z v, T z = some v → T' z = some v
variable (ν R α) in
/-- The table may be filled before the run until G holds. -/
def Early (T : Side V) (G : Side V → Prop) : Prop := ∃ μ : PMF (Side V), (∀ T' ∈ μ.support, Ext T T' ∧ G T') ∧
  ∀ p : Prog (Q ⊕ Z) (Two R V) α, Same (low ν p T) (.draw μ (low ν p))
namespace Early
variable {T : Side V} {G G' : Side V → Prop}
theorem now (u : G T) : Early α R ν T G :=
  ⟨.pure T, fun _ v => by cases (PMF.mem_support_pure_iff ..).1 v; exact ⟨fun _ _ => id, u⟩, fun _ _ _ _ => by rw [lawWith, PMF.pure_bind]⟩
theorem trans (u : Early α R ν T G) (v : ∀ T', Ext T T' → G T' → Early α R ν T' fun T'' => Ext T' T'' → G' T'') :
    Early α R ν T G' := by
  obtain ⟨μ, m, e⟩ := u
  have : ∀ T', ∃ μ' : PMF (Side V), T' ∈ μ.support → (∀ T'' ∈ μ'.support, Ext T' T'' ∧ G' T'') ∧
      ∀ p : Prog (Q ⊕ Z) (Two R V) α, Same (low ν p T') (.draw μ' (low ν p)) := fun T' =>
    if w : T' ∈ μ.support then let ⟨μ', m', e'⟩ := v T' (m T' w).1 (m T' w).2
      ⟨μ', fun _ => ⟨fun T'' x => ⟨(m' T'' x).1, (m' T'' x).2 (m' T'' x).1⟩, e'⟩⟩
    else ⟨μ, fun x => (w x).elim⟩
  choose μ' w using this
  refine ⟨μ.bind μ', fun T'' x => ?_, fun p => (e p).trans ((Same.draw μ fun T' x => (w T' x).2 p).trans
    fun _ _ _ => (PMF.bind_bind ..).symm)⟩
  obtain ⟨T', x, y⟩ := (PMF.mem_support_bind_iff ..).1 x
  exact ⟨fun z v c => ((w T' x).1 _ y).1 z v ((m T' x).1 z v c), ((w T' x).1 _ y).2⟩
theorem imp (u : Early α R ν T G) (i : ∀ T', G T' → G' T') : Early α R ν T G' :=
  let ⟨μ, m, e⟩ := u; ⟨μ, fun T' x => ⟨(m T' x).1, i _ (m T' x).2⟩, e⟩
theorem one (z : Z) : Early α R ν T fun T' => ∃ v, T' z = some v := by
  cases u : T z with
  | some v => exact now ⟨v, u⟩
  | none =>
    refine ⟨(ν z).map fun v => update T z (some v), fun T' x => ?_, fun p => (low_early z p u).trans
      fun _ _ _ => by rw [lawWith, lawWith, PMF.bind_map]; rfl⟩
    obtain ⟨v, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 x
    refine ⟨fun y w c => (update_of_ne ?_ ..).trans c, v, update_self ..⟩
    rintro rfl; rw [u] at c; cases c
theorem each {ι : Type} [Finite ι] {F : ι → Side V → Prop} (m : ∀ i T T', Ext T T' → F i T → F i T')
    (u : ∀ i T, Early α R ν T (F i)) : Early α R ν T fun T' => ∀ i, F i T' := by
  have (s : Finset ι) : Early α R ν T fun T' => ∀ i ∈ s, F i T' := by
    induction s using Finset.induction_on with
    | empty => exact now nofun
    | insert i s _ ih => exact ih.trans fun T' _ v => (u i T').imp fun T'' w x =>
        (Finset.forall_mem_insert ..).2 ⟨w, fun y hy => m y _ _ x (v y hy)⟩
  have _ := Fintype.ofFinite ι
  exact (this Finset.univ).imp fun _ v i => v i (Finset.mem_univ i)
end Early
/-- The table holds each private point that the program can read. -/
def Held (T : Side V) : Prog (Q ⊕ Z) (Two R V) β → Prop
  | .ret _ => True
  | .draw _ k => ∀ b, Held T (k b)
  | .ask (.inl _) k => ∀ r, Held T (k r)
  | .ask (.inr z) k => ∃ v, T z = some v ∧ Held T (k v)
theorem Held.mono {T T' : Side V} (x : Ext T T') {p : Prog (Q ⊕ Z) (Two R V) β} (u : Held T p) : Held T' p := by
  induction p with
  | ret b => trivial
  | draw q k ih => exact fun b => ih b (u b)
  | ask y k ih =>
    rcases y with y | z
    · exact fun r => ih r (u r)
    · exact let ⟨v, e, w⟩ := u; ⟨v, x z v e, ih v w⟩
theorem early_held (fin : Finite Z ∨ ∀ x, a x → Finite (R x)) {p : Prog (Q ⊕ Z) (Two R V) β}
    (m : Live.Marked (Sum.elim a all) p) (T : Side V) : Early α R ν T (Held · p) := by
  rcases fin with _ | fin
  · refine (Early.each (F := fun z T => ∃ v, T z = some v) (fun z _ _ x ⟨v, e⟩ => ⟨v, x z v e⟩) fun z _ => .one z).imp fun T' u => ?_
    clear m
    induction p with
    | ret b => trivial
    | draw q k ih => exact ih
    | ask y k ih =>
      rcases y with y | z
      · exact ih
      · exact let ⟨v, e⟩ := u z; ⟨v, e, ih v⟩
  · induction p generalizing T with
    | ret b => exact .now trivial
    | draw q k ih => exact m.elim
    | ask y k ih =>
      rcases y with y | z
      · have := fin y m.1
        exact Early.each (ι := R y) (fun _ _ _ x u => Held.mono x u) fun r T => ih r (m.2 r) T
      · exact (Early.one z).trans fun T' _ ⟨v, e⟩ => (ih v (m.2 v) T').imp fun _ w x => ⟨v, x z v e, w⟩
variable (ν) in
def fill (T : Side V) (z : Z) : V z := (T z).getD (ν z).support_nonempty.some
theorem low_held {T : Side V} {p : Prog (Q ⊕ Z) (Two R V) β} (u : Held T p) (f : β → Prog (Q ⊕ Z) (Two R V) α) :
    low ν (p.bind f) T = (fixSide (fill ν T) p).bind fun b => low ν (f b) T := by
  induction p with
  | ret b => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext fun b => ih b (u b))
  | ask y k ih =>
    rcases y with y | z
    · exact congrArg (Prog.ask y) (funext fun r => ih r (u r))
    · obtain ⟨v, e, w⟩ := u
      have : fill ν T z = v := by simp [fill, e]
      rw [fixSide, this, ← ih v w]
      exact low_some ν _ e
theorem Reads.fix (g : (z : Z) → V z) {f : Prog (Q ⊕ Z) (Two R V) β} {j}
    (u : Reads (Sum.elim a all) (Sum.elim o fun _ => false) f j) : Reads a o (fixSide g f) j := by
  induction f generalizing j with
  | ret b => trivial
  | draw q k ih => exact u
  | ask y k ih =>
    rcases y with y | z
    · exact ⟨u.1, u.2.1, fun r => ih r (u.2.2 r)⟩
    · exact ih _ (u.2.2 _)
theorem aside_tree (fin : Finite Z ∨ ∀ x, a x → Finite (R x)) {t : Tree S (Q ⊕ Z) (Two R V) α} {j q d h}
    (u : t.Caps (Sum.elim o fun _ => false) (Reads (Sum.elim a all) (Sum.elim o fun _ => false) · j) q d h) (T : Side V) :
    ∃ t' : Tree S Q R α, t'.Caps o (Reads a o · j) q d h ∧ ∀ ψ, Same (low ν (t.shadow ψ) T) (t'.shadow ψ) := by
  induction t generalizing q d h T with
  | ret b => exact ⟨.ret b, trivial, fun _ => .refl _⟩
  | draw p k ih =>
    obtain ⟨b₀, h₀⟩ := p.support_nonempty
    have : ∀ b, ∃ t' : Tree S Q R α, b ∈ p.support → t'.Caps o (Reads a o · j) q d h ∧
        ∀ ψ, Same (low ν ((k b).shadow ψ) T) (t'.shadow ψ) := fun b =>
      if hb : b ∈ p.support then let ⟨t', v⟩ := ih b (u b hb) T; ⟨t', fun _ => v⟩
      else ⟨(ih b₀ (u b₀ h₀) T).choose, fun v => (hb v).elim⟩
    choose k' hk using this
    exact ⟨.draw p k', fun b hb => (hk b hb).1, fun ψ => .draw p fun b hb => (hk b hb).2 ψ⟩
  | ask x k ih =>
    rcases x with x | z
    · choose k' hk e using fun r => ih r (u.2 r) T
      exact ⟨.ask x k', ⟨u.1, hk⟩, fun ψ => .ask x fun r => e r ψ⟩
    · cases e : T z with
      | some v =>
        obtain ⟨t', c, w⟩ := ih v (u.2 v) T
        exact ⟨t', c, fun ψ => .trans (.of_eq (low_some ν _ e)) (w ψ)⟩
      | none =>
        choose k' hk w using fun v => ih v (u.2 v) (update T z (some v))
        exact ⟨.draw (ν z) k', fun v _ => hk v, fun ψ => .trans (.of_eq (low_none ν _ e)) (.draw _ fun v _ => w v ψ)⟩
  | act m op k ih =>
    choose k' hk e using fun i => ih i (u.2 i) T
    exact ⟨.act m op k', ⟨u.1, hk⟩, fun ψ => .draw _ fun i _ => e i _⟩
  | layer l f k ih =>
    choose k' hk e using ih u.2.2.2
    obtain ⟨μ, m, w⟩ := early_held (α := α) (ν := ν) fin (Live.marked_every fun x => (u.1 x).marked) T
    refine ⟨.draw μ fun T' => .layer l (fun x => fixSide (fill ν T') (f x)) (k' T'),
      fun T' _ => ⟨fun x => (u.1 x).fix _, u.2.1, u.2.2.1, hk T'⟩, fun ψ => (w _).trans (.draw μ fun T' x => ?_)⟩
    refine .trans (.of_eq (low_held (m T' x).2 _)) ?_
    rw [fixSide_every]
    exact Same.bind (.refl _) fun v => e T' _
theorem asides : Aside := by
  intro I Q Z α R V ν a o j q d h fin a₂ o₂
  have one (I : Type) (p : I → Prog (Q ⊕ Z) (Two R V) α) (c : Played a₂ o₂ j q d h p) :
      Played a o j q d h fun i => aside ν (p i) := by
    obtain ⟨A, m, e⟩ := c
    choose t c w using fun i => aside_tree (ν := ν) fin (m.2 i) fun _ => none
    exact ⟨⟨A.S, A.start, t⟩, ⟨m.1, c⟩, fun i => ((e i).aside ν).trans (.trans (.of_eq (aside_eq_low ν _)) (w i _))⟩
  exact ⟨one I, fun p ⟨B, m, e⟩ => let ⟨B', m', e'⟩ := one Unit (fun _ => p) ⟨B, m, fun _ => e⟩; ⟨B', m', e' ()⟩⟩
end Vrf.Qrom
