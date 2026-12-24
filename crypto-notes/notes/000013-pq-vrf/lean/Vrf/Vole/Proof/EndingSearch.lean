import Vrf.Vole.Proof.Ending
/-! # The search for a counter, and the simulator's plan, for each ending -/
noncomputable section
namespace Vrf.Vole
open Classical Common Gadget Shape
variable {S : Shape} {R : Rel S.K S.Wit S.Pad}
theorem Ending.val_search_find {X : Space (S := S)} (ζ : Ending X) {Z : Type} {V : Z → Type} (O : Ops R Z V) (g : (z : Z) → V z)
    (h : O.C.D) (reveal) (ch : Fin O.C.counters → S.Chal) (p : Fin O.C.counters → Bool)
    (hp : ∀ k, (p k = true → val g (O.C.last h k) = some (ch k) ∧ ζ.takes (ch k)) ∧ (p k = false → val g (O.C.last h k) = none ∨
      ∃ c, val g (O.C.last h k) = some c ∧ (¬ ζ.takes c ∨ val g (reveal c) = none))) (l) {j o} (hj : l.find? p = some j)
    (ho : val g (reveal (ch j)) = some o) : val g (ζ.search O h reveal l) = some (j, ch j, o) := by
  induction l with
  | nil => cases hj
  | cons k l ih =>
    rw [List.find?_cons] at hj
    rw [ζ.search_cons, val_bind]
    split at hj
    · next e =>
      cases hj
      obtain ⟨a, b⟩ := (hp _).1 e
      simp only [a, Option.elim, if_pos b, val_bind, ho, val_pure]
    · next e =>
      obtain a | ⟨c, a, b⟩ := (hp _).2 e
      · simp only [a, Option.elim, ih hj]
      · by_cases z : ζ.takes c
        · simp only [a, Option.elim, if_pos z, val_bind, b.resolve_left (not_not.2 z), ih hj]
        · simp only [a, Option.elim, if_neg z, ih hj]
namespace Ending
variable {X : Space (S := S)} (ζ : Ending X)
/-- The simulator of a hashed form with this ending. -/
def faker {T : Trees S (Pt.Ans (R := R) (X := X)) X.Salt} {e sa co} (short : S.Chal → Prop) (opening : S.Chal → PMF T.Open)
    (path : X.Salt → T.Open → S.Chal → Pt R X → List (Bits S.Label)) : Faker (hashed T e (ζ.chain R) sa co) :=
  let A : Faker (hashed T e (ζ.chain R) sa co) := hashedFaker id rfl short opening path
  { A with found := ζ.found short A.found }
variable {Z : Type} {V : Z → Type} {O : Ops R Z V} {g : (z : Z) → V z}
theorem noDraw_search (hl : ∀ h i, NoDraw (O.C.last h i)) {h reveal} (hr : ∀ c, NoDraw (reveal c)) (l) :
    NoDraw (ζ.search O h reveal l) := by
  induction l with
  | nil => rw [ζ.search_nil]; trivial
  | cons i l ih =>
    rw [ζ.search_cons]
    refine noDraw_bind (hl ..) fun c => ?_
    rcases c with _ | c
    · exact ih
    · exact noDraw_ite (noDraw_bind (hr c) fun y => by cases y; exacts [ih, trivial]) ih
/-- What the search returns, and what it passes over. -/
theorem val_search {h reveal} (l) : (∀ y ∈ val g (ζ.search O h reveal l),
      val g (O.C.last h y.1) = some y.2.1 ∧ ζ.takes y.2.1 ∧ val g (reveal y.2.1) = some y.2.2) ∧
    (val g (ζ.search O h reveal l) = none → ∀ i ∈ l, ∀ c ∈ val g (O.C.last h i), ζ.takes c → val g (reveal c) = none) := by
  induction l with
  | nil => rw [ζ.search_nil]; exact ⟨nofun, fun _ => nofun⟩
  | cons i l ih =>
    rw [ζ.search_cons, val_bind, List.forall_mem_cons]
    rcases e : val g (O.C.last h i) with _ | c
    · exact ⟨ih.1, fun n => ⟨nofun, ih.2 n⟩⟩
    rw [Option.elim_some]
    split
    · rw [val_bind]
      rcases e' : val g (reveal c) with _ | o
      · exact ⟨ih.1, fun n => ⟨fun _ h _ => Option.some.inj h ▸ e', ih.2 n⟩⟩
      · exact ⟨fun y hy => Option.some.inj hy ▸ ⟨e, ‹_›, e'⟩, nofun⟩
    · exact ⟨ih.1, fun n => ⟨fun _ h t => (‹¬ _› (Option.some.inj h ▸ t)).elim, ih.2 n⟩⟩
end Ending
end Vrf.Vole
