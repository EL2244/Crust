import WrittenTop.FrontLaw
/-! The messages of the block proof's protocol are the words of its steps. -/
open Finset Classical
set_option linter.unusedSectionVars false
namespace TowerProofs.MkG
open PT AV
variable {K Msg Cell S : Type} [Field K] [Fintype K] [CharP K 2] [Fintype Cell] [Nonempty Cell]
  {P : Slot K} {Z : MkG K Cell P} {N : Core K Msg Cell S} {dX : S → T3 K} {pre : S → IP Msg Cell ((ℕ → Cm K × AV K P.n) × List (AV K P.n))} {Rel : S → (ℕ → T2 K) → Prop} {Y : Pre K Cell} {x : S} {enc : List K → Msg}
  {Fq : Subfield K} {Mc Ac Rc : ℕ → Prop} {JR : Finset ℕ} {p0 : ℕ} {U : Up N} {ε : ℝ}
/-- While the tests pass, steps 0 to 8 run to their end on every table, and message number i is their i-th list of words. -/
theorem top_words_sent (z : Z.TZ N Y Fq Mc Ac Rc JR p0) (h : Z.OK N pre Rel ε ∧ Z.PreOK pre Rel Y x enc) (hd : ∀ m, N.dK (enc m) = (m.getD · 0))
    (H : ∀ g U, AL enc g (Y.q U) (pre x)) {l} (al : Z.Alive N dX pre Y x enc Fq Mc JR p0 U l) (md f p) :
    ∃ c t o, (∀ i ≤ l.length, c i = cfn l i) ∧ play (fx c) (Z.front N dX pre Y x enc md f p) [] = some (t, o) ∧ t.length = U.n0 ∧
      ∀ l', l' <:+ l → l'.length < U.n0 → (Z.msgU N dX pre Y x enc Fq U md f p l').1 = t.getD l'.length [] := by
  obtain ⟨c, t, η, o, ag, a, ln, -⟩ := al
  obtain ⟨e, X1, X2, o1, b1, F, r0, ln'⟩ := front_ex z h hd H a
  obtain ⟨t', a', b, -⟩ := front_all z h hd H e r0 md f p
  refine ⟨c, t', _, ag, a', by omega, ?_⟩
  rintro l' ⟨u, rfl⟩ k
  have ag' : ∀ i ≤ l'.length, c i = cfn l' i := fun i m => by
    rw [ag i (by simp; omega)]
    clear ag
    induction u with
    | nil => rfl
    | cons y u ih => rw [List.cons_append, (cfn_cons y _).1 i (by simp; omega), ih]
  have := U.lt
  rw [(List.cons.inj (msgs_eq (U := U) (Fq := Fq) (y := 0) (w := []) a' (by omega) l' ag' (by omega) (by omega))).1, rd1, if_pos k.le]
end TowerProofs.MkG
