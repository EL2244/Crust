import WalkPrivacy.FixedAnswerRuns
import WalkPrivacy.BoundTestDefs
import WalkPrivacy.WalletRecord
/-! 𝒢* reads the box for mints only; it differs from 𝒢 on remixes only. -/
open Classical
noncomputable section
namespace WalkPrivacy.WalkResults
open PrunedLedger WalkPrivacy World
variable {U Q : ℕ} {P : Params} {S : Scheme ℕ} {Tau Td Ξ Bk St In X Str Os D₁ D₂ Pt Rc Ob Out : Type}

theorem box_for_mints (w : World U Q Tau Td Ξ Bk St In X Str Os D₁ D₂ Pt Rc Ob) (hv g s) (v : End U Bk → Out) (τ ξ E A) :
    NoMint A → ∀ R h B B' n, w.byte P S hv g s v τ ξ E A R h B n = w.byte P S hv g s v τ ξ E A R h B' n := by
  have m : ∀ h B B' m, (moveR P S E h B m).1 = (moveR P S E h B' m).1 ∧
      (moveR P S E h B m).2.1 = (moveR P S E h B' m).2.1 := fun h B B' m => by
    cases m <;> simp only [moveR] <;> (try split) <;> first | exact ⟨rfl, rfl⟩ | exact ⟨trivial, trivial⟩
  induction A with
  | out b => intros; rfl
  | wit x y D k ih => intro c _ _ _ _ _; exact ih c ..
  | move x o k ih =>
    intro c R h B B' n
    have f : ∀ B B' cm, Counts P R B cm x → Counts P R B' cm x := fun B B' cm q => ⟨q.1, q.2.1, fair_mono P
      (fun ch hc M => ⟨M.1, fun y hy => ⟨fun e => absurd e (c.1 _ (mem_all hc hy)), (M.2 y hy).2⟩⟩) q.2.2⟩
    simp only [byte, (m h B B' _).1, (m h B B' _).2, fun cm => propext ⟨f B B' cm, f B' B cm⟩,
      fun r a R h' => ih r a (c.2 r a) R h' (moveR P S E h B (x.move s)).2.2 (moveR P S E h B' (x.move s)).2.2]

/-- Verdicts read plan and fee of what a block holds (Rec.leaf, Rec.accept).  If no form of b is stray by the second clause of stray or a
remix, and no two released plans share a tx, these are plan and fee of the releases that b copies, as in 𝒢. -/
theorem only_remix (hP : P.Ok) {s E h} {R : Rec U} (r : Reach P S s E R h) (b : List Form)
    (ns : ∀ Y ∈ b, ¬ Unlike P (host E) h R Y)
    (nr : ∀ Y ∈ b, ∀ x ∈ R.rels, R.tx x.2.eff = R.tx Y.eff → ∃ y ∈ R.rels, y.1 = x.1 ∧ y.2.e = Y.e ∧ y.2.fee = Y.fee)
    (nt : ∀ x ∈ R.rels, ∀ y ∈ R.rels, R.tx x.2.eff = R.tx y.2.eff → x.1 = y.1) (p fee) :
    (∃ x ∈ R.held b, x.1 = p ∧ x.2.fee = fee) ↔
      ∃ x ∈ R.rels, x.1 = p ∧ x.2.fee = fee ∧ ∃ Y ∈ b, Y.pairs ≠ [] ∧ Y = {x.2 with ℓ := Y.ℓ} := by
  have i := (r.iv hP).host
  have inj : ∀ l l' : List (ℕ × ℕ), (l.flatMap fun p => [p.1, p.2]) = (l'.flatMap fun p => [p.1, p.2]) → l = l' := by
    intro l
    induction l with
    | nil => intro l' e; cases l'; exacts [rfl, nomatch e]
    | cons a l ih =>
      intro l' e; cases l' with
      | nil => cases e
      | cons c l' =>
        have e := List.cons.inj e; have f := List.cons.inj e.2
        rw [ih l' f.2, Prod.ext e.1 f.1]
  simp only [Rec.held, List.mem_flatMap, List.mem_filter, List.mem_map, Option.mem_toList, decide_eq_true_eq]
  constructor
  · rintro ⟨_, ⟨Y, ⟨m, ne⟩, x, q, rfl⟩, rfl, rfl⟩
    obtain ⟨hx, t⟩ := List.mem_filter.1 (List.mem_of_getLast? q)
    obtain ⟨y, hy, a, c, d⟩ := nr Y m x hx (of_decide_eq_true t)
    obtain ⟨f, e, u, -, g⟩ := not_not.mp fun n => ns Y m ⟨x, hx, of_decide_eq_true t, n⟩
    obtain ⟨e1, u1, -, -, f1, -⟩ := i.rel x hx
    obtain ⟨e2, u2, -, -, f2, g2, k2⟩ := i.rel y hy
    obtain rfl := Option.some.inj (u1.symm.trans u)
    obtain rfl := Option.some.inj ((a ▸ u2).symm.trans u)
    rw [Entry.terms, ← c, ← d, ← g2, ← k2] at g
    obtain ⟨g, k⟩ := List.append_inj' g rfl
    refine ⟨y, hy, a, d, Y, m, ne, ?_⟩
    cases Y; simp only [Form.mk.injEq, true_and]
    exact ⟨f.trans (f1.trans f2.symm), c.symm, (inj _ _ g).symm, d.symm, (List.cons.inj k).1.symm⟩
  · rintro ⟨x, hx, rfl, rfl, Y, m, ne, e⟩
    have t : R.tx x.2.eff = R.tx Y.eff := by rw [e]
    obtain ⟨y, q⟩ := Option.isSome_iff_exists.1 (List.getLast?_isSome.2
      (List.ne_nil_of_mem ((List.mem_filter (p := fun r : ℕ × Form => R.tx r.2.eff = R.tx Y.eff)).2 ⟨hx, decide_eq_true t⟩)))
    obtain ⟨hy, t'⟩ := List.mem_filter.1 (List.mem_of_getLast? q)
    exact ⟨_, ⟨Y, ⟨m, ne⟩, y, q, rfl⟩, nt y hy x hx ((of_decide_eq_true t').trans t.symm), by rw [e]⟩
end WalkPrivacy.WalkResults
