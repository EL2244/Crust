import Vrf.Transparency.Quantum.Statement.PrimitiveHidden
import Vrf.Transparency.Quantum.Proof.Primitive.Whole
import Vrf.Transparency.Quantum.Proof.Histories
import Vrf.Transparency.Main.Ideal
import Vrf.Transparency.Proof.Hidden.Desk
/-! # Theorem 3 for an ideal permutation -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Vrf.Transparency.Post
open Classical Common Vrf.Nizk Vrf.Core Vrf.Qrom Fintype Anchored
variable {X K S F Sh C Sd A Pf Q : Type} {QA : Q → Type} [Field F] [AddCommGroup K] [AddCommGroup Sh] (inn out : K →+ F) (key : F → K)
  (short : F →+ Sh) (H : Anchored.Hash X S F C Sd) {n : ℕ}
local notation "Asks" => Prog ((Bool × F) ⊕ Q) (Two (fun _ => F) QA)
def enc (r : K) (x : F) : Asks F := .ask (.inl (true, x + inn r)) fun y => .ret (y + out r)
def chainSeals (p : Pk S F) : F → List (Opening K C) → Asks (List (F × F))
  | _, [] => pure []
  | y, o :: l => enc inn out o.r (H.points p y 1) >>= fun t => enc inn out o.r (H.points p y 4) >>= fun y' =>
      ((H.points p y 1, t) :: ·) <$> chainSeals p y' l
def seals (p : Pk S F) : Answer K S F C → Asks (List (F × F))
  | .absent _ => pure []
  | .present y _ chain past => (past.reverse.mapM fun a => (H.points a.1 a.2.1 1, ·) <$> enc inn out a.2.2.2.r (H.points a.1 a.2.1 1)) >>=
      fun l => (l ++ ·) <$> chainSeals inn out H p y chain
def openings : Answer K S F C → ℕ | .absent _ => 0 | .present _ _ chain past => chain.length + past.length
/-- The namer of Theorem 3, which rebuilds the seals by classical calls. -/
def boundBy (o : Fork X K S F Sh C A Pf n) : Asks (List (F × F)) :=
  seals inn out H (o.g o.j).pk o.a >>= fun l => (fun l' => (List.finRange (n + 1)).map
    (fun j => (H.seed ((o.g j).pk.odd, (o.g j).pk.seed), (o.g j).pk.c)) ++ (l ++ l')) <$> seals inn out H (o.g o.j').pk o.a'
theorem calls_seals (p : Pk S F) (a : Answer K S F C) : Law.Calls Sum.isLeft (seals (QA := QA) inn out H p a) (2 * openings a) := by
  have e r x : Law.Calls Sum.isLeft (enc (QA := QA) inn out r x) 1 := ⟨le_rfl, fun _ => trivial⟩
  have ch l : ∀ y, Law.Calls Sum.isLeft (chainSeals (QA := QA) inn out H p y l) (2 * l.length) := by
    induction l with
    | nil => exact fun _ => trivial
    | cons o l ih => exact fun y => Law.calls_mono (Hop.calls_add (e ..) fun _ => Hop.calls_add (e ..) fun _ => Law.calls_map.2 (ih _)) (by simp; omega)
  cases a; trivial
  exact Law.calls_mono (Hop.calls_add (calls_loop (fun _ => Law.calls_map.2 (e ..)) _) fun _ => Law.calls_map.2 (ch _ _)) (by simp [openings]; omega)
variable (π : Equiv.Perm F)
theorem fix_seals (x : X) (p : Pk S F) (a : Answer K S F C) : fix (both π) (seals (QA := QA) inn out H p a) =
    pure ((a.rebuilt (Ideal.cipher inn out key short π) H x p).map fun b => (H.points b.1.1 b.1.2.1 1, b.1.2.2.t)) := by
  have e r y : fix (both π) (enc (QA := QA) inn out r y) = pure ((Ideal.cipher inn out key short π).E r y) := rfl
  have ch l : ∀ y d, fix (both π) (chainSeals (QA := QA) inn out H p y l) =
      pure ((follow (Ideal.cipher inn out key short π) H x p y d l).1.map fun b => (H.points b.1.1 b.1.2.1 1, b.1.2.2.t)) := by
    induction l with
    | nil => exact fun _ _ => rfl
    | cons o l ih => intro y d; simp only [chainSeals, fix_bind, e, pure_bind, fix_map]; rw [ih]; rfl
  have mp {β γ} (f : β → γ) (l : List β) : (l.mapM fun a => (pure (f a) : Prog Q QA γ)) = pure (l.map f) := by
    induction l with
    | nil => rfl
    | cons a l ih => rw [List.mapM_cons, ih]; rfl
  rcases a with _ | ⟨y, d, chain, past⟩; rfl
  simp only [seals, fix_bind, fix_map]
  rw [fix, via_loop]
  have := e; simp only [fix] at this
  simp only [via_map, this, map_pure, ch chain y d, Answer.rebuilt, List.map_append, List.map_map]
  erw [mp]; rfl
theorem fix_boundBy (o : Fork X K S F Sh C A Pf n) :
    fix (both π) (boundBy (QA := QA) inn out H o) = pure (bound (Ideal.cipher inn out key short π) H o) := by
  simp only [boundBy, fix_bind, fix_map, fix_seals inn out key short H π o.x, pure_bind, map_pure, bound, seen, List.map_append, List.map_map]; rfl
theorem length_bound (c : Cipher K F Sh) (o : Fork X K S F Sh C A Pf n) : (bound c H o).length = n + 1 + (openings o.a + openings o.a') := by
  have ch (p) (l : List (Opening K C)) : ∀ y d, (follow c H o.x p y d l).1.length = l.length := by
    induction l with
    | nil => exact fun _ _ => rfl
    | cons a l ih => intro y d; simp [follow, ih]
  have r (p) (a : Answer K S F C) : (a.rebuilt c H o.x p).length = openings a := by cases a <;> simp [Answer.rebuilt, openings, ch, add_comm]
  simp [bound, seen, r]
theorem leaves_boundBy (o : Fork X K S F Sh C A Pf n) : Leaves (·.length = n + 1 + (openings o.a + openings o.a')) (boundBy (QA := QA) inn out H o) := by
  have ch (p) (l : List (Opening K C)) : ∀ y, Leaves (·.length = l.length) (chainSeals (QA := QA) inn out H p y l) := by
    induction l with
    | nil => exact fun _ => rfl
    | cons a l ih => exact fun y _ _ => leaves_map_iff.2 (leaves_mono (ih _) fun _ e => by simp [e])
  have r (p) (a : Answer K S F C) : Leaves (·.length = openings a) (seals (QA := QA) inn out H p a) := by
    cases a; rfl
    exact Hop.leaves_bind (Anchored.leaves_mapM (D := fun _ _ => True) (fun _ => Hop.leaves_true _) _) fun l e =>
      leaves_map_iff.2 (leaves_mono (ch _ _ _) fun _ e' => by simp [openings, e', ← e.length_eq, add_comm])
  exact Hop.leaves_bind (r _ _) fun l e => leaves_map_iff.2 (leaves_mono (r _ _) fun _ e' => by simp [e, e'])
theorem avg_ind {Ω : Type} [Fintype Ω] [Nonempty Ω] (p : Ω → Prop) : avg (fun ω => if p ω then 1 else 0) = mass (unif Ω) {ω | p ω} := by
  rw [mass, unif, PMF.toOuterMeasure_uniformOfFintype_apply, avg, ← Finset.sum_div]
  simp [Fintype.card_subtype]
theorem ideal_histories : IdealHistories := by
  intro X K S F Sh C Sd A Pf K' Z G N V R _ _ _ _ _ _ _ inn out key short κ H T Γ E E₀ ε n m q d h B c W op z hκ ker set ap ne hE h₀ hΓ cB lv
  have nn (x) : Nonempty (Two (Others R S F C A Sd) V x) :=
    let ⟨s, _⟩ := W.start.support_nonempty; let ⟨r, _⟩ := (W.answer x s).support_nonempty; ⟨r.1⟩
  have hop : op = openings := by funext a; cases a <;> rfl
  rw [hop] at lv
  have fx o π : Counted all o 1 q d h (Ideal.fixing π B) := fixing_eq π B ▸
    counted_via cB (fun x _ => by cases x; exacts [trivial, reads_call rfl fun _ => rfl]) fun _ hx => (hx rfl).elim
  let D := B >>= fun o => if openings o.a + openings o.a' ≤ m then boundBy inn out H o.toFork else pure []
  have cD : Counted all Sum.isLeft 1 q d (h + 2 * m) D :=
    ((counting.2.1 _ _ _ B _ _).2 1 q d h (Counted.fewer cB (fun _ _ => rfl) fun _ _ => rfl)).2.2.1 _ _ _ fun o => by
      split; swap; trivial
      exact Law.calls_mono (Hop.calls_add (calls_seals ..) fun _ => Law.calls_map.2 (calls_seals ..)) (by omega)
  have dbl := doublesKeyed F K _ _ inn out W 1 q d _ (n + 1 + m) κ D z hκ (Core.Proof.whole_tabled (Core.Proof.whole_beside
    (Core.Proof.whole_beside hE (Core.Proof.whole_random _)) h₀) _) cD (Hop.leaves_bind (Hop.leaves_true _) fun o _ => by
      split; swap; exact Nat.zero_le _
      exact leaves_mono (leaves_boundBy ..) fun _ e => by omega)
  have sm := (ideal_sums F K Sh inn out key short).2 z.block ker
  replace sm : avg (fun π => if ¬ (c π).Sums (2 ^ 40) (1 / 2 ^ 159) then 1 else 0) ≤ 1 / 2 ^ 2 ^ 40 := by
    refine le_trans (le_of_eq (Eq.trans ?_ (avg_ind _))) sm; congr!
  generalize (1 / 2 ^ 2 ^ 40 : ℝ) = tiny at sm ⊢
  have one π : Rooted.forks (c π) H T (Γ π) W (Ideal.fixing π B) (2 ^ 40) ≤ ε q d h +
      doubles (fun p k => Ideal.keyed inn out π k p.1 = p.2) W (Ideal.fixing π D) + work q d (h + n + 1) / 2 ^ 159 +
      (if ¬ (c π).Sums (2 ^ 40) (1 / 2 ^ 159) then 1 else 0) +
      W.Pr ((·.isSome) <$> collider (rootedClashes (c π) H T) (Sum.elim (Clash H) T.Holds) (Ideal.fixing π B)) := by
    have e0 : 0 ≤ ε q d h := le_trans ENNReal.toReal_nonneg ((hΓ π).1 Empty nofun (.fixed nofun) all
      (pure (.direct ⟨true, ne.some.1, 0, 0, 1, 0⟩ [], ne.some.2)) q d h (Core.Proof.whole_tabled (Core.Proof.whole_fixed _) _)
      (((counting.2.1 _ _ _ (pure _) _ _).2 0 0 0 0 (.classical (by trivial))).1 _ _ _ _ (by omega) (by omega) (by omega) (by omega)))
    split <;> rename_i s
    · have one' : Rooted.forks (c π) H T (Γ π) W (Ideal.fixing π B) (2 ^ 40) ≤ 1 := W.pr_le_one _
      have := work_nonneg q d (h + n + 1)
      have a : 0 ≤ doubles (fun p k => Ideal.keyed inn out π k p.1 = p.2) W (Ideal.fixing π D) := ENNReal.toReal_nonneg
      have b : 0 ≤ W.Pr ((·.isSome) <$> collider (rootedClashes (c π) H T) (Sum.elim (Clash H) T.Holds) (Ideal.fixing π B)) :=
        ENNReal.toReal_nonneg
      have w : 0 ≤ work q d (h + n + 1) / 2 ^ 159 := by positivity
      exact one'.trans (le_add_of_le_of_nonneg (le_add_of_nonneg_left (add_nonneg (add_nonneg e0 a) w)) b)
    have t := ((theorem3 X K S F Sh C Sd A Pf K' Z G N V R (c π) H T (Γ π) (.direct ⟨true, ne.some.1, 0, 0, 1, 0⟩ [], ne.some.2) E E₀ _ n _ q d h
      set (hΓ π).2 hE h₀ (by positivity) (not_not.1 s)).2 ap _ (fx _ π)).2 ε q d h (hΓ π).1 (fx _ π)
    have : doubles (gives (c π)) W ((bound (c π) H ·.toFork) <$> Ideal.fixing π B) ≤
        doubles (fun p k => Ideal.keyed inn out π k p.1 = p.2) W (Ideal.fixing π D) := by
      have e : fix (both π) D = (fun o => if openings o.a + openings o.a' ≤ m then bound (c π) H o.toFork else []) <$> fix (both π) B := by
        rw [fix_bind, ← bind_pure_comp]; congr 1; funext o; split; exacts [fix_boundBy .., rfl]
      simp only [doubles, fixing_eq, e, Functor.map_map]
      exact pr_mono_leaves W (leaves_mono (leaves_via lv _) fun o l => by rw [if_pos l]; exact id)
    rw [mul_one_div] at t
    linarith
  refine (avg_mono one).trans ?_
  simp only [avg_add, avg_const, Nat.cast_one, one_mul] at dbl ⊢
  exact add_le_add (add_le_add (add_le_add (add_le_add le_rfl dbl) le_rfl) sm) le_rfl
end Vrf.Transparency.Post
