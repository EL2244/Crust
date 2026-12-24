import PayingToy.CloserProgram
import Join.LogBound
/-! The block prover's log: all first rounds stand on one root, so without a pair of digests any accepted run has the prover's list and first oracle. -/
open Finset Module Classical Polynomial
open scoped NNReal
set_option linter.unusedSectionVars false
set_option linter.deprecated false
namespace LoggedLedger
open TapeTheorems Seal BlockRowFolds PolyMultLevels PolyMultLevels.Iop Wp
section
variable {O Bk Wd X A Lb Lab : Type} {N : ℕ∞} [Fintype A] [Fintype Lab] {tm : X → Tm3 Lb} {it : Function.Injective tm} {ν : Law A} {lab : A → Lab} {unif}
variable (it ν lab unif) in
/-- All calls of rounds lead back; those of a first round to the list x0 and the first root of rs. -/
def Sq.First (x0 : Option X) (tb : Sq Lb Wd Bk Lab → Option A) (rs : List Lab) : Prop := ∀ i g st d m a, tb (.round i g st d m) = some a →
  ∃ l r x, Sq.Back tm ((Sq.wires Wd Bk it ν lab unif).gr tb) st l r (x, []) ∧ (l = none → x = x0 ∧ ∃ k, r = [k] ∧ rs.head? = some k)
theorem Sq.First.grow {x0 tr tb rs} (h : Sq.First (Wd := Wd) (Bk := Bk) it ν lab unif x0 tr rs) {S} (e : Ext S tr tb) (t : List Lab)
    (n : ∀ i g st d m, S (.round i g st d m) → ∃ l r x, Sq.Back tm ((Sq.wires Wd Bk it ν lab unif).gr tb) st l r (x, []) ∧
      (l = none → x = x0 ∧ ∃ k, r = [k] ∧ (rs ++ t).head? = some k)) : Sq.First it ν lab unif x0 tb (rs ++ t) := fun i g st d m a u => by
  by_cases s : S (.round i g st d m)
  · exact n _ _ _ _ _ s
  obtain ⟨l, r, x, b, c⟩ := h i g st d m a ((e.2 _ s).symm.trans u)
  exact ⟨l, r, x, (b.reach (t := fun _ => True) ((Sq.wires Wd Bk it ν lab unif).gr_le e) trivial).1, fun z => (c z).imp_right (.imp fun k y =>
    ⟨y.1, by rw [List.head?_append, y.2]; rfl⟩)⟩
variable {π0 : Iop ℕ (List Bk) O} {f0} {good : O → List (ℕ → List Bk) → Prop} {L b j : ℕ} (bd : ∀ o Us, good o Us → ∀ U ∈ Us, ∀ q, (U q).length ≤ L)
  {Tc : ℕ} (hc : 2 ^ 32 * (L + 1) - 1 ≤ Tc) (x0 : Option X)
include bd hc
/-- Closes.reach, with the oracles under the roots and First. -/
theorem Closes.reach' (π : Iop ℕ (List Bk) O) : let V := Sq.wires (List Wd) Bk it ν lab unif; let op := fun tb => V.Opens (V.gr tb)
    ∀ f Us rs pre (r : Option Lab) l p st x n (tr : V.Tab), Closes N good π Us r.isSome → Fast N ν b π f pre → Rnds π n →
    List.Forall₂ (fun k U => ∀ q < 2 ^ 32, op tr k q (U q)) rs Us → V.Chain π0 f0 tr (op tr) l p → Sq.Back tm (V.gr tr) st l [] (x, []) →
    (∀ i < n, ∀ g st d m, tr (.round i g st d m) = none) → Sq.First it ν lab unif x0 tr rs →
    (l = none → x = x0 ∧ rs = r.toList ∧ (r = none → ∃ k, π = .commit k)) →
    (∀ tb, Ext (fun _ => True) tr tb → ∀ s, s.1 = x → pre <+: s.2.flatten →
      (∀ a p' rt, (∀ k ∈ r, rt = k) → Step (op tb) s rt a p' π f rs → Step (op tb) s rt a p' p.1 p.2.1 p.2.2) ∧
      (r = none → ∀ o, Ends (op tb) s rs o π f → Ends (op tb) s p.2.2 o p.1 p.2.1)) →
    Wp.Reach (fun _ => ν) (fun _ => True) tr (n * (Tc + 1 + 2 ^ (b + 1 + j)) + bif r.isSome then 0 else Tc) (n / 2 ^ j)
      fun tb => ∃ o rs Us, V.Holds π0 f0 tb o rs ∧ good o Us ∧ ∃ rs, List.Forall₂ (fun k U => ∀ q < 2 ^ 32, op tb k q (U q)) rs Us ∧
        Sq.First it ν lab unif x0 tb rs := by
  intro V op
  induction π with
  | done o => exact fun _ _ _ pre r _ _ _ x _ tr w _ _ t c _ _ J _ k => (Wp.Reach.here ⟨o, _, _, ⟨_, _, (x, [pre]), c,
      (k _ (.refl _) _ rfl (by simp)).2 (by simpa using w.1) o rfl, rfl⟩, w.2, _, t, J⟩).le (Nat.zero_le _) (by positivity)
  | send _ _ ih =>
    rintro f Us rs pre r l p st x n tr ⟨m, w⟩ y rn t c bk fr J h0 k
    obtain ⟨ws, u, y⟩ := y m
    exact ih m _ _ _ _ _ _ _ _ _ _ _ w y (rn m) t c bk fr J (fun e => ⟨(h0 e).1, (h0 e).2.1, fun z => ((h0 e).2.2 z).elim nofun⟩)
      fun tb g s e v => (k tb g s e ((List.prefix_append _ _).trans v)).imp
      (fun k a p' rt e z => k a p' rt e ⟨m, u s v, z⟩) fun k e o z => k e o ⟨m, u s v, z⟩
  | commit _ ih =>
    rintro f Us rs pre (_ | r) l p st x n tr ⟨ng, U, ne, w⟩ y rn t c bk fr J h0 k <;> cases ng
    obtain ⟨o, Us', g1, g2⟩ := w.pre
    refine (((Sq.grown (it := it) (lab := lab) (unif := unif) st (fun q => ⟨ne q, bd _ _ g1 U (g2.subset (by simp)) q⟩) 32 0 tr).le hc le_rfl).bind (fun _ _ => trivial)
      (by positivity) fun tb g ⟨rt, o⟩ => ih _ _ _ _ (some rt) _ _ _ _ _ tb w y rn (List.rel_append (t.imp fun _ _ z q h => V.op_le g _ _ _ (z q h))
        (.cons (fun q h => o q (Nat.div_eq_of_lt h)) .nil)) (c.grow g) (bk.reach (t := fun _ => True) (V.gr_le g) trivial).1
        (fun i h _ _ _ _ => (g.2 _ fun z => z _ _ _ _ _ rfl).trans (fr i h _ _ _ _)) (J.grow g _ fun _ _ _ _ _ z => absurd rfl (z _ _ _ _ _))
        (fun e => ⟨(h0 e).1, congrArg (· ++ [rt]) (h0 e).2.1, nofun⟩) fun tb' g' s e v =>
      ⟨fun a p' _ h z => (k tb' ((g.mono fun _ _ => trivial).trans g') s e v).1 a p' _ nofun (h rt rfl ▸ z), nofun⟩).le (Nat.add_comm _ _).le (zero_add _).le
  | read i q _ ih =>
    rintro f Us rs pre r l p st x n tr ⟨lt, U, e, w⟩ y rn t c bk fr J h0 k
    obtain ⟨jl, rfl⟩ := List.getElem?_eq_some_iff.1 e
    have jr := t.length_eq ▸ jl
    have o := t.get jr jl q lt
    exact ih _ _ _ _ _ _ _ _ _ _ _ _ w (y _) (rn _) t c bk fr J (fun e => ⟨(h0 e).1, (h0 e).2.1, fun z => ((h0 e).2.2 z).elim nofun⟩)
      fun tb g s e v => (k tb g s e v).imp
      (fun k a p' rt e z => k a p' rt e ⟨_, _, List.getElem?_eq_getElem jr, V.op_le g _ _ _ o, z⟩)
      fun k e o' z => k e o' ⟨_, _, List.getElem?_eq_getElem jr, V.op_le g _ _ _ o, z⟩
  | coin _ _ nx ih =>
    rintro f Us rs pre r l p st x (_ | n) tr w y rn t c bk fr J h0 k
    · exact absurd rn.1 (lt_irrefl _)
    have s1 : Wp.Reach (fun _ => ν) Sq.Quiet tr 1 0 fun tb => ∃ st, Sq.Back tm (V.gr tb) st l r.toList (x, []) := by
      cases r with
      | none => exact (Wp.Reach.here ⟨_, bk⟩).le zero_le_one le_rfl
      | some rt =>
        exact Wp.Reach.ask (.root 0 st rt 0) nofun le_rfl fun tb a g z => Wp.Reach.here ⟨_, .root ⟨a, z, rfl⟩ (bk.reach (t := fun _ => True) (V.gr_le g) trivial).1⟩
    refine (s1.bind (fun _ _ => trivial) (by positivity) fun t1 g1 ⟨st, bk⟩ => (Wp.Reach.grind (b + 1) j (Sq.round n 0 st pre) (fun _ a => f.1 a ≠ none)
      (fun _ _ _ _ e => (Sq.round.inj e).2.2.2.2) (fun _ _ => (g1.2 _ fun z => z _ _ _ _ _ rfl).trans (fr n n.lt_succ_self _ _ _ _))
      fun _ _ => y.1 w.1).bind (fun _ _ => trivial) (by positivity : (0 : ℝ) ≤ n / 2 ^ j) fun t2 g2 ⟨m, _, a, z, e⟩ => ?_).le
      (n := 1 + (2 ^ (b + 1 + j) + (n * (Tc + 1 + 2 ^ (b + 1 + j)) + Tc))) (by rw [Nat.succ_mul]; omega)
      (by push_cast; rw [add_div]; linarith)
    obtain ⟨d, e⟩ := Option.ne_none_iff_exists'.1 e
    have g : Ext (fun _ => True) tr t2 := (g1.mono fun _ _ => trivial).trans (g2.mono fun _ _ => trivial)
    have bk2 := (bk.reach (t := fun _ => True) (V.gr_le g2) trivial).1
    have J2 : Sq.First it ν lab unif x0 t2 (rs ++ [] ++ []) := (J.grow g1 [] fun _ _ _ _ _ z => absurd rfl (z _ _ _ _ _)).grow g2 [] (by
      rintro _ _ _ _ _ ⟨_, -, e⟩
      cases e
      refine ⟨_, _, _, bk2, fun e => ⟨(h0 e).1, ?_⟩⟩
      obtain ⟨-, rfl, u⟩ := h0 e
      cases r with
      | none => exact (u rfl).elim nofun
      | some rt => exact ⟨rt, rfl, rfl⟩)
    replace J2 : Sq.First it ν lab unif x0 t2 rs := (List.append_nil rs) ▸ (List.append_nil (rs ++ [])) ▸ J2
    refine ih d _ _ _ _ none _ ⟨nx d, f.2 d, rs⟩ _ none n t2 (w.2 d) (y.2 d) (rn.2 d) (t.imp fun _ _ z q h => V.op_le g _ _ _ (z q h))
      ((c.grow g).step (.mk bk2) z ((k t2 g _ rfl (by simp)).1 _ _ _
      (by rintro _ rfl; rfl) ⟨d, e, rfl⟩)) (.rnd ⟨_, z, rfl⟩) (fun i h _ _ _ _ => (g2.2 _ ?_).trans ((g1.2 _ fun z => z _ _ _ _ _ rfl).trans
        (fr i (by omega) _ _ _ _))) J2 nofun fun _ _ _ _ _ => ⟨fun _ _ _ _ => id, fun _ _ => id⟩
    rintro ⟨_, -, e⟩
    exact h.ne (Sq.round.inj e).1
end
section
variable {O Pos Col Str A Lab : Type} {op : Lab → Pos → Col → Prop} {s : Str} {G : O → Prop}
theorem step_all {rt} {a : A} {p} (π : Iop Pos Col O) : ∀ {f rs}, Step op s rt a p π f rs → IAll G π → IAll G p.1 ∧ rs <+: p.2.2 := by
  induction π with
  | done => exact False.elim
  | send _ _ ih => exact fun ⟨m, _, y⟩ h => ih m y (h m)
  | coin => rintro _ _ ⟨c, -, rfl⟩ h; exact ⟨h c, List.prefix_rfl⟩
  | commit _ ih => exact fun y h => (ih y h).imp_right (List.prefix_append _ _).trans
  | read _ _ _ ih => exact fun ⟨_, c, _, _, z⟩ h => ih c z (h c)
theorem ends_all {rs o} (π : Iop Pos Col O) : ∀ {f : π.Format Str A}, Ends op s rs o π f → IAll G π → G o := by
  induction π with
  | done => exact fun (e : _ = o) h => e ▸ h
  | send _ _ ih => exact fun ⟨m, _, y⟩ h => ih m y (h m)
  | coin => exact False.elim
  | commit => exact False.elim
  | read _ _ _ ih => exact fun ⟨_, c, _, _, z⟩ h => ih c z (h c)
theorem step_commit {rt} {a : A} {p} {π : Iop Pos Col O} (e : ∃ k, π = .commit k) {f rs} (y : Step op s rt a p π f rs) (h : IAll G π) :
    IAll G p.1 ∧ rs ++ [rt] <+: p.2.2 := by
  obtain ⟨k, rfl⟩ := e
  exact step_all k y h
theorem ends_commit {rs o} {π : Iop Pos Col O} (e : ∃ k, π = .commit k) {f : π.Format Str A} : ¬ Ends op s rs o π f := by
  obtain ⟨k, rfl⟩ := e
  exact id
end
/-- Without a pair of digests, a run has the first root and ends on a path of the verifier of x. -/
theorem Sq.First.holds {O Bk Wd X A Lb Lab : Type} [Fintype A] [Fintype Lab] {tm : X → Tm3 Lb} {it : Function.Injective tm} {ν : Law A} {lab : A → Lab} {unif}
    {on : X → Iop ℕ (List Bk) O} {f} {x tb rs} (h : Sq.First (Wd := Wd) it ν lab unif (some x) tb rs) (b : Bij ((Sq.wires Wd Bk it ν lab unif).gr tb))
    (cm : ∀ x, ∃ k, on x = .commit k) {G} (g : IAll G (on x)) {o rs'} (u : (Sq.wires Wd Bk it ν lab unif).Holds (.send X on) (Prod.fst, f) tb o rs') :
    G o ∧ ∃ k, rs.head? = some k ∧ rs'.head? = some k := by
  obtain ⟨l, p, s, c, e, rfl⟩ := u
  have key : p = ⟨.send X on, (Prod.fst, f), []⟩ ∧ l = none ∨ IAll G p.1 ∧ ∃ k, rs.head? = some k ∧ [k] <+: p.2.2 := by
    clear e
    induction c with
    | init => exact .inl ⟨rfl, rfl⟩
    | @step l p w k s a p' _ y t z ih =>
      right
      rcases ih with ⟨rfl, rfl⟩ | ⟨u, k, v, w⟩
      swap
      · exact ⟨(step_all _ z u).1, k, v, w.trans (step_all _ z u).2⟩
      obtain ⟨y⟩ := y
      obtain ⟨_, _, _, y', q⟩ := h _ _ _ _ _ _ t
      obtain ⟨rfl, rfl, rfl⟩ := y.uniq it b y'
      obtain ⟨rfl, k, rfl, v⟩ := q rfl
      obtain ⟨_, ⟨⟩, z⟩ := z
      exact ⟨(step_commit (cm x) z g).1, k, v, (step_commit (cm x) z g).2⟩
  rcases key with ⟨rfl, -⟩ | ⟨u, k, v, t, w⟩
  · obtain ⟨x', -, e⟩ := e
    exact (ends_commit (cm x') e).elim
  · exact ⟨ends_all _ e u, k, v, w ▸ rfl⟩
namespace Wires
variable {A Pos Col Str R W O : Type} [Fintype A] [Inhabited Col] {V : Wires A Pos Col Str}
  {π : PolyMultLevels.Iop Pos Col R} {f : π.Format Str A} {ε : ℝ} {good : R × List (Pos → Col) → Prop}
  (μ : W → Law A) (em : V.W ↪ W) (law : ∀ w, μ (em w) = V.ν) (e0 : 0 ≤ ε)
include law e0
/-- The invariant of the log lasts, but for ε a call and pairs of digests. -/
theorem inv_step {S} (p : Wp W A O) : ∀ tr n seen, p.Within S n →
    p.val μ (fun t _ => ind (¬ ∃ seen, V.Inv π f ε good seen (t ∘ em))) tr ≤
      ind (¬ V.Inv π f ε good seen (tr ∘ em)) + (n * ε + (n * seen.length + 2 * n ^ 2 + n) / Fintype.card V.Lab) := by
  induction p with
  | done o => exact fun _ _ _ _ => (ind_mono fun y i => y ⟨_, i⟩).trans (le_add_of_nonneg_right (by positivity))
  | coin _ ν _ ih => exact fun _ _ _ x => ν.E_le fun i => ih i _ _ _ (x i)
  | ask w nx ih =>
    intro tr n seen ⟨_, n0, x⟩
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero n0.ne'
    have up : (n : ℝ) * ε + ((n : ℝ) * seen.length + 2 * n ^ 2 + n) / Fintype.card V.Lab ≤
        (n + 1 : ℕ) * ε + ((n + 1 : ℕ) * seen.length + 2 * (n + 1 : ℕ) ^ 2 + (n + 1 : ℕ)) / Fintype.card V.Lab := by gcongr <;> omega
    rw [Wp.val]
    cases e : tr w with
    | some a => exact (ih a _ _ seen (x a)).trans (add_le_add le_rfl up)
    | none =>
      by_cases r : ∃ u, em u = w
      swap
      · refine Law.E_le _ fun a => ?_
        have q := Function.update_comp_eq_of_forall_ne tr (some a) fun u y => r ⟨u, y⟩
        exact (ih a _ _ seen (x a)).trans (q.symm ▸ add_le_add le_rfl up)
      obtain ⟨u, rfl⟩ := r
      have q := fun a => Function.update_comp_eq_of_injective tr em.injective u (some a)
      have l : ((V.flds u ++ seen).length : ℝ) ≤ seen.length + 3 := by
        have := V.three u
        exact_mod_cast (by rw [List.length_append]; omega : (V.flds u ++ seen).length ≤ seen.length + 3)
      have i : V.ν.P (fun a => ¬ V.Inv π f ε good (V.lab a :: (V.flds u ++ seen)) (Function.update (tr ∘ em) u (some a))) ≤
          ind (¬ V.Inv π f ε good seen (tr ∘ em)) + (ε + (seen.length + 3) / Fintype.card V.Lab) := by
        by_cases i : V.Inv π f ε good seen (tr ∘ em)
        · rw [ind_neg (not_not.mpr i), zero_add]; exact (i.fresh e0 e).trans (by gcongr)
        · rw [ind_pos i]; exact (Law.P_le_one _ _).trans (le_add_of_nonneg_right (by positivity))
      rw [Option.elim_none, law]
      refine (Law.E_mono _ (g := fun a => ind (¬ V.Inv π f ε good (V.lab a :: (V.flds u ++ seen)) (Function.update (tr ∘ em) u (some a))) +
        (n * ε + (n * (seen.length + 4) + 2 * n ^ 2 + n) / Fintype.card V.Lab)) fun a => ?_).trans ?_
      · refine (ih a _ n (V.lab a :: (V.flds u ++ seen)) (x a)).trans ?_
        have : ((V.lab a :: (V.flds u ++ seen)).length : ℝ) ≤ seen.length + 4 := by rw [List.length_cons]; push_cast; linarith
        rw [q]
        gcongr
      · rw [Law.E_add, Law.E_const]
        refine (add_le_add i le_rfl).trans (le_of_eq ?_)
        push_cast; ring
/-- A program from the empty table also ends in the invariant. -/
theorem reach_inv (safe : Safe V.ν ε good π f []) {S n δ Q} (h : Wp.Reach μ S (fun _ => none) n δ Q) :
    Wp.Reach μ S (fun _ => none) n (δ + (n * ε + (2 * n ^ 2 + n) / Fintype.card V.Lab)) fun tb => Q tb ∧ ∃ seen, V.Inv π f ε good seen (tb ∘ em) := by
  obtain ⟨p, a, b⟩ := h
  have c := inv_step (π := π) (f := f) (good := good) μ em law e0 p (fun _ => none) n [] a
  rw [ind_neg (p := ¬ V.Inv π f ε good [] ((fun _ => none) ∘ em)) (not_not.mpr (start safe)), zero_add, List.length_nil, Nat.cast_zero, mul_zero, zero_add] at c
  refine ⟨p, a, (Wp.val_le_val μ (k' := fun tb _ => ind (¬ Q tb) + 1 * ind (¬ ∃ seen, V.Inv π f ε good seen (tb ∘ em))) (fun tb _ => ?_) p _).trans ?_⟩
  · unfold ind; split_ifs <;> first | tauto | norm_num
  · rw [Wp.val_lin μ 1 (fun tb _ => ind (¬ Q tb))]; linarith
end Wires
end LoggedLedger
