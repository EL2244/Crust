import Vrf.Transparency.Main.Cascade
import Vrf.Transparency.Witness.Toy
import Vrf.Math.Runs
/-! # Witnesses for the cascade -/
noncomputable section
namespace Vrf.Transparency.Cascade.Small
open Classical Vrf.Core Vrf.Math Function Toy Merkle Vrf.Core.System
open Common hiding right
open scoped ENNReal

/-! ## Presence and absence -/
/-- The value of `u` under the key `k` is `k + u`. If `lax` holds, each proof is accepted as its own value. -/
@[reducible] def sum (lax : Bool) : Verifier Empty Nothing := ⟨F8, F8, F8, F8, fun k u π => pure (some (if lax then π else k + u))⟩
abbrev T : Tree (List F8) F8 Bool (Free (List F8) F8 Bool) := free F8.bits
/-- A tree with the label 3, one rotation to the key 2 with the value `v`, and lookups of `x` that end at `y` and `y'`. -/
def moved (lax) (x v w y y' new : F8) : Run (sum lax) Bool (Free (List F8) F8 Bool) :=
  ⟨fun i => if i = 0 then [1] else [1, 2], fun i => if i = 0 then [(3, true)] else [(new, true)],
    fun i => if i = 0 then some (2, [(3, v, v)]) else none, x, 0, 1, ([(1, 1 + x, 1 + x)], T.path y T.bits [(3, true)]),
    ([(1, 1 + x, 1 + x), (2, w, w)], T.path y' T.bits [(new, true)])⟩
theorem passes {lax} {H : Point (sum lax) → F8} {x v w y y' new} (a : H (1, x, 1 + x) = y) (b : H (2, y, w) = y') (c : H (2, 3, v) = new) :
    (moved lax x v w y y' new).Passes H T := by
  have p (k a y) := Merkle.complete _ _ _ _ T k [a] y free_apart (List.nodup_singleton _)
  refine ⟨⟨fun i _ => by simp only [moved]; split <;> simp, fun i h => by rw [Nat.lt_one_iff.1 h]; nofun, fun i h r e => ?_⟩, zero_le_one,
    ⟨(p [1] _ y).2.1.trans a.symm, (p [1] _ y).1⟩, (p [1, 2] _ y').2.1.trans (by rw [← b, ← a]; rfl),
    (p [1, 2] _ y').1⟩
  obtain rfl := Nat.lt_one_iff.1 h
  obtain rfl := Option.some.inj e
  exact ⟨rfl, fun y => by simp [moved, find, eq_comm], fun y => by simp [moved, find, c, eq_comm], by simp [moved, find, c]⟩
theorem leaf (l : List (F8 × Bool)) (y) (nd : (l.map (·.1)).Nodup) : (T.path y T.bits l).leaf = (l.find? (·.1 = y)).map (·.2) :=
  (Merkle.complete _ _ _ _ T [] l y free_apart nd).2.2.trans (find_eq ..)
/-- An honest rotation passes, all values are accepted, and both lookups show the entry. -/
theorem honest : let o := moved false 2 1 1 3 1 1
    o.Passes (·.2.2) T ∧ (∀ c ∈ o.claims (·.2.2), (sum false).verify c.1.1 c.1.2.1 c.2 = pure (some c.1.2.2)) ∧
      o.a.2.leaf = some true ∧ o.a'.2.leaf = some true := by
  refine ⟨passes (by decide +kernel) rfl rfl, fun c m => congrArg (fun v => pure (some v)) ?_,
    (leaf _ _ (by simp)).trans (by decide +kernel), (leaf _ _ (by simp)).trans (by decide +kernel)⟩
  revert c; simp only [Run.claims, moved, walk, List.range_succ]; simp; decide +kernel
theorem wins {lax H} {o : Run (sum lax) Bool _} (E) (p : o.Passes H T) (v : ∀ c ∈ o.claims H, (if lax then c.2 else c.1.1 + c.1.2.1) = c.1.2.2)
    (n : ¬ o.Agrees) : forks H T E (pure o) = 1 := by
  refine Nizk.pr_one E (Hop.leaves_bind (P := Not) ?_ fun _ h => ⟨h, p, n⟩)
  generalize o.claims H = l at v
  induction l with
  | nil => exact id
  | cons c l ih =>
    exact Hop.leaves_bind (p := anyOf l _) (ih fun c m => v c (.tail _ m)) fun _ h (w : _ ∨ _) => w.elim (fun w => w (congrArg _ (v c (.head _)))) h
/-- With two values for one input the entry is lost at the rotation. -/
theorem fork_wins (E) : forks (·.2.2) T E (pure (moved true 2 1 4 3 4 1)) = 1 :=
  wins E (passes (by decide +kernel) rfl rfl) (by simp only [Run.claims, moved, walk, List.range_succ]; simp; try decide +kernel) fun h => by
    have := h.1 true ((leaf _ _ (by simp)).trans (by decide +kernel))
    exact absurd ((leaf _ _ (by simp)).symm.trans this) (by decide +kernel)
/-- With a hash that is constant under the new key, an absent name becomes present though the VRF is unique. -/
theorem collision_wins (E) : forks (S := sum false) (fun c => if c.1 = 2 then 0 else c.2.2) T E (pure (moved false 4 1 7 5 0 0)) = 1 :=
  wins E (passes (by decide +kernel) rfl rfl) (by simp only [Run.claims, moved, walk, List.range_succ]; simp; try decide +kernel) fun h => by
    have := h.2 fun i _ l => by rw [Nat.lt_one_iff.1 l]; nofun
    exact absurd ((leaf _ _ (by simp)).symm.trans (this.trans (leaf _ _ (by simp)))) (by decide +kernel)

/-! ## An ideal VRF -/
variable (U V : Type) [Fintype U] [Fintype V]
/-- The key is a uniform table, and a proof is the value. -/
@[reducible] def tabled [Nonempty V] : Scheme Empty Nothing :=
  { PK := Unit, In := U, Out := V, Proof := V, SK := U → V, Aux := Unit, Leak := Unit, keygen := ((), ·) <$> sample (unif _),
    eval := fun _ k u => pure (some (k u)), verify := fun _ _ v => pure (some v), prove := fun _ k u _ => pure ((some (k u), ()), k) }
variable {U V}
theorem closed_tabled : Quantum.Tabled Env.closed fun _ => true := Core.Proof.whole_tabled (Core.Proof.whole_fixed _) _
theorem tabled_hard [Nonempty V] (asked n) (A) : let one := (tabled U V).system ((tabled U V).lasting 1 false asked)
    one.chance .closed (one.predicts n) A ≤ n / Fintype.card V := by
  intro one
  let st (W : U → Option V) (k : U → V) (l : one.Log) : one.State := (fun _ => (), fun _ => (fun u => (W u).getD (k u), fun u => (W u).getD (k u)), l)
  have key (p : Prog _ (Two Nothing one.Reply) (List (one.Entry × V))) (W l) (i : ∀ u, W u ≠ none → ¬ Fresh l (0, u)) :
      mean (unif (U → V)) (fun k => fixed (fun _ => ()) (p.serve one.host (st W k l) >>= fun r => one.predicts n r.1 r.2) True) ≤
        n / Fintype.card V := by
    induction p generalizing W l with
    | ret a =>
      refine (mean_mono _ (g' := fun k => ind (∃ c ∈ (a.take n).toFinset, W c.1.2 = none ∧ k c.1.2 = c.2)) fun k _ => ?_).trans
        ((mean_ind_exists_le ..).trans ((Finset.sum_le_card_nsmul _ _ (Fintype.card V : ℝ≥0∞)⁻¹ fun c _ => ?_).trans ?_))
      · erw [fixed_anyOf _ _ (fun c => Fresh l c.1 ∧ some ((W c.1.2).getD (k c.1.2)) = some c.2) _ fun _ _ => rfl, ← mean_ind_true, mean_pure]
        refine ind_mono fun ⟨c, m, f, e⟩ => ?_
        have : W c.1.2 = none := by_contra fun h => i _ h (Subsingleton.elim c.1.1 0 ▸ f)
        exact ⟨c, List.mem_toFinset.2 m, this, by simpa [this] using e⟩
      · rw [← mean_unif_update c.1.2]
        refine mean_le _ fun k _ => (mean_mono _ fun v _ => ind_mono fun h => (update_self ..).symm.trans h.2).trans ?_
        rw [mean_ind_eq, unif_apply]
      · rw [nsmul_eq_mul, div_eq_mul_inv]; gcongr
        exact (List.toFinset_card_le _).trans (List.length_take_le ..)
    | draw d p ih =>
      simp only [Prog.serve, Prog.draw_seq, fixed, ← mean_ind_true, mean_bind] at ih ⊢
      rw [mean_comm]; exact mean_le _ fun b _ => ih b W l i
    | ask c p ih =>
      have read (u) (F : V → (U → Option V) → (U → V) → ℝ≥0∞) (e : ∀ v k, F v W (update k u v) = F v (update W u (some v)) k ∨ W u ≠ none)
          (h : ∀ v W', (∀ u', W' u' ≠ none → u' = u ∨ W u' ≠ none) → mean (unif _) (F v W') ≤ n / Fintype.card V) :
          mean (unif (U → V)) (fun k => F ((W u).getD (k u)) W k) ≤ n / Fintype.card V := by
        rcases w : W u with _ | v
        · rw [← mean_unif_update u, mean_comm]
          refine mean_le _ fun v _ => le_of_eq_of_le (mean_congr _ fun k _ => ?_) (h v (update W u (some v)) fun u' h => ?_)
          · simpa [w] using e v k
          · by_cases q : u' = u
            exacts [.inl q, .inr (by rwa [update_of_ne q] at h)]
        · exact h v W fun _ => .inr
      have same (u v k l) : st W (update k u v) l = st (update W u (some v)) k l ∨ W u ≠ none := by
        refine (Classical.em (W u = none)).imp_left fun w => ?_
        have : (fun u' => (W u').getD (update k u v u')) = fun u' => (update W u (some v) u').getD (k u') := funext fun u' => by
          by_cases q : u' = u <;> simp [q, w]
        simp only [st, this]
      rcases c with x | ⟨j, u⟩ | (⟨j, u, a⟩ | j) | q
      · exact x.elim
      · obtain rfl := Subsingleton.elim j 0
        exact read u (fun v W k => fixed _ ((p (some v)).serve one.host (st W k (⟨.output (0, u), some v⟩ :: l)) >>= _) True)
          (fun v k => (same u v k _).imp_left fun e => by rw [e]) fun v W' h => ih _ W' _ fun u' w f =>
            (h u' w).elim (fun q => (Core.Proof.fresh_output.1 f).2 (by rw [q])) fun w => i u' w (Core.Proof.fresh_output.1 f).1
      · obtain rfl := Subsingleton.elim j 0
        refine le_of_eq_of_le (mean_congr _ fun k _ => ?_) (read u (fun v W k => fixed (fun _ => ()) ((p (some v, ())).serve one.host
          (st W k (⟨.act (.prove 0 u a), (some v, ())⟩ :: l)) >>= fun r => one.predicts n r.1 r.2) True)
          (fun v k => (same u v k _).imp_left fun e => by rw [e]) fun v W' h => ih _ W' _ fun u' w f =>
            (h u' w).elim (fun q => f.1 ⟨_, List.suffix_refl _, .inr ⟨u, a, .head _, .inl q.symm⟩⟩) fun w =>
              i u' w (Core.Proof.fresh_act.1 f).1)
        simp only [Prog.serve, System.host, one, st, map_pure, update_eq_self]; rfl
      · exact ih _ W (⟨.act (.corrupt j), none⟩ :: l) fun u w f => i u w (Core.Proof.fresh_act.1 f).1
      · exact q.elim
  have := key (A fun _ => ()) (fun _ => none) [] fun _ h => absurd rfl h
  rw [System.chance, Env.closed, fixed_pr]
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) (le_trans (le_of_eq ?_) (this.trans_eq (by
    rw [ENNReal.ofReal_div_of_pos (by exact_mod_cast Fintype.card_pos), ENNReal.ofReal_natCast, ENNReal.ofReal_natCast])))
  simp only [← mean_ind_true]
  refine (mean_bind ..).trans (mean_congr _ fun k _ => ?_)
  have e {β : Type} (b : β) : (Fin.cons b Fin.elim0 : Fin 1 → β) = fun _ => b := funext fun i => by rw [Fin.fin_one_eq_zero i]; rfl
  change mean (fixed _ ((A fun i => ((Fin.cons ((), k) Fin.elim0 : Fin 1 → _) i).1).serve one.host (_, fun i =>
    (((Fin.cons ((), k) Fin.elim0 : Fin 1 → _) i).2, ((Fin.cons ((), k) Fin.elim0 : Fin 1 → _) i).2), []) >>= _)) ind = _
  rw [e]; rfl
/-- **The premises hold together.** For the ideal VRF, with the generation in the hash, the advantage is at most `2Nh/|V| + q²/|U|`. -/
theorem ideal [Nonempty U] [Nonempty V] (N) [NeZero N] (asked) (A : Attacker (tabled U V) N (Fin N)) (h n : ℕ) (hh : ∀ k, Law.Calls (· matches .hash _) (A k) h)
    (hn : ∀ k, Law.Calls (fun | .insert _ | .lookup .. | .challenge .. => true | _ => false) (A k) n) :
    let r b := real asked (fun j _ => j) (unif U) b A .closed
    |r false - r true| ≤ 2 * N * h / Fintype.card V + (h + 2 * n * N) ^ 2 / Fintype.card U := by
  have same {o o' : Calls (tabled U V) N (Fin N) → Bool} {k m} (h : Law.Calls o (A k) m) (e : ∀ c, o c = o' c) : Law.Calls o' (A k) m := funext e ▸ h
  have sp : Spread (unif U) (1 / Fintype.card U) := fun a => by simp
  have c : clash (S := tabled U V) (N := N) asked (fun j _ => j) .closed = 0 := Nizk.pr_zero _ (Hop.leaves_map _ fun _ => not_not.2 fun _ _ => id)
  refine (privacy _ _ _ _ N asked _ _ A _ _ h _ closed_tabled (fun _ _ _ => trivial) sp (fun k => same (hh k) fun c => by cases c <;> rfl)
    fun k b => (counts _ _ _ _ N asked _ (unif U) A k b true n h (same (hn k) fun c => by cases c <;> rfl)).1 (same (hh k) fun c => by cases c <;> rfl)).trans ?_
  have g b : gap asked (fun j _ => j) (unif U) b A .closed = 0 := Nizk.pr_zero _ (Hop.leaves_bind (Hop.leaves_true _) fun _ _ =>
    Hop.leaves_bind (Hop.leaves_true _) fun _ _ => Core.Proof.Lone.leaves_anyOf _ fun _ => nofun)
  rw [c, add_zero]
  refine add_le_add ((Finset.sum_le_sum fun b _ => add_le_add (Finset.sum_le_sum fun t _ => tabled_hard asked h _) (g b).le).trans_eq ?_)
    (by push_cast; rw [mul_one_div])
  simp; ring

/-! ## Broken schemes, and the rules of the game -/
/-- Each input has the value `v`, or a gap. -/
@[reducible] def known (v : Option Unit) : Scheme Empty Nothing :=
  { PK := Unit, In := Fin 16, Out := Unit, Proof := Unit, SK := Unit, Aux := Unit, Leak := Unit, keygen := pure ((), ()),
    eval := fun _ _ _ => pure v, verify := fun _ _ _ => pure v, prove := fun _ _ _ _ => pure ((some (), ()), ()) }
/-- Challenge two names, and hash the first. -/
def tests (v) : Attacker (known v) 1 Unit := fun _ => do
  let y : Option (Fin 16) ← call (Call.challenge 0 1); let y' : Fin 16 ← call (Call.hash ((), 0, v)); pure (y = some y')
/-- **The terms for prediction and for gaps are needed.** With two labels of 16 values the attacker gains 15/16, and `q² γ` is 1/4. With
a public value no gap occurs, and with a gap the predictors have no guess. -/
theorem broken (v asked) : let r b := real asked (fun _ => id) (unif (Fin 16)) b (tests v) .closed
    r false - r true = 15 / 16 ∧ (∀ k b, Law.Calls (hashes asked) (run asked (fun _ => id) k b (tests v)) 2) ∧
    clash (S := known v) (N := 1) asked (fun _ => id) .closed = 0 ∧
    (v ≠ none → ∀ b, gap asked (fun _ => id) (unif (Fin 16)) b (tests v) .closed = 0) ∧
    (v = none → ∀ k b, Leaves (·.2.hashed.filterMap (·.2.2) = []) (run asked (fun _ => id) k b (tests v))) := by
  have agree (y : Fin 16) : mean (unif (Fin 16)) (fun y' => ind (y = y')) = 16⁻¹ := by
    simp only [eq_comm (a := y)]; exact (mean_ind_eq ..).trans (by simp)
  have e k b : run asked (fun _ => id) k b (tests v) = (do
      let y : Fin 16 ← call (Sum.inr (0, if b then 1 else 0)); let y' : Fin 16 ← call (Sum.inl (Sum.inr ((), 0, v)))
      pure (some y = some y', ⟨0, [y], [], [], [0, 1], [], some 0, [((), 0, v)], [(0, if b then 1 else 0)]⟩)) := by
    simp only [run, tests, serve_seq, serve_call, front]
    simp [chain, last, Core.left, Core.right]; rfl
  refine ⟨?_, fun k b => e k b ▸ ⟨one_le_two, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩,
    Nizk.pr_zero _ (Hop.leaves_map _ fun _ => not_not.2 fun _ _ _ => Subsingleton.elim ..), fun h b => Nizk.pr_zero _
      (Hop.leaves_bind (Hop.leaves_true _) fun _ _ => Hop.leaves_bind (Hop.leaves_true _) fun _ _ =>
        Core.Proof.Lone.leaves_anyOf _ fun _ => h), fun h k b => e k b ▸ fun _ _ => by subst h; rfl⟩
  have w (b) (y : (Fin 1 → Unit) × (Fin 1 → Unit × Unit)) : mean (lawWith (world (fun _ => id) (unif (Fin 16)) (fun _ => ()) y.1
      (Keys (known v) 1 asked).bare.host false) (run asked (fun _ => id) y.1 b (tests v)) (y, fun _ => none)) (fun r => ind r.1.1) =
      if b then 16⁻¹ else 1 := by
    have o (e s) : fixed (fun _ => ()) (bh (S := known v) (N := 1) (asked := asked) (.inr (.output e)) s) = .pure (v, s) := rfl
    change mean (lawWith (world _ _ _ _ bh false) _ _) _ = _
    have a (u s P) : world (fun _ => id) (unif (Fin 16)) (fun _ => ()) y.1 (bh (S := known v) (N := 1) (asked := asked)) false (.inr (0, u)) (s, P) =
        ((P ((), u, v)).elim (unif _) .pure).map fun z => (z, s, put P ((), u, v) z) := by
      simp only [world, back, step, ask, Core.left, Core.right, via_call, lawWith_seq, lawWith_call, under, flat, o, ro_eq,
        lawWith_map, lawWith_sample, lawWith_pure, PMF.pure_map, PMF.pure_bind, Option.elim, Bool.false_eq_true, if_false]
      simp only [PMF.map_comp, PMF.bind_map, PMF.map_bind, comp_def, PMF.pure_map]; rfl
    have a' (z s P) : world (fun _ => id) (unif (Fin 16)) (fun _ => ()) y.1 (bh (S := known v) (N := 1) (asked := asked)) false (.inl (.inr z)) (s, P) =
        ((P z).elim (unif _) .pure).map fun w => (w, s, put P z w) := by
      simp only [world, back, lawWith_call, under, flat, ro_eq, lawWith_map, PMF.map_comp]; rfl
    rw [e]
    erw [mean_lawWith_call_seq, a, mean_map]
    refine (mean_congr _ fun z _ => ?_).trans (mean_const ..)
    erw [mean_lawWith_call_seq, a', mean_map]
    refine (mean_congr _ (g' := fun a => ind (some z = some a)) fun _ _ => by erw [mean_lawWith_pure]).trans ?_
    cases b <;> simp [put_ne, agree, ind_pos]
  simp only [real, System.real, Env.closed, fixed_pr]
  rw [fixed_real, fixed_real]
  simp only [w, mean_const]
  norm_num
/-- **The rules.** After a challenge its names and its key are refused, and another name is answered. -/
theorem rules (v asked k b) : Leaves (·.1) (run (N := 2) asked (fun _ => id) k b (fun _ => do
    let y ← call (Call.challenge 0 1); let s ← call (Call.steal 0); let l ← call (Call.lookup 1 fun _ => ()); let i ← call (Call.insert 0)
    let l' ← call (Call.lookup 2 fun _ => ()); let c ← call (Call.challenge 2 3)
    pure (y ≠ none ∧ s = none ∧ l = none ∧ i = none ∧ l' ≠ none ∧ c = none) : Attacker (known v) 2 Unit)) := by
  simp [run, front, chain, step, ask, Core.left, Core.right, call, Prog.serve, Prog.via, Prog.bind_eq, Prog.bind, Prog.map_eq, Leaves, Prog.pure_eq]
/-- **The check of Lemma 2 passes.** Insert a name, steal the key and hash the name with its value: the simulator shows the label that
it drew before it knew the name. -/
theorem theft (v asked) : (Keys (known v) 1 asked).real .closed (simulated asked (fun _ => id) (unif (Fin 16)) fun _ => do
    let y : Option (Fin 16) ← call (Call.insert 0); let s ← call (Call.steal 0); let y' : Fin 16 ← call (Call.hash ((), 0, v))
    pure (s ≠ none ∧ y = some y')) = 1 := by
  refine Nizk.pr_one _ ?_
  simp [System.bare, Quantum.Code.run, each, simulated, aside, leaks, simulator, learn, patched, chain, last, ask, Core.left, Core.right, call,
    sample, Prog.serve, Prog.via, Prog.bind_eq, Prog.bind, Prog.map_eq, Leaves, Prog.pure_eq, keeps]
end Vrf.Transparency.Cascade.Small
