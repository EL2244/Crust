import Vrf.Qrom.Proof.Damp.Walk
import Quantum.Lift.Proof.Layers
import Quantum.Proof.UnrollSkel
/-! # From tables to games: damping, soundness of the finder's output, any group, and sizes -/
noncomputable section
namespace Vrf.Qrom.Damp
open Classical Common Matrix Quantum Quantum.Reset Quantum.Puncture Quantum.Phases
open Quantum.Textbook (M M_op M_shift pr pr_nonneg measure_keeps)
open scoped ENNReal
variable {Q G α β σ ε : Type} {R : Q → Type} {RG : G → Type} {S : Regs}

variable {I I' Q' α' : Type} {R' : Q' → Type} {L : Layer I R α I' R' α'} {E : Env Q' R'} {i : I'}
  {A : Attacker I Q R α} {o c : Q → Bool} {a : Q' → Bool} {k q d n : ℕ} {g' : Host L}
theorem val_finds (B : Over L (Option (Bool × Q × L.σ))) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Term.val E L.ν ⟨B.shadow i, finds fun b => .ofReal (if b then x else y)⟩ =
      .ofReal (x * chance L E i B (fun r => ∃ y, r = some (true, y)) + y * chance L E i B fun r => ∃ y, r = some (false, y)) := by
  rw [ENNReal.ofReal_add (mul_nonneg hx (Weak.chance_nonneg _ _)) (mul_nonneg hy (Weak.chance_nonneg _ _)), ENNReal.ofReal_mul hx,
    ENNReal.ofReal_mul hy, Puncture.chance, Puncture.chance, ← val_pr, ← val_pr]
  simp only [Term.val, avg, ← wsum_mul, ← wsum_add]
  refine tsum_congr fun r => congrArg _ ?_
  rcases r with _ | ⟨_ | _, r⟩ <;> simp [finds, Textbook.ind]
theorem any_find (B : Over L (Option (Bool × Q × L.σ))) : chance L E i B (· ≠ none) =
    chance L E i B (fun r => ∃ y, r = some (true, y)) + chance L E i B fun r => ∃ y, r = some (false, y) := by
  have := val_finds (E := E) (i := i) B zero_le_one zero_le_one
  rw [one_mul, one_mul, show (finds fun b => ENNReal.ofReal (if b then 1 else 1)) = Textbook.ind (· ≠ none) from
    funext fun r => by cases r <;> simp [finds, Textbook.ind], val_pr] at this
  exact (ENNReal.ofReal_eq_ofReal_iff (pr_nonneg _ _) (add_nonneg (pr_nonneg _ _) (pr_nonneg _ _))).1 this
theorem one_way (F : Fits L E A o c a k q d n) (tw : Twin L g' o a k) (X : ∀ v : A.S.V, v + v = 0) {J : ℕ} (hJ : Real.log d ≤ J) (P) :
    pr (E.law (L.run A.shadow i)) P - pr (E.law ((withHost L g').run A.shadow i)) P ≤
      (2 + Real.log d) * √(chance L E i (finder L A g' o d J) fun r => ∃ y, r = some (true, y)) +
        chance L E i (finder L A g' o d J) fun r => ∃ y, r = some (false, y) := by
  have l := log_nonneg d
  have f1 := Weak.chance_nonneg (E := E) (i := i) (finder L A g' o d J) fun r => ∃ y, r = some (true, y)
  have f0 := Weak.chance_nonneg (E := E) (i := i) (finder L A g' o d J) fun r => ∃ y, r = some (false, y)
  rw [← sub_le_iff_le_add]
  refine (le_of_all_t (u := (2 + Real.log d) / 2) (v := (2 + Real.log d) / 2 * chance L E i (finder L A g' o d J)
    fun r => ∃ y, r = some (true, y)) (by positivity) (by positivity) fun η hη => ?_).trans_eq ?_
  · let t : Term R' L.V := ⟨(finder L A g' o d J).shadow i, finds fun b => .ofReal (if b then (2 + Real.log d) / (2 * η) else 1)⟩
    have li := F.lift3 (full A i L.host P) (full A i g' P) t t 1 1 0 0 (.ofReal ((2 + Real.log d) / 2 * η)) fun E' S g e => by
      rw [at_full S S.pointwise, at_full S tw.1, at_finder S tw, add_zero, one_mul, one_mul, zero_mul, add_zero,
        ← psum_const (first L E' i g e) (.ofReal ((2 + Real.log d) / 2 * η)), ← wsum_add, ← wsum_add]
      simp only [pass_odds, Bool.false_eq_true, if_false, if_true, ENNReal.ofReal_one]
      exact wsum_le fun r _ => table (h := hosts L g') L.last X (S.counts.2 r.1.1) S.counts.1 hJ P hη
    rw [val_full F F.pointwise, val_full F tw.1, val_finds _ (by positivity) zero_le_one] at li
    have p0 := pr_nonneg (E.law ((withHost L g').run A.shadow i)) P
    simp (disch := positivity) only [add_zero, one_mul, zero_mul, ← ENNReal.ofReal_add] at li
    have := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 li
    rw [mul_div_right_comm, div_div]
    exact sub_le_iff_le_add.2 (sub_le_iff_le_add.2 (this.trans_eq (by ring)))
  · rw [← mul_assoc, Real.sqrt_mul (by positivity), Real.sqrt_mul_self (by positivity)]; ring
theorem pr_not {γ : Type} (p : PMF γ) (P : γ → Prop) : pr p (¬ P ·) = 1 - pr p P := by
  have := Weak.pr_rest p P (fun _ => False) fun _ u => u.elim
  simp only [not_false_eq_true, and_true] at this
  rw [show pr p (fun _ => False) = 0 by simp [pr]] at this; linarith
theorem damping : Damping := by
  intro I Q α I' Q' α' R R' L E i A o c a k q d n F h J P tw X hJ G
  have l := log_nonneg d
  have one : gap L E i A h P ≤ (2 + Real.log d) * √(G true) + G false := by
    have u := one_way (i := i) F tw X hJ P; have v := one_way (i := i) F tw X hJ (¬ P ·)
    rw [pr_not, pr_not] at v
    exact abs_sub_le_iff.2 ⟨u, by linarith⟩
  refine ⟨one, ?_⟩
  rw [any_find]
  change _ ≤ _ * √(G true + G false)
  have g1 : gap L E i A h P ≤ 1 := abs_sub_le_iff.2 ⟨by linarith [pr_le_one (E.law (L.run A.shadow i)) P, pr_nonneg (E.law ((withHost L h).run A.shadow i)) P],
    by linarith [pr_nonneg (E.law (L.run A.shadow i)) P, pr_le_one (E.law ((withHost L h).run A.shadow i)) P]⟩
  have t0 : 0 ≤ G true := Weak.chance_nonneg _ _
  have f0 : 0 ≤ G false := Weak.chance_nonneg _ _
  have f1 : G false ≤ 1 := Weak.chance_le_one _ _
  generalize G true = x, G false = y, gap L E i A h P = z at *
  generalize hm : 2 + Real.log d = m at *
  have m2 : 2 ≤ m := by linarith
  by_cases big : 1 ≤ m * √x
  · exact g1.trans (big.trans (by gcongr; linarith))
  · refine one.trans (abs_le_of_sq_le_sq' ?_ (by positivity)).2
    have : 0 ≤ m * √x := by positivity
    rw [mul_pow m, Real.sq_sqrt (by positivity), add_sq, mul_pow m, Real.sq_sqrt t0]
    nlinarith [mul_le_mul_of_nonneg_right (mul_le_mul m2 m2 zero_le_two (by linarith)) f0]

/-! ## The output is a point at which the hosts differ -/
section
variable {E : (y : G) → ε → PMF (RG y × ε)} {val : ε → Prog G RG S.V → S.V} {h : Bool → (x : Q) → σ → Prog G RG (R x × σ)}
theorem shadow_damp (T : Tables E val h o) (p : ℝ) {t : Tree S Q R α} {m q d n} (ht : t.Caps m (Law.Plain o · 1) q d n) (s ψ e) :
    ∀ r ∈ (lawWith E ((damp h o p t s).shadow ψ) e).support, ∀ y ∈ r.1, o y.2.1 ∧ differ E h y.2.1 y.2.2 r.2 := by
  induction t generalizing s ψ e q d n with
  | ret a => intro r hr y hy; cases (PMF.mem_support_pure_iff _ _).1 hr; cases hy
  | draw ω f ih =>
    intro r hr
    obtain ⟨b, hb, u⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    exact ih b (ht b hb) s ψ e r u
  | ask x f ih =>
    intro r hr
    rw [damp, shadow_after, lawWith_bind] at hr
    by_cases ox : o x
    · obtain ⟨r0, e0⟩ := T.sure false x s e ox
      obtain ⟨r1, e1⟩ := T.sure true x s e ox
      simp only [e0, PMF.pure_bind, if_pos ox, shadow_after, lawWith_bind, e1] at hr
      split_ifs at hr with u
      · exact ih _ (ht.2 _) _ _ _ r hr
      · cases (PMF.mem_support_pure_iff _ _).1 hr
        rintro _ ⟨⟩
        exact ⟨ox, by rw [differ, e0, e1]; exact fun v => u (congrArg (·.1.1) (pure_inj v))⟩
    · obtain ⟨b, -, u⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
      rw [if_neg ox] at u
      exact ih _ (ht.2 _) _ _ _ r u
  | act m op f ih =>
    intro r hr
    obtain ⟨b, -, u⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    exact ih b (ht.2 b) s _ e r u
  | layer l f t ih =>
    intro r hr
    obtain ⟨_, -, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    replace hr := (congrArg (r ∈ PMF.support ·) (lawWith_bind _ _ _)).mp hr
    obtain ⟨⟨v, e'⟩, -, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    obtain ⟨_, -, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    obtain ⟨j, -, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    match j with
    | 0 => exact ih ht.2.2.2 s _ e' r hr
    | 1 =>
      obtain ⟨j, -, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
      obtain ⟨x, ex, u, -⟩ := law_pick T s e' _ (marked (l := l) ht.1 (Finset.univ.filter fun z => (Fintype.equivFin _ z).castSucc = j).toList)
      simp only [shadow_after, lawWith_bind, ex, PMF.pure_bind] at hr
      cases (PMF.mem_support_pure_iff _ _).1 hr
      intro y hy
      obtain ⟨z, hz, rfl⟩ := Option.mem_map.1 hy
      exact ⟨marked ht.1 _ z (u z hz).1, (u z hz).2⟩
/-- The table that a still host holds in the state e. -/
def held' (E : (y : G) → ε → PMF (RG y × ε)) (e : ε) (y : G) : RG y := (E y e).support_nonempty.some.1
theorem law_fixed {mark : G → Bool} (hs : Still mark E) (e) : ∀ {f : Prog G RG β} {j}, Law.Plain mark f j →
    lawWith E f e = (fixed (held' E e) f).map (·, e)
  | .ret _, _, _ => by rw [fixed, PMF.pure_map]; rfl
  | .draw .., _, u => u.elim
  | .ask y f, _, u => by
    obtain ⟨r, er⟩ := hs y e u.1
    have : held' E e y = r := by
      have all : ∀ x ∈ (E y e).support, x.1 = r := fun x hx => by rw [er] at hx; cases (PMF.mem_support_pure_iff _ _).1 hx; rfl
      exact all _ (E y e).support_nonempty.some_mem
    rw [lawWith, fixed, er, PMF.pure_bind, this]; exact law_fixed hs e (u.2.2 r)
end
theorem differs : Differs := by
  intro I Q α I' Q' α' R R' L E i A o c a k q d n F h D J τ H t tw st r hr
  have T : Tables (S := A.S) H (fun _ _ => 0) (hosts L h) o := ⟨fun b x s e ox => by
    obtain ⟨f, u, ef⟩ := pointwise F.pointwise tw b x s ox
    obtain ⟨r, er⟩ := lawWith_plain st u e
    exact ⟨r, by rw [ef, lawWith_map, er, PMF.pure_map]⟩, tw.2, fun _ _ _ _ => rfl⟩
  obtain ⟨j, -, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
  replace hr := (congrArg (r ∈ PMF.support ·) ((congrArg (lawWith _ · t) (shadow_after _ _ _)).trans (lawWith_bind _ _ _))).mp hr
  obtain ⟨y, -, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
  exact shadow_damp T _ (F.counts.2 y.1.1) _ _ _ r hr
theorem output (S : Sits L E A o c a k q d n) (tw : Twin L g' o a k) (D J g e) :
    ∀ r ∈ (lawWith (tab E g) ((finder L A g' o D J).shadow i) e).support, ∀ y ∈ r.1,
      o y.2.1 ∧ differ (tab E g) (hosts L g') y.2.1 y.2.2 r.2 := 
  differs _ _ _ _ _ _ _ _ L E i A o c a k q d n S.fits g' D J _ _ e tw (still_tab E S.still g)
theorem hits : Hits := by
  intro I Q α I' Q' α' R R' L E i A o c a k q d n F h D J hit tw ag
  refine (ENNReal.ofReal_eq_ofReal_iff (pr_nonneg _ _) (pr_nonneg _ _)).1 ?_
  rw [← val_pr, ← val_pr]
  refine F.same _ _ fun E' S g e => tsum_support_congr _ fun r hr => ?_
  have u := output S tw D J g e r hr
  obtain ⟨_ | z, e'⟩ := r
  · simp [Textbook.ind]
  have : hit z.2.2 z.2.1 := by_contra fun v => (u z rfl).2 (congrArg (lawWith _ · e') (ag _ _ v).symm)
  simp [Textbook.ind, this]
theorem sound : Sound := by
  intro I Q α I' Q' α' R R' L E i A o c a k q d n F h D J w m tw pw hw
  refine (ENNReal.ofReal_eq_ofReal_iff (pr_nonneg _ _) (pr_nonneg _ _)).1 ?_
  rw [← val_pr, ← val_pr]
  refine F.same _ _ fun E' S g e => ?_
  refine (Quantum.mean_bind _ _ _ _ _).trans (tsum_support_congr _ fun r hr => ?_)
  have u := output S tw D J g e r hr
  obtain ⟨_ | z, e'⟩ := r
  · exact (mean_ret _ _ _ _).trans (by simp [Textbook.ind])
  obtain ⟨ox, df⟩ := u z rfl
  have st := still_tab E' S.still g
  have pl (b) : ∃ j, Law.Plain (Sum.elim a fun _ => true) (hosts L h b z.2.1 z.2.2) j := by
    obtain ⟨f, u, ef⟩ := pointwise S.pointwise tw b _ z.2.2 ox
    exact ⟨k, by rw [ef, plain_map]; exact u⟩
  rw [differ, law_fixed st _ (pl false).choose_spec, law_fixed st _ (pl true).choose_spec] at df
  have := hw (held' (tab E' g) e') _ _ ox fun v => df (congrArg _ v)
  simp only [Option.elim, Quantum.mean, law_fixed st _ (pw _ _), this, PMF.pure_map, tsum_pure_mul']
  simp [Textbook.ind]

/-! ## Any group, and sizes -/
theorem run_same {p p' : I → Prog Q R α} (u : ∀ j, SameOnTables o (p j) (p' j)) (hE : Tabled E a) {h : Host L}
    (hp : Law.Pointwise o (Sum.elim a fun _ => true) k h) (P) :
    pr (E.law ((withHost L h).run p i)) P = pr (E.law ((withHost L h).run p' i)) P := by
  let t (p : I → Prog Q R α) : Term R' L.V := ⟨L.first i >>= fun y => (p y.1).serve h y.2 >>= fun r => L.last r.1 r.2, Textbook.ind P⟩
  have same (E' : Env Q' R') (hs : Still a E'.answer) (g e) : (t p).at E' g e = (t p').at E' g e := by
    simp only [t, Term.at, Quantum.mean, bind_eq, lawWith_bind, lawWith_serve]
    congr! 6 with y
    rw [u]
    intro x z ox
    obtain ⟨f, v, ef⟩ := hp x z.1 ox
    obtain ⟨r, er⟩ := lawWith_plain (still_tab E' hs g) v z.2
    exact ⟨r, by simp only [ef, lawWith_map, er, PMF.pure_map]⟩
  have le (x y : Term R' L.V) (H : ∀ E', Still a E'.answer → ∀ g e, x.at E' g e = y.at E' g e) : x.val E L.ν ≤ y.val E L.ν := by
    simpa using liftMix hE L.ν {()} x (fun _ => y) (fun _ => 1) 0 0 fun E' hs g e => by simp [H E' hs]
  refine (ENNReal.ofReal_eq_ofReal_iff (pr_nonneg _ _) (pr_nonneg _ _)).1 ?_
  exact (val_pr E L.ν _ P).symm.trans ((le_antisymm (le _ _ same) (le _ _ fun E' hs g e => (same E' hs g e).symm)).trans (val_pr E L.ν _ P))
theorem anyGroup : AnyGroup := by
  intro I Q α I' Q' α' R R' L E i A o c a k q d n F V _ _ enc h J P tw X inj hJ B
  obtain ⟨m, same⟩ := Lifting.unrolls I Q V α R A o c enc 1 q d n inj F.counts
  have F' : Fits L E B o c a k (2 * q) (2 * d) n :=
    ⟨⟨m.1, fun j => (m.2 j).mono (fun _ u => u.plain) (by omega) (by omega) le_rfl⟩, F.pointwise, F.tabled⟩
  refine ⟨F', fun j => Unrolled.skel_unroll o enc _, le_trans (le_of_eq ?_) (damping _ _ _ _ _ _ _ _ L E i B o c a k _ _ n F' h J P tw X hJ).2⟩
  have u : pr (E.law (L.run A.shadow i)) P = pr (E.law (L.run B.shadow i)) P := run_same (L := L) (i := i) same F.tabled F.pointwise P
  rw [gap, gap, u, run_same (L := L) (i := i) same F.tabled tw.1 P]
theorem functions : Functions := by
  intro I X Y α A q d n D J P hA xor hJ
  have F : Fits (game D false α) .closed A (fun _ => true) (fun _ => true) (fun _ => true) 0 q d n :=
    ⟨hA, fun x w _ => ⟨.ret (D.F false w x), trivial, rfl⟩, tabled_still fun x => x.elim⟩
  have tw : Twin (game D false α) (game D true α).host (fun _ => true) (fun _ => true) 0 :=
    ⟨fun x w _ => ⟨.ret (D.F true w x), trivial, rfl⟩, fun _ _ u => (u rfl).elim⟩
  have := (damping _ _ _ _ _ _ _ _ _ _ () A _ _ _ _ _ _ _ F _ J (fun r => P r.1 r.2) tw xor hJ).2
  unfold Damp.gap at this
  rw [show withHost (game D false α) (game D true α).host = game D true α from rfl, law_game, law_game, abs_sub_comm,
    ← hits _ _ _ _ _ _ _ _ _ _ () A _ _ _ _ _ _ _ F _ d J (fun w x => D.F true w x ≠ D.F false w x) tw
      fun w x u => congrArg (fun y => Prog.ret (y, w)) (not_not.1 u)] at this
  exact this
theorem sizes : Sizes := by
  have e : Real.log (2 ^ 64 : ℕ) = 64 * Real.log 2 := by rw [Nat.cast_pow, Real.log_pow]; norm_num
  have a := Real.log_two_gt_d9; have b := Real.log_two_lt_d9
  rw [Sizes, e]; push_cast
  exact ⟨by linarith, by nlinarith, by nlinarith⟩
end Vrf.Qrom.Damp
