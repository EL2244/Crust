import Vrf.Symmetric.AesSum.Proof.Probe
/-! # The quantum bound with tests of keys -/
noncomputable section
namespace Vrf.Symmetric.AesSum
open Classical Common Vrf.Core Function Vrf.Qrom
open scoped ENNReal
section
variable {Q Q' α β : Type} {R : Q → Type} {R' : Q' → Type}
theorem serve_unit (f : (x : Q) → Prog Q' R' (R x)) (p : Prog Q R α) :
    (p.serve (fun x (s : Unit) => (·, s) <$> f x) () >>= fun r => pure r.1) = p.via f := by
  induction p with
  | ret a => rfl
  | draw d k ih => exact congrArg (Prog.draw d) (funext ih)
  | ask x k ih =>
    refine (Prog.bind_assoc _ _ _).trans ((Prog.bind_assoc _ _ _).trans (congrArg (f x).bind (funext fun r => ih r)))
theorem reads_via {a o : Q' → Bool} {f : (x : Q) → Q'} {e : ∀ x, R' (f x) → R x} (h : ∀ x, a (f x) ∧ ¬ o (f x)) {p : Prog Q R α}
    (n : NoDraw p) : Reads a o (p.via fun x => .ask (f x) fun r => .ret (e x r)) 0 := by
  induction p with
  | ret a => trivial
  | draw => exact n.elim
  | ask x k ih => exact ⟨(h x).1, by simp [(h x).2], fun r => by rw [Nat.zero_sub]; exact ih _ (n _)⟩
theorem plain_bind {a : Q → Bool} {p : Prog Q R α} {f : α → Prog Q R β} {i j} (u : Law.Plain a p i) (v : ∀ x, Law.Plain a (f x) j)
    {k} (l : i + j ≤ k) : Law.Plain a (p >>= f) k := by
  have mono {p : Prog Q R β} {i k} (u : Law.Plain a p i) (l : i ≤ k) : Law.Plain a p k := by
    induction p generalizing i k with
    | ret a => trivial
    | draw => exact u.elim
    | ask x g ih => exact ⟨u.1, u.2.1.trans_le l, fun r => ih r (u.2.2 r) (by omega)⟩
  induction p generalizing i k with
  | ret x => exact mono (v x) (by omega)
  | draw => exact u.elim
  | ask x g ih => exact ⟨u.1, by have := u.2.1; omega, fun r => ih r (u.2.2 r) (by have := u.2.1; omega)⟩
end
namespace Setting
variable {C : Setting}
theorem plain_low {α : Type} {p : Prog C.Q C.R α} {j : ℕ} (n : NoDraw p) (h : Law.Calls (fun _ => true) p j) :
    Law.Plain Sum.isLeft ((left p).via C.up) j := by
  induction p generalizing j with
  | ret a => trivial
  | draw => exact n.elim
  | ask x k ih => exact ⟨rfl, h.1, fun r => ih r (n r) (h.2 r)⟩
/-- The test by the cipher calls the cipher's oracles alone. -/
def low (pk : C.PK) (g : C.K) : Prog C.Q C.R (Option C.K) := do
  let c ← C.base pk.1; let y := (← C.enc g c, ← C.enc g (c + C.one)); pure (if y = pk.2 then some g else none)
theorem check_low (pk : C.PK) (g) : check pk g = left (low pk g) := by
  have (p : Prog C.Call C.Ans C.X) : p.via call = p := by
    induction p with
    | ret a => rfl
    | draw d k ih => exact congrArg (Prog.draw d) (funext ih)
    | ask x k ih => exact congrArg (Prog.ask x) (funext ih)
  simp only [check, pair, this, low, aes, left, Hop.via_bind]
  exact (Prog.bind_assoc ..).trans (congrArg _ (funext fun _ => (Prog.bind_assoc ..).trans (congrArg _ (funext fun _ =>
    Prog.bind_assoc ..))))
theorem tester_meets {B : C.keyed.tested.Player Prop} {q d h n} (M : C.Probes B q d h n) : C.Meets (tester B) q d h n := by
  refine ⟨fun pk => ?_, fun pk => ?_⟩
  · have : ∀ x, Nonempty (Two C.Ans C.keyed.tested.Reply x) := by
      rintro ((x | z) | x | a | p)
      exacts [⟨C.tab C.τ.support_nonempty.some x⟩, ⟨(0, 0)⟩, ⟨none⟩, a.elim, ⟨none⟩]
    let c : Quantum.Code Unit (Two C.Ans C.keyed.tested.Reply) Prop Unit (Two C.Ans C.values.Reply) Prop :=
      ⟨Unit, fun _ => pure ((), ()), fun x s => (·, s) <$> pass (check pk) x, fun a _ => pure a⟩
    have own (p : C.Plays Prop) : Law.Own C.keyed.tested.mark C.hashes c.host p () 0 := by
      induction p with
      | ret a => trivial
      | draw d k ih => exact fun b _ => ih b
      | ask c k ih =>
        rcases c with z | x | a | p
        exacts [fun r => ih r, ⟨le_rfl, fun r => ih r⟩, a.elim, fun r => ih r]
    have := playing.2.1 _ _ _ _ _ _ _ _ (fun _ : Unit => B pk) c C.keyed.tested.mark C.hashes C.values.mark C.hashes 1 q d h 1 0 0 0
      ((playing.1 _ _ _ _ _ _ _ _ _ _).2.2.2.1 _ (M.counted pk)) (by
        rintro ((x | z) | x | a | g) s m
        exacts [⟨left (call (Sum.inl x)), ⟨rfl, le_rfl, fun _ => trivial⟩, rfl⟩,
          ⟨left (call (Sum.inr z)), ⟨rfl, le_rfl, fun _ => trivial⟩, rfl⟩, (nomatch m), a.elim, ⟨left (check pk g), by
          show Reads _ _ (left (check pk g)) 0
          rw [check_low, left, left, via_twice]
          exact reads_via (f := fun x => Sum.inl (Sum.inl x)) (e := fun _ r => r) (fun _ => ⟨rfl, Bool.false_ne_true⟩)
            (Hop.noDraw_bind (C.plain.2 _) fun _ => Hop.noDraw_bind (C.plain.1 ..) fun _ => Hop.noDraw_bind (C.plain.1 ..)
              fun _ => trivial), rfl⟩]) (fun _ => own _) fun _ _ => trivial
    have := ((playing.1 _ _ _ _ _ _ _ _ _ _).2.2.2.2 _ this).1 ()
    rw [show c.run (fun _ => B pk) () = _ from serve_unit _ _] at this
    simpa [tester] using this
  · have off {α : Type} (p : Prog C.Call C.Ans α) : Law.Calls C.requests (left (R' := C.values.Reply) p) 0 := by
      induction p with
      | ret a => trivial
      | draw d k ih => exact fun b _ => ih b
      | ask x k ih => exact ⟨le_rfl, ih⟩
    rw [tester, ← serve_unit]
    refine Hop.calls_le (m := 0) (calls_serve_one (k := 1) ?_ (M.ask pk) ()) (fun _ => trivial) (by omega)
    rintro (x | x | a | g) s
    exacts [calls_map (off _) _, ⟨le_rfl, fun _ => trivial⟩, a.elim, calls_map (off _) _]
theorem prp_prober (B : C.keyed.tested.Player Prop) :
    prp C.world C.aes (C.prober.run B ()) = prp C.world C.aes (C.teller.run (tester B) ()) := by
  have e {p p' : Prog C.Call C.Ans Prop} (h : ∀ G, fixed G p = fixed G p') : C.world.Pr p = C.world.Pr p' := by
    refine congrArg ENNReal.toReal (le_antisymm ?_ ?_) <;> rw [← mean_ind_true, ← mean_ind_true] <;>
      exact (transfer_one _ _ _ _ _ _ _ 0 fun ω g => by rw [h, add_zero]).trans (add_zero _).le
  rw [prp_eq, prp_eq, e (p' := real (C.teller.run (tester B) ())), e (p := ideal _) (p' := ideal (C.teller.run (tester B) ()))] <;>
    exact fun G => by simp only [fixed_real, fixed_ideal, fixed_prober]
theorem near {p p' p'' : Prog C.Call C.Ans Prop} {c : ℝ≥0∞} (hc : c ≠ ⊤) (h : ∀ G (φ : Prop → ℝ≥0∞), (∀ a, φ a ≤ 1) →
    mean (fixed G p) φ ≤ mean (fixed G p') φ + mean (fixed G p'') ind + c) :
    |C.world.Pr p - C.world.Pr p'| ≤ C.world.Pr p'' + c.toReal := by
  have one (E : Prop → Prop) : C.world.Pr (E <$> p) ≤ C.world.Pr (E <$> p') + (C.world.Pr p'' + c.toReal) := by
    have := transfer C.τ C.tab (fun _ => unif (C.X × C.X)) Finset.univ p (fun a => ind (E a)) (fun _ : Bool => Prop)
      (fun | true => p' | false => p'') (fun | true => fun a => ind (E a) | false => ind) c
      fun ω g => by rw [Fintype.sum_bool]; exact h _ _ fun _ => ind_le_one _
    rw [Fintype.sum_bool] at this
    have f (u : PMF Prop) (E : Prop → Prop) : mean u (fun a => ind (E a)) ≠ ⊤ := mean_ind_ne_top _ _
    have f' (u : PMF Prop) : mean u ind ≠ ⊤ := f u id
    simp only [Env.Pr, ← mean_ind_true, Env.law_map, mean_map]
    rw [← ENNReal.toReal_add (f' _) hc, ← ENNReal.toReal_add (f _ _) (ENNReal.add_ne_top.2 ⟨f' _, hc⟩), ← add_assoc]
    exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨f _ _, f' _⟩, hc⟩) this
  have a := one id; have b := one Not
  rw [Env.pr_not, Env.pr_not] at b
  rw [id_map, id_map] at a
  exact abs_le.2 ⟨by linarith, by linarith⟩
theorem telling_le (B : C.keyed.tested.Player Prop) : C.telling B ≤
    C.sim.delta C.world (fun _ => unif C.X) (tester B) + C.second + Fintype.card C.K / C.N ^ 2 := by
  have a := near (c := 0) ENNReal.zero_ne_top fun G φ h => (real_near (G := G) B φ h).trans_eq (add_zero _).symm
  have b := near (p'' := pure False) (ENNReal.div_ne_top (ENNReal.natCast_ne_top _) (pow_ne_zero 2 (by simp))) fun G φ h =>
    (ideal_near (G := G) B φ h).trans (add_le_add_left le_self_add _)
  rw [show C.world.Pr (pure False) = 0 by simp [Env.Pr, Env.law_pure], ← blank_eq] at b
  simp only [ENNReal.toReal_zero, add_zero, zero_add, ENNReal.toReal_div, ENNReal.toReal_pow, ENNReal.toReal_natCast] at a b
  simp only [telling, Keyed.telling, System.Sim.delta, System.real]
  refine (abs_sub_le _ (C.world.Pr (C.values.bare.run (tester B) ())) _).trans ?_
  have := abs_sub_le (C.world.Pr (C.values.bare.run (tester B) ())) (C.world.Pr ((C.sim.game fun _ => unif C.X).run (tester B) ()))
    (C.world.Pr (((C.keyed.blank (unif C.PK)).game fun _ => unif C.X).run B ()))
  rw [abs_sub_comm] at b
  have s : C.second = C.world.Pr C.other := rfl
  linarith
end Setting
open Setting

theorem telling_of (P : Pseudorandom) : Telling ∧ Telling128 := by
  have T : Telling := fun C B q d h n t M t1 hN hW => by
    have := P C _ q d h n t (tester_meets M) t1 hN hW
    rw [prp_prober]; linarith [telling_le B]
  refine ⟨T, fun C B q d h n M hN hK hn => ?_⟩
  intro W hW
  have N : C.N = 2 ^ 128 := by rw [Setting.N, hN]; norm_num
  have := T C B q d h n 192 M (by norm_num) (by rw [hN]; omega) (by rw [N]; linarith)
  have k : (Fintype.card C.K : ℝ) / C.N ^ 2 ≤ 1 / 2 ^ 62 := by rw [hK, N]; norm_num
  linarith [terms128 (W := W) N hn (sq_nonneg _) hW]
theorem proberLifts : ProberLifts := by
  intro C A q d c n j e caps hn hb he r
  refine ⟨⟨fun pk => (counting.1 _ _ _ _ A _ _ _ _ _ caps).1 pk _ _ (fun _ h => h)
    (by rintro ((x | x) | x) h; exacts [(nomatch h), rfl, nomatch h]), hn⟩, ?_, ?_, ?_⟩
  · rintro (x | x | a | p) s m
    exacts [⟨call (Sum.inl x), ⟨rfl, one_pos, fun _ => trivial⟩, rfl⟩, (nomatch m), a.elim, ⟨pure none, trivial, rfl⟩]
  · have own (p : C.Plays Prop) (n s) (hp : Law.Calls C.requests p n) :
        Law.Own C.keyed.tested.mark Sum.isLeft C.prober.host p s n := by
      induction p generalizing n s with
      | ret a => trivial
      | draw d k ih => exact fun b hb => ih b n s (hp b hb)
      | ask c k ih =>
        rcases c with z | x | a | p
        exacts [fun r => ih r _ s (by have := hp.2 r; cases z <;> exact this),
          ⟨hp.1, fun _ => ⟨Nat.zero_le _, fun _ => ⟨Nat.zero_le _, fun _ => ih _ _ s (hp.2 _)⟩⟩⟩, a.elim, fun r => ih r _ s (hp.2 r)]
    have := (Quantum.Lift.lift.2.2.2.2.1 _ _ _ _ _ _ _ _ A C.prober C.keyed.tested.mark Sum.isLeft q d c j n 0 (fun _ => ?_)
      fun _ _ => trivial).1 r caps (by
        rintro (x | x | a | g) s m
        exacts [⟨C.up x, ⟨rfl, lt_max_of_lt_left one_pos, fun _ => trivial⟩, rfl⟩, (nomatch m), a.elim,
          ⟨_, plain_bind (plain_low (C.plain.1 ..) (he ..)) (fun _ => plain_bind (j := 0) (plain_low (C.plain.1 ..) (he ..))
            (fun _ => by trivial) le_rfl) (by omega), rfl⟩])
    · exact ⟨C.prober, fun _ _ => rfl, by have a := this.1; rwa [add_zero] at a, this.2⟩
    · exact spends_of_calls (fun y => own _ _ _ (hn _)) _ _ fun s _ => Hop.calls_add (p := (left (C.base s)).via C.up) (m := 0) (calls_low (hb s)).2.2.2
        fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩
  · refine Hop.calls_le (n := 0 + 2) (m := 2 * n + 0) (fun s _ => Hop.calls_add (p := (left (C.base s)).via C.up) (calls_low (hb s)).1
      fun _ => ⟨one_le_two, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩)
      (fun y => Hop.calls_add (calls_serve_one ?_ (hn _) _) fun _ => trivial) (by omega)
    rintro ((x | x) | x | a | g) s
    exacts [⟨le_rfl, fun _ => trivial⟩, ⟨le_rfl, fun _ => trivial⟩,
      ⟨Nat.zero_le _, fun _ => ⟨Nat.le_succ 1, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩, a.elim,
      calls_map (Hop.calls_add (n := 0) (m := 0) (calls_low (he ..)).1 fun _ => Hop.calls_add (m := 0) (calls_low (he ..)).1
        fun _ => by trivial) _]
end Vrf.Symmetric.AesSum
