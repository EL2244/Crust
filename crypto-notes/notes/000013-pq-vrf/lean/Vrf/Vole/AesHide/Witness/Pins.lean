import Vrf.Vole.AesHide.Statement.Meaning
import Vrf.Vole.AesHide.Main
/-! # A proof hides its offset, the guesses are needed, and what the wrapper adds -/
noncomputable section
namespace Vrf.Vole.Cipher
open Classical Common Fintype Nizk Gadget
open scoped ENNReal
attribute [local irreducible] List.finRange
variable {P : Params} {α : Type} (t : ℕ) (g : (z : Z P) → V P z)

abbrev Mem (P : Params) := State P Env.closed.σ
abbrev blank (P : Params) : Mem P := start (σ := Env.closed.σ) ()
/-- Queries in the simulated world read the tables with the plans written in, and change only the lists of queries. -/
theorem run_ask' (p : Prog (Z P) (V P) α) (u : Mem P) (D) {φ ψ} (u₀ : Mem P) (h : u.made = u₀.made ∧ u.b.L = u₀.b.L ∧ u.b.stale = u₀.b.stale)
    (e : ∀ a (u' : Mem P) D', u'.made = u₀.made ∧ u'.b.L = u₀.b.L ∧ u'.b.stale = u₀.b.stale → φ ((a, u'), D') = ψ (a, u'.asked)) :
    mean (run g ((ask p).serve (step Env.closed t) u) D) φ = mean (run (u₀.over t g) p u.asked) ψ := by
  induction p generalizing u D with
  | ret a => exact (mean_pure _ _).trans ((e _ _ _ h).trans (mean_pure _ _).symm)
  | draw l k ih => exact (mean_bind _ _ _).trans ((mean_congr _ fun b _ => ih b u D h).trans (mean_bind _ _ _).symm)
  | ask z k ih =>
    have o : u.over t g = u₀.over t g := by unfold State.over State.sim; rw [h.1]
    refine (mean_lawWith_seq _ _ (step Env.closed t (.hash z) u) (fun r => (ask (k r.1)).serve (step Env.closed t) r.2) D).trans ?_
    rw [show lawWith (reads g) _ D = _ from run_hash Env.closed t g u z D, mean_pure, run_ask, ← congrFun o z]
    exact ih _ _ _ h
/-- The state after a first request was served with the proof m. -/
def servedOnce (s : P.St) (w : Bits P.S.Wit) (m : Option (Made P)) : Mem P :=
  let u : Mem P := { blank P with made := [(s, m)] }
  { u with b := u.b.served s w (m.map Made.π), asked := m.elim [] fun m => trace (u.over t g) ((ops P).verify s m.π) ++ u.asked }
theorem served_b (s : P.St) (w m) : (servedOnce t g s w m).b.L = [(s, w)] ∧ ¬ (servedOnce t g s w m).b.stale := by
  cases m; exacts [⟨rfl, id⟩, ⟨rfl, fun h => h.elim id fun h => nomatch h.1⟩]
theorem run_request (s : P.St) (w) (tr : True' s w) (f : _ → Alone P α) (φ : α × Mem P → ℝ≥0∞) :
    mean (run g ((request s w >>= f).serve (step Env.closed t) (blank P)) []) (fun r => φ r.1) =
      mean (fixed g (fake s w)) fun m => mean (fixed g ((f (m.map Made.π)).serve (step Env.closed t) (servedOnce t g s w m))) φ := by
  have ad : (system P t).Admits (blank P).b.L s w := ⟨tr, fun _ _ h => nomatch h⟩
  have st : step Env.closed t (.prove s w) (blank P) =
      fake s w >>= fun m => ({ blank P with made := [(s, m)] } : Mem P).check t s w (m.map Made.π) := if_pos ad
  rw [serve_seq, request, serve_call, st, mean_lawWith_seq, mean_lawWith_seq, mean_fixed g (fake s w) []]
  refine mean_congr _ fun r _ => ?_
  rcases r with ⟨_ | m, D⟩
  · exact (mean_pure _ _).trans (mean_fixed ..).symm
  · refine (congrArg (mean · _) (run_check t g _ s w m.π (noDraw_verify s m.π) D)).trans ((mean_pure _ _).trans ?_)
    exact (mean_fixed ..).symm
theorem fixed_ask (p : Prog (Z P) (V P) α) (u : Mem P) (f : α → Prop) (φ : Prop × Mem P → ℝ≥0∞) {ψ}
    (e : ∀ a (u' : Mem P), u'.made = u.made ∧ u'.b.L = u.b.L ∧ u'.b.stale = u.b.stale → φ (f a, u') = ψ (a, u'.asked)) :
    mean (fixed g ((ask p >>= fun a => pure (f a)).serve (step Env.closed t) u)) φ = mean (run (u.over t g) p u.asked) ψ := by
  rw [mean_fixed g _ [], serve_seq, mean_lawWith_seq]
  exact run_ask' t g p u [] u ⟨rfl, rfl, rfl⟩ fun a u' _ h => (mean_pure _ _).trans (e a u' h)
/-- A bound in the simulated world that holds on all tables. -/
theorem ideal_le [Fintype (Pt P)] (B : Alone P Prop) {c : ℝ} (h0 : 0 ≤ c) (h : ∀ g, mean (run g (B.serve (step Env.closed t) (blank P)) [])
    (fun r => ind (r.1.1 ∨ r.1.2.b.stale ∨ r.1.2.Guessed t)) ≤ .ofReal c) :
    (alone P).Pr (Prod.fst <$> (system P t).ideal true ((system P t).orGuessed (wary B))) ≤ c := by
  refine Env.pr_le_ofReal _ h0 ?_
  rw [← mean_ind_true, bridge]
  exact mean_le _ fun ω _ => mean_le _ fun e _ => (ideal_eq Env.closed t _ (steps.parts P) B e).trans_le (h _)
theorem rest_wit (s : P.St) (w w' x i c) : val g (rest s w x i c) = { val g (rest s w' x i c) with w := w } := by
  simp only [rest, val_bind, val_pure]
theorem length_run {p : Prog (Z P) (V P) α} {q} (h : Law.Calls (fun _ => true) p q) (D) : ∀ r ∈ (run g p D).support, r.2.length ≤ q + D.length := by
  induction p generalizing q D with
  | ret a => intro r hr; rw [mem_lawWith_pure.1 hr]; exact Nat.le_add_left ..
  | draw l k ih => intro r hr; obtain ⟨b, hl, hb⟩ := (PMF.mem_support_bind_iff ..).1 hr; exact ih b (h b hl) D r hb
  | ask z k ih =>
    intro r hr; rw [run_ask] at hr
    have := ih _ (h.2 _) _ r hr; have : 1 ≤ q := h.1
    simp at *; omega
theorem fits_ask {p : Prog (Z P) (V P) α} {q} (h : Law.Calls (fun _ => true) p q) : (ask p).Fits q 0 := by
  induction p generalizing q with
  | ret a => exact ⟨trivial, trivial⟩
  | draw l k ih => exact ⟨fun b hb => (ih b (h b hb)).1, fun b hb => (ih b (h b hb)).2⟩
  | ask z k ih => exact ⟨⟨h.1, fun r => (ih r (h.2 r)).1⟩, le_rfl, fun r => (ih r (h.2 r)).2⟩

theorem naming_fits {s : P.St} {wit D q} (hD : ∀ π, Law.Calls (fun _ => true) (D π) q) : (naming s wit D).Fits q 1 :=
  ⟨fun δ _ => ⟨Nat.zero_le _, fun π => (lawCalls_bind (b := 0) (f := fun a => pure (a = δ)) (fits_ask (hD π)).1 fun _ => trivial :)⟩,
    fun δ _ => ⟨le_rfl, fun π => (lawCalls_bind (b := 0) (f := fun a => pure (a = δ)) (fits_ask (hD π)).2 fun _ => trivial :)⟩⟩
/-- In the simulated world the offset is uniform beside the output and any list of t guesses for each query. -/
theorem naming_le {X : Type} (κ : ℕ → PMF X) (γ : (system P t).σ → X → (Σ z, V P z) → List (P.St × Blk))
    (hγ : ∀ u x e, (γ u x e).length ≤ t) {s : P.St} {wit D q} (tr : ∀ δ, True' s (wit δ) ∧ wit δ ∘ .inl = δ)
    (hD : ∀ π, Law.Calls (fun _ => true) (D π) q) :
    mean (run g ((naming s wit D).serve (step Env.closed t) (blank P)) []) (fun r => mean (κ r.1.2.made.length) fun y =>
      ind (r.1.1 ∨ r.1.2.b.stale ∨ ∃ x ∈ r.1.2.b.L, (x.1, P.S.cut x.2) ∈ r.1.2.asked.flatMap (γ (r.1.2.sim t) y))) ≤
      .ofReal ((1 + t * (q + nvHide P)) / 2 ^ 128) := by
  let m (x : Drawn P) := ((faker P).found x.1).map fun y => val g (rest s 0 x y.1 y.2)
  let u (x : Drawn P) := servedOnce t g s 0 (m x)
  let T (x : Drawn P) (r : Blk × Log (V P)) (y : X) := r.1 :: (r.2.flatMap (γ ((u x).sim t) y)).map Prod.snd
  let φ (r : Prop × Mem P) := mean (κ r.2.made.length) fun y =>
    ind (r.1 ∨ r.2.b.stale ∨ ∃ x ∈ r.2.b.L, (x.1, P.S.cut x.2) ∈ r.2.asked.flatMap (γ (r.2.sim t) y))
  calc _ ≤ mean (unif Blk) fun δ => mean (unif (Drawn P)) fun x =>
        mean (run ((u x).over t g) (D ((m x).map Made.π)) (u x).asked) fun r => mean (κ 1) fun y => ind (δ ∈ T x r y) := by
        refine (mean_bind _ _ _).le.trans (mean_mono _ fun δ _ => ?_)
        refine (run_request _ g s _ (tr δ).1 _ φ).le.trans ?_
        rw [fixed_fake]
        refine mean_mono _ fun x _ => ?_
        have key (n : Option (Made P)) (e₁ : n.map Made.plain = (m x).map Made.plain) (e₂ : n.map Made.π = (m x).map Made.π)
            (e₃ : (servedOnce t g s (wit δ) n).asked = (u x).asked) :
            mean (fixed g ((ask (D (n.map Made.π)) >>= fun a => pure (a = δ)).serve (step Env.closed t) (servedOnce t g s (wit δ) n))) φ ≤
            mean (run ((u x).over t g) (D ((m x).map Made.π)) (u x).asked) fun r => mean (κ 1) fun y => ind (δ ∈ T x r y) := by
          have sim : (servedOnce t g s (wit δ) n).sim t = (u x).sim t := congrArg (fun y => [(s, y)]) e₁
          have ov : (servedOnce t g s (wit δ) n).over t g = (u x).over t g := by unfold State.over; rw [sim]
          rw [fixed_ask (ψ := fun r => mean (κ 1) fun y => ind (r.1 = δ ∨ (s, δ) ∈ r.2.flatMap (γ ((u x).sim t) y))), ov, e₂, e₃]
          · exact mean_mono _ fun r _ => mean_mono _ fun y _ => ind_mono fun h => h.elim (fun h => List.mem_cons.2 (.inl h.symm))
              fun h => List.mem_cons_of_mem _ (List.mem_map.2 ⟨_, h, rfl⟩)
          · rintro a u' ⟨h1, h2, h3⟩
            have : u'.sim t = (u x).sim t := by rw [← sim]; unfold State.sim; rw [h1]
            have l : u'.made.length = 1 := by rw [h1]; rfl
            simp only [φ, l]
            refine mean_congr _ fun y _ => ind_congr (or_congr_right ?_)
            simp only [h3, (served_b ..).2, false_or, h2, (served_b ..).1, this, List.mem_singleton, exists_eq_left]
            exact iff_of_eq (congrArg (fun y => (s, y) ∈ _) (tr δ).2)
        simp only [m, u] at key ⊢
        generalize (faker P).found x.1 = y at key ⊢
        rcases y with _ | y
        · exact key none rfl rfl rfl
        · have e := rest_wit g s (wit δ) 0 x y.1 y.2
          exact key (some _) (congrArg (fun m => some (Made.plain m)) e :) (congrArg (fun m => some (Made.π m)) e :)
            (congrArg (fun m => (servedOnce t g s (wit δ) (some m)).asked) e :)
    _ ≤ _ := by
        rw [mean_comm]
        refine mean_le _ fun x _ => ?_
        rw [mean_comm]
        refine mean_le _ fun r hr => ?_
        rw [mean_comm]
        refine mean_le _ fun y _ => (mean_mem_le _ id (mean_shift id Equiv.addRight fun _ _ => rfl) _).trans ?_
        have l := length_run _ (hD _) _ r hr
        have l' : (u x).asked.length ≤ nvHide P := by
          simp only [u, servedOnce]; cases m x; exacts [Nat.zero_le _, List.length_append.trans_le (length_trace _ (calls_verify s _))]
        have : (T x r y).length ≤ 1 + t * (q + nvHide P) := by
          simp only [T, List.length_cons, List.length_map, List.length_flatMap]
          have := List.sum_le_card_nsmul (r.2.map fun e => (γ ((u x).sim t) y e).length) t (by
            simp only [List.forall_mem_map]; exact fun _ _ => hγ ..)
          rw [List.length_map, smul_eq_mul] at this
          nlinarith
        have f := frac (1 + t * (q + nvHide P)) 128
        push_cast at f
        rw [← f, mul_one_div]
        exact ENNReal.div_le_div_right (by exact_mod_cast this) _
theorem offsetHidden : OffsetHidden := fun P ν q t s wit D _ _ _ ok ex gr pos tr hD => by
  have := finite_pt P; have := Fintype.ofFinite (Pt P)
  have a := (waryFits P (2 * ν) _ _ (naming s wit D)).2 Env.closed
  have b := hides P ν ‹_› ‹_› ‹_› ok ex gr pos _ _ Env.closed _ q 1 (naming_fits (s := s) (wit := wit) hD)
  have c := ideal_le (2 * ν) (naming s wit D) (by positivity) fun g =>
    le_trans (mean_mono _ fun _ _ => le_trans (by exact le_rfl) (mean_pure () _).ge)
    (naming_le (2 * ν) g (fun _ => .pure ()) (fun u _ => (system P (2 * ν)).guess u) (fun _ _ _ => List.length_take_le ..) tr hD)
  push_cast at c
  unfold System.slack at b
  change (alone P).Pr ((system P (2 * ν)).real _) ≤ _
  linarith
theorem offsetHidden₂ : OffsetHidden₂ := fun P ν q t s wit D _ _ _ ok ex gr pos tr hD => by
  have := finite_pt P; have := Fintype.ofFinite (Pt P)
  have a := (waryFits P (2 * ν) _ _ (naming s wit D)).2 Env.closed
  have b := hides₂ P ν ‹_› ‹_› ‹_› ok ex gr pos _ _ Env.closed _ q 1 (naming_fits (s := s) (wit := wit) hD)
  have c : (alone P).Pr (Prod.fst <$> (system₂ P (2 * ν)).ideal true ((system₂ P (2 * ν)).orGuessed (wary (naming s wit D)))) ≤
      (1 + (2 * ν : ℕ) * (q + nvHide P)) / 2 ^ 128 := by
    refine Env.pr_le_ofReal _ (by positivity) ?_
    rw [← mean_ind_true, bridge]
    exact mean_le _ fun ω _ => mean_le _ fun e _ => (ideal_eq₂ Env.closed _ _ (steps.parts P) _ e).trans_le
      (naming_le (2 * ν) _ (padLaw P) (fun u ps => (system₂ P (2 * ν)).guess (withPads u ps)) (fun _ _ _ => List.length_take_le ..) tr hD)
  push_cast at c
  unfold System.slack at b
  change (alone P).Pr ((system P (2 * ν)).real _) - _ ≤ _ at b
  change (alone P).Pr ((system P (2 * ν)).real _) ≤ _
  linarith
theorem val_search_some {S : Shape} {R : Rel S.K S.Wit S.Pad} {Z : Type} {V : Z → Type} (O : Ops R Z V) (g) (h : O.C.D) (rv) (l) {y}
    (e : val g (O.search h rv l) = some y) : val g (rv y.2.1) = some y.2.2 := by
  induction l with
  | nil => cases e
  | cons i l ih =>
    simp only [Ops.search, val_bind] at e
    cases a : val g (O.C.last h i) with
    | none => rw [a] at e; exact ih e
    | some c =>
      simp only [a, val_ite, val_bind] at e
      split at e
      · exact ih e
      · cases b : val g (rv c) with
        | none => rw [b] at e; exact ih e
        | some o => rw [b] at e; cases e; exact b
theorem opening_of {S : Shape} {R : Rel S.K S.Wit S.Pad} {Z : Type} {V : Z → Type} (O : Ops R Z V) (g x w) {π}
    (e : val g (O.prove x w) = some π) : ∃ c, let σ := val g (O.salt x.1 (val g O.nonce))
      val g (O.T.reveal σ (val g (O.coins x.1 σ w)).1 (w ∘ .inl) c) = some π.opening := by
  obtain ⟨s, m0, tell⟩ := x
  simp only [Ops.prove, val_bind] at e
  split at e
  · next h => cases e; exact ⟨_, val_search_some O g _ _ _ h⟩
  · cases e
theorem reveal_top {Z H : Type} {V : Z → Type} (g : (z : Z) → V z) (T) (a δ : Bits H) :
    ∀ n j, (val g (revealTree T a δ n j)).1 0 = a + (j 0 + 1) • δ
  | 0, _ => rfl
  | n + 1, j => by
    simp only [revealTree, val_bind, val_pure]
    exact (Fin.snoc_castSucc (α := fun _ => Bits H) _ _ 0).trans (reveal_top g T a δ n _)
theorem real_ask (p : Prog (Z P) (V P) α) (n : NoDraw p) (b) (f : α → Prop) (φ : Prop → ℝ≥0∞) :
    mean (lawWith (realStep Env.closed t g) (ask p >>= fun a => pure (f a)) b) (fun r => φ r.1) = φ (f (val g p)) := by
  induction p generalizing b with
  | ret a => exact mean_pure _ _
  | draw => exact n.elim
  | ask z k ih => exact (mean_bind _ _ _).trans ((mean_pure _ _).trans (ih _ (n _) _))
theorem over_served (s : P.St) (w m z) : (servedOnce t g s w (some m)).over t g z = ((faker P).install m.plan m.v.h z).getD (g z) := by
  simp only [State.over, State.sim, servedOnce, system, Ops.system, List.map_cons, List.map_nil, List.findSome?_singleton]; rfl
theorem unguessed : Unguessed := fun P s w i _ _ _ tr => by
  have := finite_pt P; have := Fintype.ofFinite (Pt P)
  let p : Prog (Z P) (V P) Blk := do aes256 (← hash (.coins (← hash (.salt s)) (w ∘ .inl))) i
  have np : NoDraw p := noDraw_bind (noDraw_call _) fun _ => noDraw_bind (noDraw_call _) fun _ => noDraw_call _
  have a : 1 ≤ (alone P).Pr ((system P 0).real (wary (replay s w i))) := by
    refine le_trans (by rw [Math.pr_pure, if_pos trivial]) (beside_le Env.closed whole_ideal (p := pure True) fun g e => ?_)
    rw [real_eq]
    refine (mean_ind_le_one _ _).trans (le_trans (le_of_eq ?_) (mean_mono _ fun _ _ => ind_mono .inl))
    refine Eq.symm ((mean_bind _ _ _).trans ((mean_pure _ _).trans ?_))
    split
    swap
    · next h => exact (h ⟨tr, fun _ _ h => nomatch h⟩).elim
    refine (real_ask 0 g p np _ _ ind).trans (ind_pos fun π hπ => ?_)
    obtain ⟨c, h⟩ := opening_of (ops P) g (say s) w (π := π) hπ
    have top (σ a o) (h : val g ((ops P).T.reveal σ a (w ∘ .inl) c) = some o) :
        (o : P.G.Pos → Blk) ⟨i, 0⟩ = (a : Fin P.G.τ → Blk) i + (part c i 0 + 1) • (w ∘ .inl) := by
      simp only [ops, leanTrees, val_map, val_allD] at h
      cases h; exact reveal_top ..
    have v : (val g ((ops P).coins (say s).1 (val g ((ops P).salt (say s).1 (val g (ops P).nonce))) w)).1 i = val g p := by
      simp only [ops, p, val_bind, val_pure, val_all]; rfl
    rw [top _ _ _ h, v]
    rcases (by decide +kernel : ∀ b : F2, b + 1 = 0 ∨ b + 1 = 1) (part c i 0) with b | b <;> rw [b]
    · exact .inl ((congrArg _ (zero_smul ..)).trans (add_zero _))
    · exact .inr (congrArg _ (one_smul ..))
  have s0 : 0 ≤ (faker P).stuck := ENNReal.toReal_nonneg
  have b := ideal_le 0 (replay s w i) (c := (faker P).stuck + 4 / 2 ^ 128) (by positivity) fun g => by
    refine (run_request 0 g s w tr _ fun r => ind (r.1 ∨ r.2.b.stale ∨ r.2.Guessed 0)).le.trans ?_
    rw [fixed_fake, mean_unif_prod]
    let a₀ := val g p
    calc _ ≤ mean (unif (Plan P)) fun pl => ind ((faker P).found pl = none) + 4 * (1 / 2 ^ 128) := mean_mono _ fun pl _ => by
          dsimp only
          generalize (faker P).found pl = y
          rcases y with _ | y
          · exact (mean_le_one _ fun _ => mean_ind_le_one _ _).trans (by rw [ind_pos rfl]; exact le_self_add)
          refine le_add_left (le_trans (mean_mono _ fun x _ => ?_) (mean_mem_le _ (fun x : Open P × P.S.Draws => x.1 ⟨i, 0⟩)
            (mean_shift _ (nudge ⟨i, 0⟩) fun _ _ => by rw [nudge_fst, Pi.add_apply, Pi.single_eq_same])
            [a₀, pl.1 (num i), a₀ + w ∘ .inl, pl.1 (num i) + w ∘ .inl]))
          have ho : (val g (rest s w (pl, x) y.1 y.2)).o = x.1 ∧ (val g (rest s w (pl, x) y.1 y.2)).plan = pl := by
            simp only [rest, val_bind, val_pure, and_self]
          rw [Option.elim_some]
          generalize val g (rest s w (pl, x) y.1 y.2) = m at ho
          refine (fixed_ask 0 g p _ _ _ (ψ := fun r => ind (x.1 ⟨i, 0⟩ = r.1 ∨ x.1 ⟨i, 0⟩ = r.1 + w ∘ .inl)) ?_).le.trans ?_
          · rintro a u' ⟨-, -, h3⟩
            refine ind_congr ?_
            have ng : ¬ u'.Guessed 0 := fun ⟨_, _, h⟩ => by
              obtain ⟨e, -, h⟩ := List.mem_flatMap.1 h
              rw [guess_eq] at h; cases h
            simp only [h3, (served_b ..).2, ng, or_false, Option.map_some, Option.mem_def, Option.some.injEq, forall_eq', ← ho.1]
            rfl
          · rw [run_noDraw _ np, mean_pure]
            have : val ((servedOnce 0 g s w (some m)).over 0 g) p = a₀ ∨ val ((servedOnce 0 g s w (some m)).over 0 g) p = pl.1 (num i) := by
              rw [funext (over_served 0 g s w m)]
              simp only [a₀, p, val_bind, aes256, hash, val_call, faker, Option.getD_none]
              split
              · exact .inr (ho.2 ▸ rfl)
              · exact .inl rfl
            refine ind_mono fun h => ?_
            rcases this with e | e <;> rw [e] at h <;> simp only [List.mem_cons] <;> tauto
      _ = _ := by
          have f := frac 4 128
          push_cast at f
          rw [mean_add_const, mean_ind, mul_one_div, ENNReal.ofReal_add s0 (by positivity), Faker.stuck,
            ENNReal.ofReal_toReal (mean_ind _ _ ▸ mean_ind_ne_top _ _)]
          exact congrArg₂ _ rfl (by norm_num at f ⊢; exact f)
  unfold System.slack
  linarith
theorem waryPins : WaryPins := fun P t s w => by
  have servedOnce {σ} (b : Both P σ) (π) : (b.served s w π).stale = if π.isSome then b.stale ∨ s ∈ b.salted ∧ s ∉ b.proved else b.stale := by
    unfold Both.served; split <;> rfl
  constructor
  · refine le_antisymm ((beside_le Env.closed whole_ideal (p' := pure False) fun g e => ?_).trans_eq (by rw [Math.pr_pure, if_neg id]))
      (Env.pr_nonneg ..)
    rw [real_eq]
    refine ((mean_bind _ _ _).trans ((mean_pure _ _).trans ?_)).le.trans zero_le
    split <;> refine (mean_bind _ _ _).trans ((mean_pure _ _).trans ((mean_pure _ _).trans (ind_neg ?_)))
    · simp [servedOnce, start]
    · simp [start]
  · have e (g e) : mean (lawWith (outer Env.closed g) ((system P t).real
          (wary (do let _ ← ask (hash (.salt s)); let _ ← request s w; pure False))) e) (fun r => ind r.1) =
        mean (lawWith (outer Env.closed g) ((system P t).real (do let _ ← ask (hash (.salt s)); pure ((← request s w).isSome = true))) e)
          fun r => ind r.1 := by
      rw [real_eq]
      refine .trans ?_ (real_plain ..).symm
      refine (mean_bind _ _ _).trans ((mean_pure _ _).trans ((mean_bind _ _ _).trans ((mean_pure _ _).trans ((mean_pure _ _).trans ?_))))
      refine Eq.symm ((mean_bind _ _ _).trans ((mean_pure _ _).trans ((mean_bind _ _ _).trans ((mean_pure _ _).trans ((mean_pure _ _).trans ?_)))))
      refine ind_congr ?_
      dsimp only
      split <;> simp [servedOnce, start, salted]
    exact le_antisymm (beside_le _ whole_ideal fun g x => (e g x).le) (beside_le _ whole_ideal fun g x => (e g x).ge)
end Vrf.Vole.Cipher
