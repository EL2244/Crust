import Vrf.Ring.Quantum.Proof.SoundHashed
import Vrf.Ring.Quantum.Proof.Lifts
import Vrf.Vole.Proof.ExplainAlg
import Vrf.Qrom.Played
import Vrf.Math.SteadyTabled
import Quantum.Lift.Proof.Ladder
/-! # Soundness beside simulated proofs: two runs with one last digest -/
noncomputable section
namespace Vrf.Ring
open Classical Common Qrom Select Vrf.Vole Vrf.Vole.Count Function Fintype Vrf.Ascon Vrf.Nizk Vrf.Nizk.Digests Symmetric.Keys
open Quantum (Tabled)
open scoped ENNReal
section Any
variable {Q G α σ : Type} {R : Q → Type} {RG : G → Type}
theorem steady_beside {N : Env Q R} {E : Env G RG} (a : Math.Steady N) (b : Math.Steady E) : Math.Steady (Core.beside N E) :=
  fun ι _ p c d h => by
    simp only [Env.Pr, law_drawn]
    refine a ι _ c d fun g => ?_
    have e (i) : (Env.fixed g).Pr (.draw E.start (drawn E.answer (p i))) = E.Pr (given g (p i)) := by
      rw [Math.fixed_pr]; simp only [fixed, fixed_drawn, Env.Pr, Env.law]
    simp only [e]
    refine b ι _ c d fun g' => le_trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_)) (h (Math.join g g'))
    rw [Math.fixed_pr, Math.fixed_pr, Select.given, Math.fixed_via g' _ (Math.join g g') fun c => by cases c <;> rfl]
theorem serve_keeps {Q' : Type} {R' : Q' → Type} (g : Table R') {h : (x : Q) → σ → Prog Q' R' (R x × σ)} {I : σ → Prop}
    (k : ∀ x s, I s → ∀ r ∈ (fixed g (h x s)).support, I r.2) (p : Prog Q R α) {s} (i : I s) :
    ∀ r ∈ (fixed g (p.serve h s)).support, I r.2 := by
  induction p generalizing s with
  | ret a => intro r m; obtain rfl := (PMF.mem_support_pure_iff ..).1 m; exact i
  | draw p f ih => intro r m; obtain ⟨b, -, m⟩ := (PMF.mem_support_bind_iff ..).1 m; exact ih b i r m
  | ask x f ih => intro r m; obtain ⟨y, a, m⟩ := (mem_fixed_bind g).1 m; exact ih _ (k x s i y a) r m
/-- The verifier reaches the last digest of a simulated proof. -/
theorem kept {S : Shape} {L : Rel S.K S.Wit S.Pad} {O : Ops L Q R} (H : O.Small) (F : Faker O) (z : L.more = 0) {g : Table R} {x m}
    (h : some m ∈ (fixed g (O.keep F x)).support) : m.x = x ∧ (∃ y, val g (O.recover (O.saltOf g (x.1, m.proof)) m.proof) = some y) ∧
      (Setup.parts O (x.1, m.proof) g).h₃ = m.v.h := by
  obtain ⟨sent, -, h⟩ := (mem_fixed_bind g).1 h
  rw [fixed_bind_val g (H.salt ..).1] at h
  obtain ⟨plan, -, h⟩ := (mem_fixed_bind g).1 h
  rcases e : F.found plan with _ | ⟨i, c⟩ <;> simp only [e] at h
  · cases (PMF.mem_support_pure_iff ..).1 h
  obtain ⟨o, -, h⟩ := (mem_fixed_bind g).1 h
  obtain ⟨d, -, h⟩ := (mem_fixed_bind g).1 h
  obtain ⟨left, -, h⟩ := (mem_fixed_bind g).1 h
  rw [fixed_bind_val g (H.regrow ..).1] at h
  rcases e' : val g (O.T.regrow (val g (O.salt x.1 sent)) c o) with _ | s <;> simp only [e'] at h
  · cases (PMF.mem_support_pure_iff ..).1 h
  have n : NoDraw (O.look x (val g (O.salt x.1 sent)) c s d) := And.left ((H.tapes ..).bind fun _ => (Brief.all fun _ => H.hash ..).bind fun _ =>
    (H.first ..).bind fun _ => (H.one _).bind fun _ => (H.second ..).bind fun _ => (H.rounds L.more ..).bind fun _ => (H.chi _).bind fun _ =>
      (H.third ..).bind (b := 0) fun _ => .pure _ _)
  rw [fixed_bind_val g n] at h
  obtain rfl := Option.some.inj ((PMF.mem_support_pure_iff ..).1 h)
  obtain ⟨h₁, c₁, h₂, k⟩ := Ops.looks (O := O) g x (val g (O.salt x.1 sent)) c s d
  generalize val g (O.look x (val g (O.salt x.1 sent)) c s d) = v at k
  have r : val g (O.recover (val g (O.salt x.1 sent)) (O.shown d v sent i o)) = some ((fun i j => (v.t i j).1, d.1, d.2.1), v.q) := by
    simp only [Ops.recover, Ops.shown, k.later, val_bind, e', val_allD, val_all, val_pure, val_ite]
    rw [k.q, k.z, k.lab, k.t]
  refine ⟨rfl, ⟨_, r⟩, ?_⟩
  have f : O.firstOf g (x.1, O.shown d v sent i o) = ((fun i j => (v.t i j).1, d.1, d.2.1), v.q) := congrArg (Option.getD · _) r
  change O.C.h₃ g x.1 (val g (O.salt x.1 sent)) (O.firstOf g (x.1, O.shown d v sent i o)).1 (O.firstOf g (x.1, O.shown d v sent i o)).2 (v.later i) = v.h
  rw [f, ← Chain.val_replay]
  have rd (k a a' h l) (z : k = 0) : O.C.rounds k a h l = O.C.rounds k a' h l := by subst z; rfl
  simp only [Chain.replay, val_bind, k.later]
  simp only [← k.first, ← k.one]
  rw [rd _ _ (fun _ => x.2.2 d.2.2.2.2.2) _ _ z, ← k.rounds, ← k.chi, k.h]
theorem verify_swap {S : Shape} {L : Rel S.K S.Wit S.Pad} (O : Ops L Q R) {g g' : Table R} (x : L.St × Proof O)
    (s : val g' (O.salt x.1 x.2.sent) = val g (O.salt x.1 x.2.sent)) (r : ∀ σ, val g' (O.recover σ x.2) = val g (O.recover σ x.2))
    (p : ∀ σ f q, val g' (O.C.replay x.1 σ f q x.2.later) = val g (O.C.replay x.1 σ f q x.2.later)) (a : val g' (O.verify x.1 x.2) = true) :
    (∃ y, val g (O.recover (O.saltOf g x) x.2) = some y) ∧ (val g' (O.C.last (Setup.parts O x g).h₃ x.2.later.ctr) =
      val g (O.C.last (Setup.parts O x g).h₃ x.2.later.ctr) → val g (O.verify x.1 x.2) = true) := by
  simp only [Ops.verify, val_bind, s, r, Setup.parts, Ops.saltOf, Ops.firstOf, ← Chain.val_replay] at a ⊢
  rcases e : val g (O.recover (val g (O.salt x.1 x.2.sent)) x.2) with _ | ⟨f, q⟩ <;> simp only [e] at a ⊢
  · cases a
  · refine ⟨⟨_, rfl⟩, fun l => ?_⟩
    simp only [Chain.accepts, val_bind, p, Option.getD_some] at a l ⊢
    rwa [l] at a
end Any

namespace Setup
variable {S : Setup} {ℓ : S.Lanes} {X M A B G α : Type} {RG : G → Type} {u : S.Outputs ℓ X M}
/-! ## Programmed tables -/
/-- T' differs from T at the last calls under digests in H alone. -/
def Patched (H : S.z.D → Prop) (T T' : Table (S.digests ℓ X M).Ans) : Prop := ∀ y : (S.Hash ℓ X M), (∀ h i, y.home = .grind h i → ¬ H h) → T' y = T y
def ending : S.Point X M → Bool | .grind .. | .delta .. => true | _ => false
theorem replay_quiet (s σ f q π) : ((S.whole X M).ops.C.replay s σ f q π).Calls ending 0 := by
  refine quiet_then (.call_zero rfl 0) fun _ => quiet_then (.call_zero rfl 0) fun _ => quiet_then (.call_zero rfl 0) fun _ => ?_
  exact quiet_then (p := pure _) trivial fun _ => quiet_then (.call_zero rfl 0) fun _ => .call_zero rfl 0
theorem Patched.model {H} {T T' : Table (S.digests ℓ X M).Ans} (p : Patched H T T') (z) (e : ending z = false) : model T' z = model T z := by
  induction z using (S.digests ℓ X M).ι.cases with
  | h τ =>
    simp only [Setup.model, run_e, val_map]
    rw [val_twice, val_twice, funext fun j => p (.inner ((S.digests ℓ X M).parts τ.1 τ.2 j)) nofun, p (.outer ..) nofun]
  | h' y =>
    rw [model_rest, model_rest]
    obtain ⟨y, _⟩ := y
    exact p _ fun h i k => by cases y <;> first | (cases e; done) | cases k
theorem Patched.check {H} {T T' : Table (S.digests ℓ X M).Ans} (p : Patched H T T') {y} (a : val T' (check y) = true) :
    Opens T y ∧ (¬ H (trace T y).h₃ → val T (check y) = true) := by
  have v {β} {q : Prog _ _ β} (c : q.Calls ending 0) := val_congr p.model c
  refine (verify_swap (S := (S.whole X M).S) (S.whole X M).ops y (v (.call_zero rfl 0))
    (fun _ => v (recover_quiet (fun z h => by cases z <;> first | rfl | cases h) ..)) (fun _ _ _ => v (replay_quiet ..))
    ((val_via ..).symm.trans a)).imp_right fun k n => (val_via ..).trans (k ?_)
  have g (z : (S.digests ℓ X M).ι.Rest) (k : Hash.home (.rest z) = .grind (trace T y).h₃ y.2.later.ctr) : Setup.model T' z.1 = Setup.model T z.1 := by
    rw [model_rest, model_rest]
    exact p _ fun h i e => (Pt.grind.inj (congrArg Subtype.val (Pt.rest.inj (k.symm.trans e)))).1 ▸ n
  change val _ (lastCall (X := (S.whole X M).X) (trace T y).h₃ y.2.later.ctr) = val _ (lastCall (X := (S.whole X M).X) (trace T y).h₃ y.2.later.ctr)
  simp only [lastCall, val_bind, val_ite, val_map, val_pure]
  exact congrArg₂ (fun (a : Fin S.z.den) (b : S.G.Chal) => if a.val < S.z.num then some b else none) (g ⟨.grind .., _⟩ rfl) 
    (g ⟨.delta .., by rintro ⟨_ | _, _⟩ <;> nofun⟩ rfl)
/-- The digests that a book has programmed. -/
def Book.holds (l : S.Book X M) (h : S.z.D) : Prop := ∃ p ∈ l, ∃ m ∈ p.2, m.v.h = h
theorem query_val {Q : Type} {R : Q → Type} (T : Table R) (f : (c : _) → Prog Q R (Tested u c)) (n : ∀ p, val T (f (.inr p)) = none)
    (l : S.Book X M) (c : (S.blocks ℓ X M u).Call) (k : ∀ h i, c.1 = Hash.grind h i → ¬ l.holds h) :
    val T ((l.query u c).via f) = val T (f (.inl c)) := by
  unfold Book.query
  split
  · rw [List.findSome?_eq_none_iff.2 fun p hp => ?_]
    · exact (val_via ..).trans rfl
    rcases e : p.2 with _ | m
    · rfl
    · obtain ⟨b, j⟩ := c
      rcases b with _ | _ | ⟨z, _⟩
      exacts [rfl, rfl, by cases z <;> first | rfl | exact if_neg fun v => k _ _ rfl ⟨p, hp, m, e, v.symm⟩]
  · rw [via_bind, val_bind, via_call, n]; exact (val_via ..).trans rfl

/-! ## Two chains with one end -/
theorem clash (e : S.z.Salt ≃ S.z.D) {x x' : S.Ctx X M} (h) (ne : x.s ≠ x'.s) :
    ∃ i < 13, x.point ℓ i ≠ x'.point ℓ i ∧ x.digest e h i = x'.digest e h i := by
  by_contra k
  simp only [not_exists, not_and] at k
  have k' (i) (l : i < 13) (d : x.digest e h i = x'.digest e h i) : x.point ℓ i = x'.point ℓ i := by_contra fun n => k i l n d
  have step (i) (l : i < 12) (p : x.point ℓ (nxt i) = x'.point ℓ (nxt i)) : x.point ℓ i = x'.point ℓ i := k' i (by omega) (by
    rw [← input_point (ℓ := ℓ) (key := (Empty.elim : Empty → _)) e x h l, ← input_point (ℓ := ℓ) (key := (Empty.elim : Empty → _)) e x' h l, p])
  have a := step 10 (by omega) (step 11 (by omega) (k' 12 (by omega) rfl))
  refine ne (agree (ℓ := ℓ) (n := 11) (fun j l => ?_) le_rfl).1
  interval_cases j
  · exact step 0 (by omega) (step 1 (by omega) a)
  all_goals first | exact a | exact step _ (by omega) a
namespace Suite
variable (Z : Suite u) {a b : ℕ} (h : S.Sized) (c : Cost Z.run a b)
variable (S X M) in
abbrev Claim := S.St X M × Proof (S.whole X M).ops
def read (y : Claim S X M) : Prog _ Z.Ans (Table (S.digests ℓ X M).Ans) := (fun r y => val r.2 (Z.run y)) <$>
  traced ((check y).via Z.run) fun z => (filler Z.μ Z.t (low u) z).support_nonempty.some
/-- The page with the last digest of y, as a claim. -/
def other (l : S.Book X M) (y : Claim S X M) (h : S.z.D) : Claim S X M :=
  if k : ∃ m, (∃ p ∈ l, m ∈ p.2) ∧ m.v.h = h then (k.choose.x.1, k.choose.proof) else y
def both (x : Claim S X M × S.Book X M) : Prog _ Z.Ans (Option (S.Trace X M × S.Trace X M)) := do
  let T ← Z.read x.1
  let y := other x.2 x.1 (trace T x.1).h₃
  let T' ← Z.read y
  pure (if Opens T x.1 ∧ Opens T' y then some (trace T x.1, trace T' y) else none)
def Meet (r : Option (S.Trace X M × S.Trace X M)) : Prop := ∃ t ∈ r, t.1.h₃ = t.2.h₃ ∧ t.1.x.s ≠ t.2.x.s
include h in
theorem read_val (g : Table Z.Ans) (y) : let T := fun y => val g (Z.run y)
    (Opens (val g (Z.read y)) y ↔ Opens T y) ∧ (Opens T y → trace (val g (Z.read y)) y = trace T y) := by
  intro T
  have s : Vole.Seen T (val g (Z.read y)) (check y) := by rw [read, val_map]; exact seen_via fun z hz => traced_seen _ _ _ hz
  refine ⟨?_, fun o => trace_seen h.loose o s⟩
  have := seen_bind.1 (seen_via s)
  unfold Opens Ops.saltOf
  erw [this.1.val, (seen_bind.1 this.2).1.val]
  rfl
include c in
theorem both_brief (x) : Brief (Z.both x) (a * S.nv X M + b * 4 + (a * S.nv X M + b * 4 + 0)) := by
  have r (y) : Brief (Z.read y) (a * S.nv X M + b * 4) := by
    have := c.check y
    refine Brief.map _ ?_
    generalize (check y).via Z.run = p, a * S.nv X M + b * 4 = n, (fun z => (filler Z.μ Z.t (low (A := Z.A) (B := Z.B) u) z).support_nonempty.some) = t at this ⊢
    induction p generalizing n t with
    | ret => exact .pure _ _
    | draw => exact this.1.elim
    | ask z k ih => exact ⟨fun v => (ih v _ _ ⟨this.1 v, this.2.2 v⟩).1, this.2.1, fun v => (ih v _ _ ⟨this.1 v, this.2.2 v⟩).2⟩
  exact (r _).bind fun _ => (r _).bind fun _ => .pure _ _
include h c in
theorem meet_le {E : Env G RG} (tb : Tabled E Qrom.all) {p q d n} (pl : Select.Player Qrom.all Qrom.all q d n p) :
    (Core.beside Z.env E).Pr (p >>= fun x => Core.left (Meet <$> Z.both x)) ≤
      Core.work q d ((n + (a * S.nv X M + b * 4 + (a * S.nv X M + b * 4 + 0)) : ℕ) + 1) ^ 2 / 2 ^ 256 := by
  obtain ⟨e⟩ : Nonempty (S.z.Salt ≃ S.z.D) := Fintype.card_eq.1 (h.salt.trans h.digest.symm)
  let P : Places (Low Z.A Z.B u) S.z.D 2 := ⟨fun _ z => ∃ i, kind z i, fun _ => head u e, fun _ => unif _⟩
  let pick (t : S.Trace X M × S.Trace X M) : ℕ := epsilon fun i => i < 13 ∧ t.1.x.point ℓ i ≠ t.2.x.point ℓ i ∧
    t.1.x.digest e t.1.h₃ i = t.2.x.digest e t.1.h₃ i
  have key := Select.tuples Z.U _ G S.z.D _ _ RG (low u) Z.μ (fun _ => E) Qrom.all Qrom.all 2 P (fun _ => {y | y 0 = y 1})
    (fun w => (p >>= fun x => Core.left (Z.both x)).via (fixIdeal Z.t w)) (fun _ => Meet)
    (fun r => r.elim (fun _ => .inl (Hash.one (Classical.arbitrary _))) fun t => ![.inl (t.1.x.point ℓ (pick t)), .inl (t.2.x.point ℓ (pick t))])
    q d _ (1 / 2 ^ 256) (fun _ z ⟨_, k⟩ => ⟨rfl, fun y => by rw [(head_law e k).2]⟩)
    (fun w => ⟨tb, player_fix Z.t (Counted.bind (player_mark (fun _ _ => rfl) pl) fun x =>
      calls_left (lawCalls_of_all (Z.both_brief c x).2)) w, fun g _ r m k => ?_⟩) ?_
  · rw [Env.Pr, Suite.env, law_ideal, ← mean_ind_true, Common.mean_bind, div_eq_mul_one_div]
    refine ENNReal.toReal_le_of_le_ofReal (by positivity) (le_trans (le_of_eq (congrArg _ (funext fun w => ?_))) key)
    simp only [passes, mean_ind_true, ← Common.via_map, _root_.map_bind, left_map]
  · rw [given_fix, law_then E _ p fun x => (Z.both_brief c x).1] at m
    obtain ⟨x, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 m
    obtain ⟨t, m, e₃, ne⟩ := k
    simp only [both, val_bind, val_pure] at m ⊢
    split_ifs at m ⊢ with o
    swap
    · cases m
    obtain rfl := Option.some.inj m
    have r := Z.read_val h (tabs Z.t id (w, g))
    simp only [funext (Z.runs w g)] at r
    have t₁ := (r _).2 ((r _).1.1 o.1)
    have t₂ := (r _).2 ((r _).1.1 o.2)
    have c₁ := (trace_chained ((Z.Y w).tab g) x.1 h.loose).1
    have c₂ := (trace_chained ((Z.Y w).tab g) (other x.2 x.1 (trace (val (tabs Z.t id (w, g)) (Z.read x.1)) x.1).h₃) h.loose).1
    rw [← t₁] at c₁
    rw [← t₂, ← show _ = _ from e₃] at c₂
    obtain ⟨l, n, d⟩ := epsilon_spec (clash (ℓ := ℓ) e _ ne)
    refine ⟨fun i j k => ?_, fun i => ?_, ?_⟩
    · fin_cases i <;> fin_cases j <;> first | rfl | exact (n (Sum.inl.inj k)).elim | exact (n (Sum.inl.inj k).symm).elim
    · fin_cases i <;> exact ⟨_, kind_point _ l⟩
    · exact ((Z.Y w).head_point e c₁ l).trans (d.trans ((Z.Y w).head_point e c₂ l).symm)
  · rw [Common.mean_const, Places.density, ← (Equiv.tsum_eq (finTwoArrowEquiv S.z.D).symm _), ENNReal.tsum_prod']
    simp only [P, Fin.prod_univ_two, finTwoArrowEquiv_symm_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Set.mem_ofPred_eq, mul_assoc,
      ENNReal.tsum_mul_left]
    refine mean_le (unif S.z.D) fun y _ => (portion_le (α := S.z.D) (E := (y = ·)) inferInstance ?_)
    unfold portion; erw [h.digest, show Nat.card {a : S.z.D // y = a} = 1 from Nat.card_unique]; norm_num
end Suite
end Setup
end Vrf.Ring
