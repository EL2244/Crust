import Vrf.Lattice.Proof.Altered.Luck
import Vrf.Math.Tables
import Vrf.Qrom.Played
/-! # The game after step 6 -/
noncomputable section
namespace Vrf.Lattice.Altered
open Classical Common Common.Hop Vrf.Core Vrf.Lattice.Streams Vrf.Math Secrecy Claims Qrom Function
open Quantum (Attacker)
open UniqueProof (headAt rowsAt vecAt search)
open scoped ENNReal
variable {P : Params} {α : Type}

theorem law_aside (p : Run P α) : (rom P).law (aside (fun _ => unif (Value P)) p) = (Env.random (laws P)).law p :=
  (Math.law_beside ..).symm.trans (besides _ _ _ _ _ _ _ (laws P) p (fun _ => rfl) fun _ => rfl)
theorem law_left (p : Hashing P α) : (Env.random (laws P)).law (left p) = (rom P).law p := by
  rw [← law_aside, aside, left, serve_via, serve_keeps (fun _ => call) _ (fun _ _ => serve_call ..), via_self, Functor.map_map]
  exact congrArg _ (id_map p)

/-! ## The key -/
theorem liftVec_reduced {q r n : ℕ} [NeZero q] {t} (h : t ∈ (uniformT q r n).support) : t.Reduced q := by
  obtain ⟨u, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 h
  exact fun a i k => ⟨Int.natCast_nonneg _, Int.ofNat_lt.2 (ZMod.val_lt _)⟩
variable [NeZero P.q]
theorem uniformHead_reads {A : Shared P} {K} (h : K ∈ (uniformHead P A).support) (rest : Bytes) : Head.read P A (K.bytes ++ rest) = K := by
  simp only [uniformHead, bind, pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at h
  obtain ⟨_, h1, _, h2, _, h3, _, h4, _, h5, _, h6, rfl⟩ := h
  exact Head.read_bytes ⟨liftVec_reduced h1, liftVec_reduced h2, liftVec_reduced h3, liftVec_reduced h4, liftVec_reduced h5,
    liftVec_reduced h6⟩ rest
theorem key_reads {g : Bytes → P.Stream} {k} (h : k ∈ (fixed g (uniformKey P)).support) : headAt g k.pk = k.K ∧ rowsAt g k.pk = k.K7 := by
  rw [uniformKey, fixed_shared_bind] at h
  simp only [fx_bind, fx_sample, xof, fx_call, fx_pure, PMF.pure_bind, PMF.mem_support_bind_iff,
    PMF.mem_support_pure_iff] at h
  obtain ⟨K, h1, t, h2, _, -, rfl⟩ := h
  refine ⟨uniformHead_reads h1 _, ?_⟩
  exact (Binding.read_t (K7 := ⟨t, _⟩) (liftVec_reduced h2) K _).trans 
    (congrArg (fun d => (⟨t, .draw _ _ _ _ (g (xofIn P 2 d))⟩ : Binding P)) (take_keyBytes K ⟨t, _⟩))
theorem key_law : ((rom P).law (uniformKey P)).map (fun k => (k.K, k.K7)) = keys P := by
  rw [← Env.law_map, rom, Env.law_random, uniformKey, shared, bind_map_left, _root_.map_bind]
  refine (lazy_each _ (pt := fun i => xofIn P 0 (matrixData i)) (fun i j e => matrixData_injective (xofIn_inj.1 e).2) _ _ (fun _ => rfl)
    (fun v => (uniformHead P (.draw P v)).bind fun K => (uniformT P.q 1 P.bind).bind fun t => (bindingLaw P).map fun A => (K, ⟨t, A⟩))
    fun v T e => ?_).trans ?_
  · refine congrArg (uniformHead P (.draw P v)).bind (funext fun K => congrArg (uniformT P.q 1 P.bind).bind (funext fun t => ?_))
    show lazy _ (.ask (xofIn P 2 K.bytes) _) T = _
    rw [lazy, e _ fun i h => absurd (xofIn_inj.1 h).1 (by decide), bindingLaw, PMF.map_comp]
    exact congrArg (unif P.Stream).bind (funext fun s => PMF.bind_const (repeatsLaw P) (.pure (K, (⟨t, .draw _ _ _ _ s⟩ : Binding P))))
  · refine ext_mean fun φ => ?_
    simp only [keys, sharedLaw, ← unif_pi, mean_bind, mean_bind', mean_map, mean_pure']
    exact mean_congr _ fun _ _ => mean_congr _ fun _ _ => mean_comm ..

/-! ## Good ends of a run -/
omit [NeZero P.q] in
theorem host_key (x) (s : St P) (r) (c : Can (host P x s) r) : r.2.1 = s.1 := by
  rcases x with p | e | (⟨i, x, rnd⟩ | i) | e
  · obtain ⟨_, -, rfl⟩ := can_map.1 c; rfl
  · obtain ⟨_, -, c⟩ := can_bind.1 c; obtain ⟨_, -, c⟩ := can_bind.1 c; exact (congrArg (·.2.1) (can_pure.1 c)).symm
  · obtain ⟨_, -, rfl⟩ := can_map.1 c; rfl
  · exact (congrArg (·.2.1) (can_pure.1 c)).symm
  · exact e.elim
def Good (y : Forgery × St P) : Prop := ¬ Loose y.2.1.K y.2.1.K7 ∧ Safe y.2.1 y.2.2.1 y.2.2.2.1
omit [NeZero P.q] in
theorem worst_host (k : Public P) (x) (s : St P) (h : s.1 = k ∧ Safe k s.2.1 s.2.2.1) :
    worst (host P x s) (fun r => ind (¬ (r.2.1 = k ∧ Safe k r.2.2.1 r.2.2.2.1))) ≤ (!x.isLeft).toNat * (4096 * clashes k.K k.K7) := by
  have same {β : Type} (p : Run P β) (c) : worst p (fun _ => ind (¬ (s.1 = k ∧ Safe k s.2.1 s.2.2.1))) ≤ c :=
    worst_le fun _ _ => (ind_neg (not_not.2 h)).trans_le zero_le
  rcases x with p | e | (⟨i, x, rnd⟩ | i) | e
  · exact (worst_map ..).trans_le (same ..)
  · exact (worst_bind ..).trans_le (worst_le fun _ _ => (worst_bind ..).trans_le (same ..))
  · obtain ⟨rfl, h⟩ := h
    refine (worst_map ..).trans_le ((worst_mono fun r _ => ind_mono fun n s => n ⟨rfl, s⟩).trans
      ((worst_simProve _ _ _ x rnd h).trans_eq (by simp)))
  · exact same (pure ()) _
  · exact e.elim
theorem bad_le {A : Player P Forgery} {N : ℕ} (hA : Sends Sum.isLeft A N) :
    mean ((Env.random (laws P)).law ((play P).run A ())) (fun y => ind (¬ Good y)) ≤ spoilt P (4096 * N) := by
  rw [play_run, spoilt, ← key_law, mean_map, ← law_left]
  refine (mean_law_bind ..).trans (mean_mono _ fun k _ => ?_)
  refine (worst_mono (g' := fun r => ind (Loose k.K k.K7) + ind (¬ (r.2.1 = k ∧ Safe k r.2.2.1 r.2.2.2.1))) fun r _ =>
    (ind_mono fun n => ?_).trans (ind_or_le ..)).trans ((worst_add ..).trans (add_le_add (worst_le fun _ _ => le_rfl) ?_))
  · refine by_contra fun m => n ?_
    obtain ⟨a, rfl, b⟩ := by simpa only [not_or, not_not] using m
    exact ⟨a, b⟩
  · refine (worst_calls (worst_host k) (hA _) ⟨rfl, fun _ h => absurd h List.not_mem_nil⟩).trans_eq ?_
    rw [← mul_assoc, mul_comm _ 4096]; push_cast; rfl
omit [NeZero P.q] in
theorem noDraw_lookup (s : Notes P) (p) : NoDraw (lookup (ask P) s p) := by
  unfold lookup; cases List.find? _ _
  exacts [fun _ => trivial, trivial]
omit [NeZero P.q] in
theorem eval_lookup (g : Qrom.Table (Valued P)) {s : Notes P} {p} (h : ∀ e ∈ s.1, e.1 ≠ p) : eval g (lookup (ask P) s p) = base g p := by
  rw [lookup, List.find?_eq_none.2 (by simpa using h)]; rfl
/-- A good run that is won passes the check. -/
theorem wins (g : Qrom.Table (Valued P)) (A : Player P Forgery) {y} (hy : y ∈ (fixed g ((play P).run A ())).support)
    (good : Good y) (w : eval g (verdict P y)) : eval (base g) (check P (y.2.1.pk, y.1.2)) := by
  rw [play_run, fx_bind, PMF.mem_support_bind_iff, fixed_left] at hy
  obtain ⟨k, hk, hy⟩ := hy
  obtain rfl : y.2.1 = k := can_serve (I := fun s => s.1 = k) (fun x s r e c => (host_key x s r c).trans e) rfl (can_of_fixed hy)
  obtain ⟨e1, e2⟩ : headAt (base g) _ = _ ∧ rowsAt (base g) _ = _ := key_reads hk
  rw [verdict, eval_map, eval_via] at w
  have off {p} (h : kind P p ≠ .hash 1) : eval g (lookup (ask P) y.2.2.2 p) = base g p := eval_lookup g fun e he ep => by
    obtain ⟨x, d, ed⟩ := (good.2 e he).1
    exact h (by rw [← ep, ed, kind_hash (pk_length _)])
  have f1 : headAt (fun p => eval g (lookup (ask P) y.2.2.2 p)) y.2.1.pk = y.2.1.K :=
    (congrArg (fun s => Head.read P (.draw P s) _) (funext fun i => off (by rw [kind_matrix]; decide))).trans e1
  have f2 : rowsAt (fun p => eval g (lookup (ask P) y.2.2.2 p)) y.2.1.pk = y.2.1.K7 :=
    (congrArg (Binding.read P · _) (off (by simp))).trans e2
  have f3 : vecAt (fun p => eval g (lookup (ask P) y.2.2.2 p)) y.2.1.pk y.1.2.1 = vecAt (base g) y.2.1.pk y.1.2.1 :=
    congrArg (inputVec P) (off (by simp [kind_hash (pk_length _)]))
  obtain ⟨n, zero, bits⟩ := accepted w.1
  rw [f1] at zero
  rw [f1, f2, f3, eval_lookup g fun e he ep => w.2 ?_] at bits
  · exact (eval_check (pk_length _) n).2 (by rw [e1, e2]; exact ⟨good.1, bits⟩)
  · simpa using (good.2 e he).2 _ _ _ _ (List.length_take_of_le n) zero ep

omit [NeZero P.q] in
theorem noDraw_verdict (y) : NoDraw (verdict P y) := noDraw_map _ (noDraw_via (verify_noDraw ..) (noDraw_lookup _))
theorem good_le (hP : P.Sized) {A : Player P Forgery} {q d h : ℕ} (c : Counted all (mark P) 1 q d h ((play P).run A ())) :
    (Env.random (laws P)).Pr ((play P).run A () >>= fun y => (· ∧ Good y) <$> verdict P y) ≤ work q d (h + 1) / 2 ^ P.T := by
  have : ∀ z, Countable (Valued P z) := fun | .inl _ => inferInstance | .inr _ => inferInstance
  refine (search (n := 1) (l := 1) (by positivity) (rare hP) c _ (fun y => [(y.2.1.pk, y.1.2)]) (fun c => left (check P c))
    (fun c => noDraw_via (noDraw_check c) fun _ _ => trivial)
    (fun c => Prog.Calls.via (k := 1) (fun x => (Prog.Calls.call (R := Valued P) (.inl x)).mono (by simp [mark])) (calls_check c))
    (fun g c e => ?_) fun g y hy w => ?_).trans_eq (by simp [div_eq_mul_inv])
  · rw [eval_left] at e
    obtain ⟨z, hz, l⟩ := found c e
    exact ⟨.inl z, by rw [asked_left]; exact List.mem_map_of_mem hz, l⟩
  · rw [fixed_eval g (noDraw_map _ (noDraw_verdict y)), PMF.support_pure, eval_map] at w
    have w := of_eq_true (Set.mem_singleton_iff.1 w).symm
    exact ⟨_, .head _, by rw [eval_left]; exact wins g _ hy w.2 w.1⟩
omit [NeZero P.q] in
theorem pr_split {Q β : Type} {R : Q → Type} (E : Env Q R) (p : Prog Q R β) (f : β → Prog Q R Prop) (G : β → Prop) :
    E.Pr (p >>= f) ≤ E.Pr (p >>= fun y => (· ∧ G y) <$> f y) + (mean (E.law p) fun y => ind (¬ G y)).toReal := by
  have b := E.pr_le_add_of_imp (p >>= fun y => (·, y) <$> f y)
    (A := Prod.fst) (B := fun r => r.1 ∧ G r.2) (C := fun r => ¬ G r.2) fun r _ w => by tauto
  simp only [_root_.map_bind, Functor.map_map, id_map'] at b
  refine b.trans (add_le_add_right (ENNReal.toReal_mono (mean_ind_ne_top _ _) ?_) _)
  rw [← mean_ind_true]
  exact (mean_law_bind ..).trans (mean_mono _ fun y _ => (worst_map ..).trans_le (worst_le fun _ _ => le_rfl))
theorem after6 : After6 := fun P _ hP A q d h N cA sA _ => by
  have e : uniformGame P ((Step6.tester P).run A.shadow) = (Env.random (laws P)).Pr ((play P).run A.shadow () >>= verdict P) := by
    rw [← split]; exact congrArg (fun l : PMF Prop => (l True).toReal) (law_aside _)
  refine (e.trans_le (pr_split _ _ _ Good)).trans (add_le_add (good_le hP (counted_play cA)) (ENNReal.toReal_mono ?_ (bad_le sA)))
  exact ne_top_of_le_ne_top (by finiteness) (mean_le (c := 1 + (4096 * N : ℕ) * 1) _ fun k _ =>
    add_le_add (ind_le_one _) (mul_le_mul_right (mean_ind_le_one ..) _))
end Vrf.Lattice.Altered
