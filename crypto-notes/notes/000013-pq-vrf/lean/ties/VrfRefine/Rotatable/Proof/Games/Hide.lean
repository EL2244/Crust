import VrfRefine.Rotatable.Proof.Games.Reply
import Vrf.Nizk.Proof.Inline
/-! # Hiding, from the model's proof system to the crate -/
noncomputable section
namespace VrfRefine.Rotatable.Play
open Classical Aeneas Aeneas.Std Result Aeneas.Std.WP rotatable_vrf Vrf.Transparency Vrf.Transparency.Bytes Vrf.Vole Vrf.Math Common
open Rust (bytes unbytes)
open Vrf.Nizk (Ask Asker own System)
open Vrf.Core (anyOf)
variable {cap D t : ℕ} {g : Table cap} {long : Bool} (h : ∀ long, Builds long)

theorem secret_facts {b k} (m : k ∈ val g (readSecret long b)) :
    (keys long).opens k.2 k.1 ∧ ∃ s < 2 ^ 128, k.2.h = el (val g (H 320 (.seed s))) := by
  unfold readSecret at m; split at m
  · simp only [secret, pub, val_map, val_bind, val_pure, Option.mem_def, Option.some.injEq] at m
    subst m; exact ⟨rfl, _, Nat.mod_lt _ (by positivity), rfl⟩
  · cases m
theorem label_onto (k : Key long × Pub) (y : F320) :
    (keys long).label k.1 k.2 (((if k.2.odd then Nets.E k.1 y else (Nets.E k.1).symm y) - k.2.β) / k.2.α) = y := by
  show label _ _ _ = y
  have := k.2.α.ne_zero
  cases e : k.2.odd <;> simp [label] <;> field_simp <;> simp
theorem rel_iff (s : Claim) (k : Keys2 long) : rel (long, s) ⟨long, k⟩ ↔ (Alternating.labelling (S := Word 127) Nets.E).rel s.says k := by
  simp [rel, Vrf.Nizk.pick]
theorem lookup_eq {n n' b c} {k : Key long × Pub} (s : Fin n → F320 × F320) (s' : Fin n' → F320 × F320) (a : List.ofFn s = List.ofFn s') :
    (lookup (cap := cap) long n b).prove c (k.2, s) ((direct ..).fill (keys long) (k.2, s) fun _ => k.1) =
      (lookup long n' b).prove c (k.2, s') ((direct ..).fill (keys long) (k.2, s') fun _ => k.1) := by
  obtain rfl : n = n' := by simpa using congrArg List.length a
  rw [List.ofFn_injective a]
/-- The model's server draws its coins and replies. -/
def host (D : ℕ) (o : Order) : Run cap (Option Bytes) :=
  if o.2.large D then pure none else sample (unif (Fin 2048 → Word 128)) >>= fun c => reply h o (read c)
theorem fixed_host [X : Ext] (E : ∀ long, Evaluates g long) (P : ∀ long, Proves g long) (Ro : ∀ long, Rotates g long) (o : Order) :
    fixed g (if o.2.large D then pure none else (fun s => got (proof o (unbytes (.ofFn s)))) <$>
      sample (unif (Fin (2 ^ 15) → Fin 256))) = fixed g (host h D o) := by
  unfold host; split
  · rfl
  next n =>
  have l := takes_le n
  have (n : ℕ) (l : takes o.2 ≤ n) : (unif (Fin (16 * n) → Fin 256)).map (fun s => got (proof o (unbytes (.ofFn s)))) =
      (unif (Fin n → Word 128)).bind fun c => fixed g (reply h o (read c)) := by
    rw [← unif_coins n, PMF.bind_map]
    refine congrArg _ (funext fun s => ?_)
    rw [Function.comp_apply, Function.comp_apply, fixed_eq_val g (noDraw_reply ..), proof_eq h E P Ro o _ (by simp; omega), got_ok,
      Rust.bytes_unbytes, reply_congr h o fun i hi => (read_lt (fun i : Fin n => coins (.ofFn s) i) (hi.trans_le l)).symm]
  rw [fixed_bind, Vrf.Hash.fixed_sample, fixed_map, Vrf.Hash.fixed_sample]
  exact this 2048 l
theorem fixed_via {Q α : Type} {R : Q → Type} {a b : (x : Q) → Run cap (R x)} (e : ∀ x, fixed g (a x) = fixed g (b x)) (p : Prog Q R α) :
    fixed g (p.via a) = fixed g (p.via b) := by
  induction p using Prog.induction_do with
  | hp a => rfl
  | hs β l k ih => simp only [via_bind, via_sample, fixed_bind, ih]
  | hc x k ih => simp only [via_bind, via_call, fixed_bind, ih, e]
theorem real_via {Q α Z S W P K : Type} {R : Q → Type} {V : Z → Type} {rel : S → W → Prop} {Γ : System rel V P K} (g : (z : Z) → V z)
    {a : (x : Q) → Asker Nothing V S W P (R x)} {b : (x : Q) → Prog Z V (R x)}
    (e : ∀ x L, fixed g (Hop.raise (Prod.fst <$> (a x).serve Γ.realHost L)) = fixed g (b x)) (p : Prog Q R α) (L) :
    fixed g (Hop.raise (Prod.fst <$> (p.via a).serve Γ.realHost L)) = fixed g (p.via b) := by
  induction p using Prog.induction_do generalizing L with
  | hp a => rfl
  | hs β l k ih => simp only [via_bind, via_sample, serve_seq, serve_sample, bind_map_left, _root_.map_bind, Hop.raise_bind, fixed_bind, ih]; rfl
  | hc x k ih =>
    simp only [via_bind, via_call, serve_seq, _root_.map_bind, Hop.raise_bind, fixed_bind, ih]
    rw [← e x L, Hop.raise_map, fixed_map, PMF.bind_map]; rfl

variable (free : ∀ s < 2 ^ 128, ¬ val g (barred s))
include free
theorem lives {b k} (m : k ∈ val g (readSecret long b)) (u) : (keys long).fill k.2 u ≠ 0 :=
  let ⟨_, s, a, e⟩ := secret_facts m; live e (free s a) u
omit free in
/-- The server's reply has the law of the system's proof P. -/
def SameLaw (μ : PMF (Fin 2048 → Word 128)) (P : Bool × Claim → (Σ long, Keys2 long) → PMF (Option Bytes)) (o : Order) : Prop :=
  (μ.bind fun a => fixed g (reply h o (read a))) = (val g (order o)).elim (.pure none) fun c =>
    if rel c.1 c.2.1 then (P c.1 c.2.1).map (Option.map (c.2.2 ++ ·)) else .pure none
section
variable {μ} {P : Bool × Claim → (Σ long, Keys2 long) → PMF (Option Bytes)}
  (pe : ∀ long c k, (jobOf (cap := cap) h D (long, c)).ok → Live (long, c) → P (long, c) ⟨long, k⟩ = PMF.bind μ fun a =>
    fixed g ((jobOf h D (long, c)).F.prove (read a) (jobOf (cap := cap) h D (long, c)).s ((jobOf (cap := cap) h D (long, c)).fill k)))
include pe
theorem as_key (sk) : SameLaw (g := g) h μ P (long, .key sk) := by
  unfold SameLaw
  have nil (p : PMF (Option Bytes)) : p.map (Option.map ([] ++ ·)) = p := by simp [PMF.map_id]
  simp only [order, reply, onSecret, val_map, fixed_bind, fixed_eq_val g (noDraw_readSecret _), PMF.pure_bind]
  cases e : val g (readSecret long (bytes sk.val)) with
  | none => exact PMF.bind_const ..
  | some k =>
    rw [Option.map_some, Option.elim_some, if_pos ((rel_iff (.key k.2) (k.1, k.1)).2 ⟨(secret_facts e).1, rfl, nofun⟩), nil,
      pe long (.key k.2) _ trivial fun p m => by cases List.mem_singleton.1 m; exact lives free e]
    refine congrArg _ (funext fun c => congrArg _ ?_)
    rw [Option.elim_some, proveKey]
    exact lookup_eq _ _ rfl
theorem as_labels (hD : D ≤ 2 ^ 16) (sk xs) (n : ¬ D < xs.val.length) : SameLaw (g := g) h μ P (long, .labels sk xs) := by
  unfold SameLaw
  simp only [order, reply, onSecret, val_bind, val_pure, val_mapM, fixed_bind, fixed_eq_val g (noDraw_readSecret _), PMF.pure_bind, List.map_map]
  cases e : val g (readSecret long (bytes sk.val)) with
  | none => exact PMF.bind_const ..
  | some k =>
    have n : xs.val.length ≤ D := not_lt.1 n
    rw [Option.map_some, Option.elim_some]
    generalize hl : xs.val.map (_ ∘ _ : _ → F320 × F320) = l
    have ok : l.length ≤ D := by rw [← hl, List.length_map]; exact n
    rw [if_pos ((rel_iff (.labels k.2 l) (k.1, k.1)).2 ⟨(secret_facts e).1, rfl, by
        rw [← hl]; exact List.forall_mem_map.2 fun _ _ => rfl⟩),
      pe long (.labels k.2 l) _ ok fun p m => by cases List.mem_singleton.1 m; exact lives free e, PMF.map_bind]
    refine congrArg _ (funext fun c => ?_)
    have el : (List.ofFn fun i : Fin xs.val.length => (val g (input (bytes xs.val[i].val)),
        (keys long).label k.1 k.2 (val g (input (bytes xs.val[i].val))))) = l := by
      rw [← hl]; exact List.ext_getElem (by simp) fun _ _ _ => by simp
    rw [Option.elim_some, proveLabels, fixed_bind_val g (noDraw_each fun _ => noDraw_input _), val_each, fixed_map]
    simp only [if_pos (show xs.val.length ≤ 65536 from n.trans hD), el]
    exact congrArg _ (congrArg _ (lookup_eq _ _ (el.trans (List.ofFn_get l).symm)))
theorem as_rotation (pn : ∀ s w, ¬ (jobOf (cap := cap) h D s).ok → P s w = .pure none) (old new y y') :
    SameLaw (g := g) h μ P (long, .rotation old new y y') := by
  unfold SameLaw
  have nil (p : PMF (Option Bytes)) : p.map (Option.map ([] ++ ·)) = p := by simp [PMF.map_id]
  simp only [order, reply, onSecret, val_bind, val_pure, fixed_bind, fixed_eq_val g (noDraw_readSecret _), PMF.pure_bind]
  rcases e : val g (readSecret long (bytes old.val)) with _ | k
  · exact PMF.bind_const ..
  simp only [Option.elim_some, fixed_bind, fixed_eq_val g (noDraw_readSecret _), PMF.pure_bind, Option.bind_some]
  rcases e' : val g (readSecret long (bytes new.val)) with _ | k'
  · exact PMF.bind_const ..
  simp only [Option.elim_some, Option.bind_some]
  by_cases len : y.val.length = y'.val.length
  swap
  · rw [if_neg len, funext fun c => congrArg (fixed g) (if_neg fun a => len (by simpa using (congrArg List.length a.2).symm))]
    exact PMF.bind_const ..
  have len' : (y.val.map lab).length = (y'.val.map lab).length := by simpa using len
  generalize y.val.map lab = u, y'.val.map lab = u' at *
  obtain ⟨l, rfl, rfl⟩ : ∃ l : List (F320 × F320), l.map (·.1) = u ∧ l.map (·.2) = u' :=
    ⟨_, List.map_fst_zip len'.le, List.map_snd_zip len'.ge⟩
  rw [if_pos len, Option.elim_some, ← List.zip_of_prod rfl rfl]
  have iff : rel (long, .rotation k.2 k'.2 l) ⟨long, k.1, k'.1⟩ ↔ k.2.odd ≠ k'.2.odd ∧ l.map (·.2) = (l.map (·.1)).map (relabel k k') := by
    rw [rel_iff, List.map_map, List.map_inj_left]
    refine ⟨fun ⟨_, _, ⟨j, o, o'⟩, r⟩ => ⟨by rw [show k.2.odd = _ from o, show k'.2.odd = _ from o']; simp, fun x m => ?_⟩,
      fun ⟨a, r⟩ => ⟨(secret_facts e).1, (secret_facts e').1, ⟨k.2.odd.toNat, ?_, ?_⟩, fun x m => ⟨_, label_onto k _, (r x m).symm⟩⟩⟩
    · obtain ⟨u, e₁, e₂⟩ := r x m
      exact e₂.symm.trans ((relabel_label k k' u).symm.trans (congrArg _ e₁))
    · show k.2.odd = _; cases k.2.odd <;> rfl
    · show k'.2.odd = _; revert a; cases k.2.odd <;> cases k'.2.odd <;> simp
  simp only [← iff]
  split
  swap; · exact PMF.bind_const ..
  have lv : Live (long, .rotation k.2 k'.2 l) := fun p m => by
    rcases List.mem_pair.1 m with rfl | rfl; exacts [lives free e, lives free e']
  rw [nil]
  by_cases ok : (jobOf (cap := cap) h D (long, .rotation k.2 k'.2 l)).ok
  · rw [pe long _ _ ok lv]
    refine congrArg _ (funext fun c => ?_)
    rw [proveRotation, sized_eq, if_pos (by exact ok)]
    dsimp only [jobOf, job]; rfl
  · rw [pn _ _ ok]
    refine (congrArg (PMF.bind _) (funext fun c => ?_)).trans (PMF.bind_const ..)
    rw [proveRotation, sized_eq, if_neg (by exact ok)]; rfl
end
theorem proves_as (hD : D ≤ 2 ^ 16) (o : Order) (n : ¬ o.2.large D) : SameLaw (g := g) h (unif _)
    (fun s w => fixed g ((system (cap := cap) h D t (2 ^ 32)).prove s w)) o := by
  have pe (long c k) (ok : (jobOf (cap := cap) h D (long, c)).ok) (lv : Live (long, c)) := (congrArg (fixed g) (prove_eq (t := t) (k := k) ok lv)).trans
    ((fixed_draw _ fun _ => fixed_prove (kind (D := D) (h := h) (long, c) ok).plain _ _).trans
      ((fixed_bind ..).trans (congrArg (PMF.bind · _) (Vrf.Hash.fixed_sample ..))))
  obtain ⟨long, sk | ⟨sk, xs⟩ | ⟨old, new, y, y'⟩⟩ := o
  exacts [as_key h free pe _, as_labels h free pe hD _ _ n,
    as_rotation h free pe (fun _ _ n => congrArg (fixed g) (if_neg fun a => n a.1)) ..]
omit free
theorem noDraw_order : ∀ o, NoDraw (order (cap := cap) o)
  | (_, .key _) => noDraw_map _ (noDraw_readSecret _)
  | (_, .labels ..) => noDraw_bind (noDraw_readSecret _) fun _ => noDraw_bind (noDraw_mapM (fun _ => noDraw_input _) _) fun _ => trivial
  | (_, .rotation ..) => noDraw_bind (noDraw_readSecret _) fun _ => noDraw_bind (noDraw_readSecret _) fun _ => trivial
theorem calls_readSecret (b) : Law.Calls (fun _ => true) (readSecret (cap := cap) long b) 4 := by
  unfold readSecret; split
  · exact lawCalls_map _ (lawCalls_bind (calls_H _ _) fun _ => lawCalls_map _ (lawCalls_bind (calls_H _ _) fun _ =>
      lawCalls_bind (calls_H _ _) fun _ => lawCalls_bind (b := 0) (calls_H _ _) fun _ => by trivial))
  · trivial
theorem calls_order : ∀ o : Order, ¬ o.2.large D → Law.Calls (fun _ => true) (order (cap := cap) o) (D + 8)
  | (_, .key _), _ => lawCalls_map _ (lawCalls_mono (calls_readSecret _) (by omega))
  | (_, .labels _ xs), (n : ¬ D < xs.val.length) => lawCalls_mono (lawCalls_bind (calls_readSecret _) fun _ => lawCalls_bind (b := 0)
      (calls_mapM (n := 1) (fun _ => lawCalls_map _ (calls_H _ _)) _) fun _ => by trivial) (by omega)
  | (_, .rotation ..), _ => lawCalls_mono (lawCalls_bind (calls_readSecret _) fun _ => lawCalls_bind (b := 0) (calls_readSecret _)
      fun _ => by trivial) (by omega)
theorem calls_via_two {Q Q' α : Type} {R : Q → Type} {R' : Q' → Type} {o₁ o₂ : Q → Bool} {o' : Q' → Bool} {d q n : ℕ}
    {v : (x : Q) → Prog Q' R' (R x)} (hv : ∀ x, Law.Calls o' (v x) ((o₁ x).toNat + d * (o₂ x).toNat)) {B : Prog Q R α}
    (a : Law.Calls o₁ B q) (b : Law.Calls o₂ B n) : Law.Calls o' (B.via v) (q + d * n) := by
  induction B generalizing q n with
  | ret => trivial
  | draw p k ih => exact fun x m => ih x (a x m) (b x m)
  | ask x k ih =>
    refine lawCalls_mono (lawCalls_bind (hv x) fun r => ih r (a.2 r) (b.2 r)) (le_of_eq ?_)
    have := a.1; have := Nat.mul_le_mul_left d b.1
    rw [Nat.mul_sub]; omega
theorem asker_fits {B : Client cap} {q n} (a : Law.Calls Sum.isLeft B q) (b : Law.Calls Sum.isRight B n) :
    (asker D B).Fits (q + (D + 8) * n) n := by
  have one (o : Order) : (if o.2.large D then pure none else Ask.own (order o) >>= fun c => c.elim (pure none) fun c =>
      Option.map (c.2.2 ++ ·) <$> call (Ask.prove c.1 c.2.1) : Asker Nothing (Ans cap) _ _ Bytes _).Fits (D + 8) 1 := by
    split
    · exact .pure _
    · exact (Ask.own_fits (calls_order o ‹_›)).bind (q' := 0) (n' := 1) fun | none => .pure _ | some c => (Asker.Fits.prove ..).map _
  exact ⟨calls_via_two (fun | .inl _ => (Asker.Fits.hash _).1 | .inr o => lawCalls_mono (one o).1 (by simp)) a b,
    Vrf.Nizk.calls_via_one (fun | .inl _ => (Asker.Fits.hash _).2 | .inr o => (one o).2) b⟩

def hosted (D : ℕ) (B : Client cap) : Run cap Prop := B.via fun | .inl z => call z | .inr o => host h D o
theorem real_eq (free : ∀ s < 2 ^ 128, ¬ val g (barred s)) (hD : D ≤ 2 ^ 16) (B : Client cap) :
    fixed g (Hop.raise ((system h D t (2 ^ 32)).real (asker D B))) = fixed g (hosted h D B) := by
  have m := proves_as (t := t) h free hD
  have once : ¬ (system (cap := cap) h D t (2 ^ 32)).once := id
  generalize system h D t (2 ^ 32) = Γ at *
  refine real_via g ?_ B []
  rintro (z | o) L
  · rfl
  by_cases n : o.2.large D
  · simp only [host, if_pos n]; rfl
  simp only [host, if_neg n, serve_seq, System.real_own, bind_map_left, _root_.map_bind, Hop.raise_bind,
    show Hop.raise (own (order o)) = order o from Hop.raise_lower _, fixed_bind_val g (noDraw_order o)]
  rw [fixed_bind, Vrf.Hash.fixed_sample, m o n]
  rcases val g (order o) with _ | c
  · rfl
  simp only [Option.elim_some, serve_map, serve_call, System.realHost, System.Admits, once, false_imp_iff, and_true]
  split
  · simp only [Functor.map_map, Hop.raise_map, fixed_map]; rw [show Hop.raise (own _) = _ from Hop.raise_lower _]
  · rfl
theorem mean_near {f : Table cap → ℝ} {p p' bad : Run cap Prop} (e : ∀ g, f g = (Env.fixed g).Pr p) (nb : NoDraw bad)
    (near : ∀ g, ¬ val g bad → fixed g p' = fixed g p) {a b : ℝ} (up : (Env.random (law cap)).Pr p' ≤ a) (down : -(Env.random (law cap)).Pr p' ≤ b)
    {ε} (rare : (Env.random (law cap)).Pr bad ≤ ε) : Mean f (a + ε) ∧ Mean (fun g => -f g) (b + ε) := by
  have near (g) : |f g - (Env.fixed g).Pr p'| ≤ (Env.fixed g).Pr bad := by
    rw [e]
    by_cases c : val g bad
    · rw [show (Env.fixed g).Pr bad = 1 by rw [Env.Pr, Env.law_fixed, fixed_eq_val g nb, eq_true c, PMF.pure_apply_self]; rfl]
      exact abs_sub_le_iff.2 ⟨(sub_le_self _ (Env.pr_nonneg ..)).trans (Env.pr_le_one ..), (sub_le_self _ (Env.pr_nonneg ..)).trans (Env.pr_le_one ..)⟩
    · rw [Env.Pr, Env.Pr, Env.law_fixed, Env.law_fixed, near g c, sub_self, abs_zero]; exact Env.pr_nonneg ..
  have M := (Vrf.Core.Proof.means Pt (Ans cap)).2 (law cap)
  have i : MeasureTheory.Integrable f (uniform cap) := by rw [funext e]; exact (M _).1
  have u := (MeasureTheory.integral_mono i ((M p').1.add (M bad).1) fun g => sub_le_iff_le_add'.1 (abs_sub_le_iff.1 (near g)).1).trans_eq
    (MeasureTheory.integral_add (M p').1 (M bad).1)
  have d := (MeasureTheory.integral_mono (M p').1 (i.add (M bad).1) fun g => sub_le_iff_le_add'.1 (abs_sub_le_iff.1 (near g)).2).trans_eq
    (MeasureTheory.integral_add i (M bad).1)
  rw [(M p').2] at up down; rw [(M bad).2] at rare
  refine ⟨⟨i, u.trans (add_le_add up rare)⟩, i.neg, ?_⟩
  rw [MeasureTheory.integral_neg]
  exact neg_le_iff_add_nonneg'.2 (by linarith!)
theorem hidden_of (hi : Hides) (E : ForAll Evaluates) (P : ForAll Proves) (Ro : ForAll Rotates) : InRom Hidden := by
  intro cap F hc hF h D t B q n hD ht a b
  obtain ⟨N, hN⟩ : ∃ N, N = 2 ^ 128 := ⟨_, rfl⟩
  have z := (hi cap h D t _ (by omega) ht le_rfl).zk .closed (asker_fits (D := D) a b)
  rw [System.zk, System.hit, pr_rom, pr_rom, pr_rom, abs_sub_le_iff,
    show ((q + (D + 8) * n : ℕ) : ℝ) + 2 * n * most D = q + n * (D + 8 + 2 * most D : ℕ) by push_cast; ring] at z
  have st := mul_le_mul_of_nonneg_left (stuck_le (cap := cap) (by omega)) (Nat.cast_nonneg n)
  rw [mul_one_div] at st
  have := mean_near (f := fun g => (Env.fixed g).Pr (serving D (F g) B)) (p := hosted h D B) (bad := anyOf (List.range N) barred) (fun g => by
      rw [Env.Pr, Env.Pr, Env.law_fixed, Env.law_fixed, serving, hosted, fixed_via]
      rintro (_ | o)
      exacts [rfl, fixed_host (X := F g) h (E cap g _ · hc (hF g)) (P cap g _ · hc (hF g)) (Ro cap g _ · hc (hF g)) o])
    (noDraw_anyOf noDraw_barred _) (fun g c => real_eq (t := t) h (fun s l k => c ((val_anyOf ..).2 ⟨s, List.mem_range.2 (hN ▸ l), k⟩)) hD B)
    (sub_le_iff_le_add'.1 z.1) (neg_le_sub_iff_le_add'.2 (sub_le_iff_le_add'.1 z.2))
    (ε := 1 / 2 ^ 192) ((pr_anyOf _ noDraw_barred (pr_barred (by omega))).trans_eq (by
      rw [List.length_range, hN, show 320 = 128 + 192 from rfl, pow_add, Nat.cast_pow, Nat.cast_ofNat]; field_simp))
  exact ⟨⟨this.1.1, this.1.2.trans (by simp only [simulated, recovers, leak]; linarith)⟩,
    this.2.1, this.2.2.trans (by simp only [simulated, recovers, leak]; linarith)⟩
end VrfRefine.Rotatable.Play
