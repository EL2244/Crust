import VrfRefine.Rotatable.Proof.Privacy.Code
import VrfRefine.Rotatable.Proof.Games.Stalls
import Vrf.Transparency.Proof.Bytes.Back.Complete
/-! # The server as the prover of the proof system, with fewer counters -/
noncomputable section
namespace VrfRefine.Rotatable.Play
open Classical Aeneas Aeneas.Std Result Aeneas.Std.WP rotatable_vrf Vrf.Transparency Vrf.Transparency.Bytes Vrf.Vole Common
open Vrf.Math (F320)
open Rust (bytes unbytes)
open Vrf.Nizk MeasureTheory
open Vrf.Core (anyOf)
variable {cap N D t c : ℕ} {α : Type} {long : Bool} {g : Table cap} (h : ∀ long, Builds long)

def claimOf (k k' : Key long × Pub) : Told → Run cap (Claim × Keys2 long × Bytes)
  | .direct _ [] => pure (.key k.2, (k.1, k.1), [])
  | .direct _ l => (fun u => let m := u.map fun u => (u, (keys long).label k.1 k.2 u)
      (.labels k.2 m, (k.1, k.1), m.flatMap fun a => le 40 (num320 a.2))) <$> (l.map (·.1)).mapM fun x => input (bytes x.val)
  | .rotate _ _ l => pure (.rotation k.2 k'.2 (l.map (Prod.map lab lab)), (k.1, k'.1), [])
theorem noDraw_claimOf (k k' : Key long × Pub) : ∀ σ, NoDraw (claimOf (cap := cap) k k' σ)
  | .direct _ [] | .rotate .. => trivial
  | .direct _ (_ :: _) => noDraw_map _ (noDraw_mapM (fun _ => noDraw_input _) _)
def proved (D t c : ℕ) (x : Claim × Keys2 long × Bytes) : Run cap (Option Bytes) :=
  if rel (long, x.1) ⟨long, x.2.1⟩ then Option.map (x.2.2 ++ ·) <$> (system h D t c).prove (long, x.1) ⟨long, x.2.1⟩ else pure none
def byModel (D t c : ℕ) (k k' : Key long × Pub) (σ : Told) : Run cap (Option Bytes) := claimOf k k' σ >>= proved h D t c
theorem proved_none {x : Claim × Keys2 long × Bytes} (n : ¬ (jobOf (cap := cap) h D (long, x.1)).ok) : proved (cap := cap) h D t c x = pure none := by
  rw [proved, show (system (cap := cap) h D t c).prove _ _ = _ from if_neg fun a => n a.1]; split <;> rfl
theorem slice_some {l : List α} (n : l.length ≤ 2 ^ 20) : ∃ y, slice l = some y ∧ y.val = l :=
  ⟨_, dif_pos (by scalar_tac), by simp⟩
theorem server_eq (free : ∀ s < 2 ^ 128, ¬ val g (barred s)) (hD : D ≤ 2 ^ 16) {k k' : Key long × Pub} (a : Good g k) (a' : Good g k') (σ : Told) :
    fixed g (byServer h D k k' σ) = fixed g (byModel h D t (2 ^ 32) k k' σ) := by
  rw [byModel, fixed_bind_val g (noDraw_claimOf ..)]
  have fits {o} (e : ordered (sk k) (sk k') σ = some o) (n : ¬ o.large D) (v : val g (order (long, o)) = let x := val g (claimOf k k' σ)
      some ((long, x.1), ⟨long, x.2.1⟩, x.2.2)) : fixed g (byServer h D k k' σ) = fixed g (proved h D t (2 ^ 32) (val g (claimOf k k' σ))) := by
    rw [byServer, e, Option.elim_some, host, if_neg n, fixed_bind, Vrf.Hash.fixed_sample, proves_as (t := t) h free hD (long, o) n, v, proved]
    dsimp only [Option.elim_some]
    split
    exacts [(fixed_map ..).symm, rfl]
  have big (n : ∀ o ∈ ordered (sk k) (sk k') σ, o.large D) : byServer (cap := cap) h D k k' σ = pure none := by
    rw [byServer]
    cases e : ordered (sk k) (sk k') σ
    exacts [rfl, if_pos (n _ e)]
  have len {β} {l : List β} {y} (e : y ∈ slice l) : y.val.length = l.length := by
    unfold slice at e; split at e <;> cases e; simp
  unfold Good at a a'
  rcases σ with ⟨p, _ | ⟨x, l⟩⟩ | ⟨p, p', l⟩
  · exact fits rfl id (by simp only [order, val_map, a]; rfl)
  · by_cases n : (x :: l).length ≤ D
    · obtain ⟨y, e, ey⟩ := slice_some (l := (x :: l).map (·.1)) (by rw [List.length_map]; omega)
      exact fits (congrArg (Option.map _) e) (by simpa [Task.large, ey] using n) (by simp only [order, claimOf, val_map, val_bind, a, ey]; rfl)
    · rw [big, proved_none]
      · rw [claimOf, val_map, val_mapM]
        · exact fun b : List.length _ ≤ D => n (by simpa using b)
        · nofun
      · intro o m
        obtain ⟨y, e, rfl⟩ := Option.mem_map.1 m
        simpa [Task.large, len e] using n
  · by_cases n : l.length ≤ 2 ^ 20
    · obtain ⟨y, e, ey⟩ := slice_some (l := l.map (·.1)) (by rwa [List.length_map])
      obtain ⟨y', e', ey'⟩ := slice_some (l := l.map (·.2)) (by rwa [List.length_map])
      refine fits (o := .rotation _ _ y y') (by simp only [ordered, e, e']; rfl) (by simpa [Task.large, ey] using n) ?_
      simp only [order, claimOf, val_pure, val_bind, a, a', ey, ey', Option.bind_some, List.length_map, if_true, List.map_map, List.zip_map']
      rfl
    · rw [big, proved_none]
      · rintro ⟨-, b, e⟩
        simp only [List.length_map] at b e
        exact n (e.trans_le (Nat.pow_le_pow_right two_pos (by omega)))
      · intro o m
        obtain ⟨y, e, m⟩ := Option.mem_bind_iff.1 m
        obtain ⟨y', -, rfl⟩ := Option.mem_map.1 m
        simpa [Task.large, len e] using n

/-! ## Fewer counters -/
def Takes (v : Fin (2 ^ cap)) : Prop := (Form.pass 0 (v.val % 2 ^ 137)).filter (Form.seeds ·.2 ≤ 106) ≠ none
/-- At some digest the first c counters fail. -/
def slow (cap a c : ℕ) : Run cap Prop := anyOf (.range a) fun h => Not <$> anyOf (.range c) fun i => Takes <$> call (Pt.last h i)
theorem noDraw_slow {a} : NoDraw (slow cap a c) := noDraw_anyOf (fun _ => noDraw_map _ (noDraw_anyOf (fun _ => noDraw_map _ (noDraw_call _)) _)) _
theorem val_slow {a} : val g (slow cap a c) ↔ ∃ h < a, ∀ i < c, ¬ Takes (g (.last h i)) := by
  simp only [slow, val_anyOf, val_map, List.mem_range, not_exists, not_and]; rfl
theorem pr_slow (hc : 137 ≤ cap) (a) : (Env.random (law cap)).Pr (slow cap a c) ≤ a * (1 - 7 / 2 ^ 16) ^ c := by
  let E := {g : Table cap | ∃ h < a, ∀ i < c, ¬ Takes (g (.last h i))}
  have e (g) : (Env.fixed g).Pr (slow cap a c) = E.indicator (fun _ => 1) g := by
    rw [Env.Pr, Env.law_fixed, fixed_eq_val g noDraw_slow, PMF.pure_apply, propext val_slow]
    by_cases m : g ∈ E
    · rw [Set.indicator_of_mem m, if_pos (by exact (eq_true m).symm)]; rfl
    · rw [Set.indicator_of_notMem m, if_neg fun a => m (by exact of_eq_true a.symm)]; rfl
  have M := (Vrf.Core.Proof.means Pt (Ans cap)).2 (law cap) (slow cap a c)
  have s : NullMeasurableSet E (uniform cap) := by
    have := M.1.aemeasurable.nullMeasurable (measurableSet_singleton (1 : ℝ))
    rwa [show _ ⁻¹' _ = E from Set.ext fun g => by simp [e]] at this
  have := integral_indicator₀ (f := fun _ => (1 : ℝ)) s
  rw [setIntegral_const, smul_eq_mul, mul_one] at this
  rw [M.2, funext e]
  refine this.trans_le ((tries _ _ Takes).trans ?_)
  have lo := Back.share hc 0
  have hi : Vrf.Math.frac (Takes (cap := cap)) ≤ 1 := Vrf.Math.frac_le_one _
  gcongr
  exact le_trans (by norm_num) lo
theorem find_fewer (n : ¬ val g (slow cap (2 ^ 256) c)) (hc : c ≤ 2 ^ 32) (x : Bytes.Item cap) (σ a) {d} (hd : d < 2 ^ 256) :
    val g (x.F.find σ a d (.range (2 ^ 32))) = val g (x.F.find σ a d (.range c)) := by
  obtain ⟨m, e⟩ := Nat.exists_eq_add_of_le hc
  rw [e, val_find, val_find, List.range_add, List.findSome?_append, Option.or_of_isSome]
  rw [val_slow] at n; push Not at n
  obtain ⟨i, hi, T⟩ := n d hd
  refine List.findSome?_isSome_iff.2 ⟨i, List.mem_range.2 hi, ?_⟩
  unfold Takes Form.pass at *
  split at T
  swap; · exact (T rfl).elim
  next p =>
  rw [if_pos p, Option.bind_some, Option.isSome_map]
  rw [Option.filter_some] at T
  split at T
  swap; · exact (T rfl).elim
  next s =>
  exact (congrArg (fun p : Run cap (Option (List (Word 128))) => (val g p).isSome) (if_neg (of_decide_eq_true s).not_gt)).trans
    (by simp only [val_bind]; rfl)
theorem prove_fewer (n : ¬ val g (slow cap (2 ^ 256) c)) (hc : c ≤ 2 ^ 32) (s w) :
    fixed g ((system h D t (2 ^ 32)).prove s w) = fixed g ((system h D t c).prove s w) := by
  by_cases k : (jobOf (cap := cap) h D s).ok ∧ Live s
  · rw [show (system (cap := cap) h D t c).prove s w = _ from if_pos k, show (system (cap := cap) h D t (2 ^ 32)).prove s w = _ from if_pos k]
    rcases Vrf.Nizk.pick s.1 w with _ | w
    · rw [Option.elim_none, Option.elim_none]
    refine fixed_draw _ fun a => ?_
    have pl := (kind s k.1).plain
    rw [fixed_eq_val g (pl.proveTo ..).1, fixed_eq_val g (pl.proveTo ..).1]
    simp only [Form.proveTo, val_bind, val_map]
    refine congrArg _ (congrArg _ (find_fewer n hc (job h D s.1 s.2).toItem _ _ ?_))
    simp only [Ops.upto, val_bind, val_pure, val_map, H]
    exact Nat.mod_lt _ (by positivity)
  · rw [show (system (cap := cap) h D t c).prove s w = _ from if_neg k, show (system (cap := cap) h D t (2 ^ 32)).prove s w = _ from if_neg k]
theorem played_congr [NeZero N] {pr pr'} (e : ∀ k k' σ, Good g k → Good g k' → fixed g (pr k k' σ) = fixed g (pr' k k' σ)) (cut b) (A : Spy cap N) :
    fixed g (played (long := long) pr cut b A) = fixed g (played pr' cut b A) := by
  have := fixed_abs g g id (h := mid pr) (h' := mid pr') (fun x s hs => ⟨mid_keeps x hs, (PMF.map_id _).trans ?_⟩)
    (run cut b A) (s := fun _ => none) nofun
  · rw [played, played, fixed_map, fixed_map]; exact congrArg _ ((PMF.map_id _).symm.trans this)
  rcases x with ((_ | x) | z) | _ | _ | _ | ⟨σ, j, j', _⟩
  iterate 6 rfl
  rw [mid, mid, fixed_map, fixed_map, id]
  cases a : s j; · rfl
  cases a' : s j'; · rfl
  exact congrArg _ (e _ _ _ (hs j _ a) (hs j' _ a'))
theorem model_eq [NeZero N] (free : ∀ s < 2 ^ 128, ¬ val g (barred s)) (n : ¬ val g (slow cap (2 ^ 256) c)) (hD : D ≤ 2 ^ 16) (hc : c ≤ 2 ^ 32) (cut b)
    (A : Spy cap N) : fixed g (played (byModel (long := long) h D t c) cut b A) = fixed g (played (byServer (long := long) h D) cut b A) := by
  refine played_congr (fun k k' σ a a' => ?_) ..
  rw [server_eq (t := t) h free hD a a', byModel, byModel, fixed_bind, fixed_bind]
  refine congrArg _ (funext fun x => ?_)
  unfold proved; split
  · rw [fixed_map, fixed_map, prove_fewer h n hc]
  · exact Eq.refl _

/-! ## Calls for α -/
theorem no_alpha {p : Run cap α} (a : p.Calls isKey 0) : Law.Calls isAlpha p 0 := by
  induction p with
  | ret => trivial
  | draw q k ih => exact fun b _ => ih b (a b)
  | ask z k ih => exact ⟨by have := a.1; revert this; cases z <;> simp [isKey, isAlpha], fun r => by simpa using ih r (by simpa using a.2 r)⟩
theorem alpha_H {n z} : Law.Calls isAlpha (H (cap := cap) n z) (isAlpha z).toNat := lawCalls_map _ (Hop.calls_call _ le_rfl)
theorem alpha_keyM (j) : Law.Calls isAlpha (keyM (cap := cap) long j) 1 := fun a _ =>
  show Law.Calls _ (secret long a.1 _) 1 from lawCalls_bind (a := 0) (b := 1) alpha_H fun _ => lawCalls_map _
  (lawCalls_bind (a := 1) (b := 0) alpha_H fun _ => lawCalls_bind (a := 0) (b := 0) alpha_H fun _ => lawCalls_bind (a := 0) (b := 0) alpha_H fun _ => by trivial)
theorem calls_alpha {F : Front Nothing Octets Octets keys.Label Bytes Bytes (Ans cap) Bytes Told N α} {q}
    (a : Law.Calls (· matches .pass (.inr _)) F q) (s : Held N long) :
    Law.Calls isAlpha (F.serve (mid (byModel h D t c)) s) (q + (Finset.univ.filter (s · = none)).card) := by
  induction F generalizing q s with
  | ret => trivial
  | draw p k ih => exact fun b m => ih b (a b m) s
  | ask x k ih =>
    show Law.Calls _ (mid _ x s >>= _) _
    have same {β} {f : β → ReplyC cap x} {p : Run cap β} {m} (l : m + (q - (x matches .pass (.inr _)).toNat) ≤ q) (cp : Law.Calls isAlpha p m) :
        Law.Calls isAlpha (((fun a => (f a, s)) <$> p) >>= fun r => (k r.1).serve (mid (byModel h D t c)) r.2)
          (q + (Finset.univ.filter (s · = none)).card) := by
      rw [bind_map_left]; exact Hop.calls_le cp (fun _ => ih _ (a.2 _) s) (by rw [← add_assoc]; exact Nat.add_le_add_right l _)
    rcases x with ((_ | x) | z) | ⟨j, _⟩ | ⟨j, _, x⟩ | j | ⟨σ, j, j', _⟩
    · exact ih _ (a.2 _) s
    · exact ih _ (a.2 _) s
    · exact same (Nat.add_sub_cancel' a.1).le (Hop.calls_call _ (Bool.toNat_le _))
    · rw [mid, bind_map_left]
      have sub (k) : Finset.univ.filter (Function.update s j (some k) · = none) = (Finset.univ.filter (s · = none)).erase j := by
        ext i; by_cases c : i = j <;> simp [c]
      have mem : s j = none → j ∈ Finset.univ.filter (s · = none) := by simp
      cases e : s j with
      | some _ => exact lawCalls_mono (ih _ (a.2 _) _) (by rw [sub]; exact Nat.add_le_add_left Finset.card_erase_le _)
      | none =>
        refine Hop.calls_le (n := 1) (m := q + ((Finset.univ.filter (s · = none)).card - 1)) (alpha_keyM j) (fun _ => lawCalls_mono (ih _ (a.2 _) _) ?_) ?_
        · rw [sub, Finset.card_erase_of_mem (mem e)]; exact le_rfl
        · have := Finset.card_pos.2 ⟨j, mem e⟩; omega
    · refine same (m := 0) (zero_add _).le ?_
      cases s j
      exacts [trivial, lawCalls_map _ (lawCalls_map _ (lawCalls_map _ alpha_H))]
    · exact ih _ (a.2 _) s
    · refine same (m := 0) (zero_add _).le ?_
      cases s j; · trivial
      cases s j'; · trivial
      refine lawCalls_bind (a := 0) (b := 0) ?_ fun x => ?_
      · rcases σ with ⟨p, _ | _⟩ | _
        exacts [trivial, lawCalls_map _ (calls_mapM (n := 0) (fun _ => lawCalls_map _ alpha_H) _), trivial]
      · unfold proved; split
        exacts [lawCalls_map _ (no_alpha (quiet ..)), trivial]
end VrfRefine.Rotatable.Play
