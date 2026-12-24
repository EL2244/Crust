import Vrf.Qrom.Proof.Normal.Whole
import Vrf.Qrom.Proof.Normal.Probes
import Vrf.Qrom.Proof.Normal.Worlds
import Vrf.Qrom.Proof.Damp.Top
/-! # Parts (b) and (c) -/
noncomputable section
namespace Vrf.Qrom.Normal
open Classical Quantum Vrf.Core Function
open Common hiding right
variable {Q G J Y En α σ : Type} {R : Q → Type} {RG : G → Type} {S : System Q R} (W : Valued S) (cell : En → S.Entry)
  (name : S.Pub → En → J) (μ : PMF Y) {E : Env Q R}

theorem plain_via {p : Prog Q R α} {k} (u : Law.Plain (fun _ => true) p k) {g : (x : Q) → Prog G RG (R x)}
    (v : ∀ x, Law.Plain (fun _ => true) (g x) 1) : Law.Plain (fun _ => true) (p.via g) k := by
  induction p generalizing k with
  | ret a => trivial
  | draw l f ih => exact u.elim
  | ask x f ih => exact ((v x).bind fun r => ih r (u.2.2 r)).mono (by have := u.2.1; omega)
theorem plain_call (x : Q) : Law.Plain (fun _ => true) (call x : Prog Q R _) 1 := ⟨rfl, one_pos, fun _ => trivial⟩
theorem calls_both {o : Q → Bool} {mark : G → Bool} {h : (x : Q) → σ → Prog G RG (R x × σ)} {k} (hh : ∀ x s, Law.Calls mark (h x s) k)
    {p : Prog Q R α} {n N} (u : Law.Calls o p n) (v : Law.Calls (!o ·) p N) (s) : Law.Calls mark (p.serve h s) (k * (N + n)) := by
  induction p generalizing s n N with
  | ret a => trivial
  | draw l f ih => exact fun b hb => ih b (u b hb) (v b hb) s
  | ask x f ih =>
    refine Law.calls_mono (calls_bind_add (hh x s) fun r => ih r.1 (u.2 _) (v.2 _) r.2) ?_
    have a := u.1; have b := v.1
    rw [← mul_one_add]; refine Nat.mul_le_mul_left _ ?_
    cases e : o x <;> simp only [e, Bool.not_false, Bool.not_true, Bool.toNat_true, Bool.toNat_false] at a b ⊢ <;> omega
/-- The game sends one act for an act, and no other message. -/
theorem acts_checks (any wide) {p : Prog _ (Above cell name (Y := Y)) α} {N} (u : Law.Calls (!(hashed S Y cell name).mark ·) p N) (k) :
    Law.Calls (!Sum.elim (probed W any).mark (fun _ => true) ·) (p.serve (toChecks W cell name μ any wide).host k) N := by
  induction p generalizing k N with
  | ret a => trivial
  | draw l f ih => exact fun b hb => ih b (u b hb) k
  | ask x f ih =>
    refine Law.calls_mono (calls_bind_add ?_ fun r => ih r.1 (u.2 _) r.2) (Nat.add_sub_cancel' u.1).le
    by_cases ox : (hashed S Y cell name).mark x
    · exact Law.calls_mono (Damp.host_off (h := fun _ => _) (by simp) (fun _ => pointwise_checks W cell name μ any wide) true x k ox) (Nat.zero_le _)
    rcases x with x | e | a | p
    exacts [(ox rfl).elim, ⟨Nat.zero_le _, fun | true => ⟨Nat.zero_le _, fun _ => trivial⟩ | false => trivial⟩, ⟨le_rfl, fun _ => trivial⟩, (ox rfl).elim]
variable {W} in
theorem still_honest {m} (sh : W.Short m) : (honest W Y cell name).Still (fun _ => μ) (m + 2) := by
  have under {β : Type} (l) {p : (hashed S Y cell name).Reads Nothing β} {k} (u : Law.Plain (fun _ => true) p k) :
      Law.Plain (fun _ => true) ((honest W Y cell name).under l p) k := plain_via u fun
    | .inl (.inl _) => plain_call _
    | .inl (.inr _) => plain_call _
    | .inr e => by dsimp only; split_ifs; exacts [(plain_map _).2 (plain_call _), trivial]
  have up {β : Type} {p : Prog Q R β} {k} (u : Law.Plain (fun _ => true) p k) :
      Law.Plain (fun _ => true) (left (left (left p)) : (hashed S Y cell name).Reads Nothing β) k :=
    by refine plain_via (plain_via (plain_via u ?_) ?_) ?_ <;> exact fun _ => plain_call _
  rintro ((x | z) | e | a | p) s hc
  · exact ⟨_, under s.2 (up ((plain_call x).mono (by omega))), rfl⟩
  · refine ⟨_, under s.2 (p := matched cell name (fun c => left (left (left (W.val s.1.1 c s.1.2.1)))) s.1.1 z) ?_,
      by simp only [System.Sim.game, honest, System.Sim.under, via_map, Functor.map_map]; rfl⟩
    have below : Law.Plain (fun _ => true) (left (left (right (call (R := fun _ => Y) z))) : (hashed S Y cell name).Reads Nothing Y) 1 :=
      plain_call _
    unfold matched; cases owner name s.1.1 z.1 with
    | none => exact below.mono (by omega)
    | some e =>
      refine And.intro rfl ⟨by omega, fun y => ?_⟩
      cases y with
      | none => exact below.mono (by omega)
      | some y => exact (up (sh.1 ..)).bind fun v => by dsimp only; split_ifs; exacts [trivial, below]
  · cases hc
  · cases hc
  · exact ⟨_, under s.2 (up ((sh.2 ..).mono (by omega))), rfl⟩
theorem twin_checks : Damp.Twin (toChecks W cell name μ true false) (toChecks W cell name μ true true).host
    (hashed S Y cell name).mark (probed W true).mark 2 := by
  refine ⟨pointwise_checks W cell name μ true true, ?_⟩
  rintro (x | e | a | p) s hc
  exacts [(hc rfl).elim, rfl, rfl, (hc rfl).elim]

variable (A : Attacker S.Pub _ (Above cell name (Y := Y)) Prop)
theorem delta_le (hE : Tabled E all) (any) : (honest W Y cell name).delta (world E _ μ) (fun _ => μ) A.shadow ≤
    Damp.gap (whole W cell name μ any false) E () A (whole W cell name μ true true).host id + clashes name E := by
  obtain ⟨ideal, real⟩ := worlds _ _ _ _ _ S W cell name μ E hE A.shadow
  have e : Damp.gap (whole W cell name μ any false) E () A (whole W cell name μ true true).host id = _ :=
    congrArg₂ (|· - ·|) (run_whole W cell name μ any false E A.shadow) (run_whole W cell name μ true true E A.shadow)
  rw [System.Sim.delta, ideal any, e, add_comm]
  exact (abs_sub_le _ _ _).trans (add_le_add real (abs_sub_comm _ _).le)
variable {W}
/-- The chance of the joined circuit at the test is the chance of the reduction's circuit with its challenger. -/
theorem tied (any) {T : Regs} {κ β β' : Type} (ω : PMF κ) (B : κ → S.Pub → Tree T _ _ (Option β)) (B' : κ → _ → Tree T _ _ (Option β'))
    (out : β → Option (S.Entry × S.Out)) (w : β' → Prog _ (Two R (Tables (J × S.Out) En Y)) Bool) (ψ)
    (e : ∀ j y, Kept W any y.2 → Moved (Quantum.beside (probed W any).host) (fun b u => up (guesses W any (b.bind out) u))
      (fun r => (· = true) <$> r.elim (pure false) w) (B j y.1) y.2 (B' j (y.1, y))) :
    Textbook.pr (E.law (aside (fun _ => μ) ((Tree.draw ω fun j => after ((fun y => (y.1, y)) <$> up (opening W any)) (B' j)).shadow ψ >>=
      fun r => r.elim (pure false) w))) (· = true) =
    (probed W any).chance E (guesses W any) fun k => (·.bind out) <$> aside (fun _ => μ) ((Tree.draw ω (B · k)).shadow ψ) := by
  rw [pr_Pr, ← Weak.aside_fmap, _root_.map_bind, Env.Pr, ← law_moved _ E (kept_first W any) ω B _ B' _ _ e]
  simp only [System.chance, Code.run, Env.Pr, Common.serve_map, bind_map_left]
  rfl
theorem none_wins (any) {β β' : Type} (out : β → Option (S.Entry × S.Out)) (w : β' → Prog _ (Two R (Tables (J × S.Out) En Y)) Bool) (u) :
    up (guesses W any (none.bind out) u) = (· = true) <$> (none : Option β').elim (pure false) w := congrArg Prog.ret (by simp)
theorem unpredictable : Unpredictable := by
  intro Q J Y En R S W cell name μ E hE m A q d h o L B adv δ sh hA
  obtain ⟨-, -, key⟩ := probes _ _ _ _ _ _ _ _ (whole W cell name μ false false) E () A o onHash all _ q d h
    ⟨hA, pointwise_whole cell name μ sh false false, hE⟩
  have key := key _ _ m id (twin W cell name μ sh false) (plain_secret cell name μ sh false false) (differ W cell name μ false)
  have e := tied μ (E := E) false (unif (Fin (q + h - 1 + 1))) (fun j k => probe L.host onHash (A.tree k) k j)
    (fun j y => probe (whole W cell name μ false false).host onHash (A.tree y.1) y.2 j) (fun r => guess cell name r.2 r.1)
    (fun y => secret W cell name μ false false y.1 y.2) A.start fun j y i => by
      refine moved_probe (pointwise_beside (pointwise_probed sh false)) (pointwise_checks W cell name μ false false)
        (kept_step W cell name μ false false) ?_ ?_ (hA.2 _) _ _ _ i
      exacts [none_wins false _ _, secret_wins W cell name μ false false]
  have le := delta_le W cell name μ A hE false
  exact ⟨le.trans (add_le_add_left (key.2.trans_eq (congrArg (fun p => 2 * √((q + h) * (d + h) * p)) e)) _),
    le.trans (add_le_add_left (key.1.trans_eq (congrArg (fun p => √((4 * d + 1) * (q + h) * p)) e)) _),
    meets_prober hA (pointwise_checks W cell name μ false false) _, still_honest cell name μ sh, fun N h' k u v =>
    ⟨fun j _ => Law.calls_mono (calls_probe _ _ _ k _ (calls_both (fun x s => Damp.plain_any (plain_checks W cell name μ false false x s)) v u k))
      (by omega), fun j _ => calls_probe _ _ _ k _ (acts_checks W cell name μ false false u k)⟩⟩
theorem checked : Checked := by
  intro Q J Y En R S W cell name μ E hE m A q d h o L mark F adv δ sh hA
  have fits : Puncture.Fits (whole W cell name μ true false) E A o o all _ q d h := ⟨hA, pointwise_whole cell name μ sh true false, hE⟩
  have tw := twin W cell name μ sh true
  have found {B q d} (fb : Puncture.Fits (whole W cell name μ true false) E B o o all (2 * (m + 1)) q d h) (D n) : Puncture.chance _ E ()
      (Damp.finder (whole W cell name μ true false) B (whole W cell name μ true true).host o D n) (· ≠ none) = adv B D n := by
    refine (Damp.sound _ _ _ _ _ _ _ _ _ E () B o o all _ q d h fb _ D n _ m tw (plain_secret cell name μ sh true false)
      fun g x s ox ne => (differ W cell name μ true g x s ox ne).2).symm.trans ?_
    refine (tied μ (E := E) true (Damp.grid D n) (fun j k => Damp.damp (Damp.hosts L (toChecks W cell name μ true true).host) o (Real.sigmoid (Damp.odds D n j)) (B.tree k) k)
      (fun j y => Damp.damp (Damp.hosts (whole W cell name μ true false) (whole W cell name μ true true).host) o (Real.sigmoid (Damp.odds D n j)) (B.tree y.1) y.2)
      (fun r => guess cell name r.2.2 r.2.1)
      (fun y => secret W cell name μ true false y.2.1 y.2.2) (Phases.copy false B.start) fun j y i => ?_)
    rw [show Damp.hosts (whole W cell name μ true false) (whole W cell name μ true true).host = fun b => Law.nest
      (Damp.hosts L (toChecks W cell name μ true true).host b) (Quantum.beside (probed W true).host) from funext fun b => by cases b <;> rfl]
    refine moved_damp (pointwise_beside (pointwise_probed sh true))
      (Damp.pointwise (pointwise_checks W cell name μ true false) (twin_checks W cell name μ)) (kept_step W cell name μ true false)
      ?_ ?_ _ (fb.counts.2 _) _ _ i
    exacts [none_wins true _ _, fun _ => secret_wins W cell name μ true false]
  have le := delta_le W cell name μ A hE true
  refine ⟨still_honest cell name μ sh, fun n xor hn => ?_, fun V _ _ enc n xor inj hn => ?_, fun D n B q' d' hB => ?_⟩
  · rw [← found fits]
    exact le.trans (add_le_add_left (Damp.damping _ _ _ _ _ _ _ _ _ E () A o o all _ q d h fits _ n id tw xor hn).2 _)
  · obtain ⟨fb, -, key⟩ := Damp.anyGroup _ _ _ _ _ _ _ _ _ E () A o o all _ q d h fits V enc _ n id tw xor inj hn
    rw [← found fb]
    exact le.trans (add_le_add_left key _)
  obtain ⟨hB, sk⟩ : B.Caps o 1 q' d' h ∧ ∀ k, Alike (B.tree k).skel (A.tree k).skel := by
    rcases hB with ⟨rfl, rfl, rfl⟩ | ⟨V, _, _, enc, inj, rfl, rfl, rfl⟩
    · exact ⟨hA, fun _ => .refl _⟩
    · obtain ⟨m, -⟩ := Lifting.unrolls _ _ V _ _ A o o enc 1 q d h inj hA
      exact ⟨⟨m.1, fun j => (m.2 j).mono (fun _ u => u.plain) (by omega) (by omega) le_rfl⟩, fun _ => Unrolled.skel_unroll o enc _⟩
  have pw := Damp.pointwise (pointwise_checks W cell name μ true false) (twin_checks W cell name μ)
  refine ⟨Damp.meets hB (pointwise_checks W cell name μ true false) (twin_checks W cell name μ) D n, fun N k u => ?_⟩
  replace u := ((sk k).calls_iff N).2 u
  refine ⟨fun j _ => Law.calls_mono (Damp.calls_damp pw (fun _ => id) _ (hB.2 k) k
    (calls_both (fun x s => Damp.plain_any (plain_checks W cell name μ true false x s)) (hB.2 k).skel u k)) (by omega), fun j _ => ?_⟩
  exact Law.calls_mono (Damp.calls_damp' (Damp.host_off (by simp [mark]) pw) (.inl rfl) _ (hB.2 k) k (acts_checks W cell name μ true false u k)) (by omega)
end Vrf.Qrom.Normal
