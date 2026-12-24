import Vrf.Lattice.Statement.Simulator
import Vrf.Qrom.Counted
import Quantum.Lift.Proof.Ladder
/-! # The simulated games lift, if `first`, `H` and `secret` make bounded calls -/
noncomputable section
namespace Vrf.Lattice.Lifts
open Classical Common Vrf.Core Quantum Qrom
variable {P : Params} {G D J : Type} {RG : G → Type} {a m : G → Bool} {n k u v : ℕ}

theorem calls_serve {Q α σ : Type} {R : Q → Type} {c : Q → Bool} {host : (x : Q) → σ → Prog G RG (R x × σ)}
    (hh : ∀ x s, Law.Calls m (host x s) (c x).toNat) {p : Prog Q R α} {N : ℕ} (hp : Law.Calls c p N) (s : σ) :
    Law.Calls m (p.serve host s) N := by
  induction p generalizing N s with
  | ret b => trivial
  | draw q k ih => exact fun b hb => ih b (hp b hb) s
  | ask x k ih => exact Hop.calls_le (p := host x s) (hh x s) (fun r => ih r.1 (hp.2 r.1) r.2) (Nat.add_sub_cancel' hp.1).le
theorem untilBody_calls {f : ℕ → Prog G RG (Verdict P)} (hf : ∀ i, Law.Calls m (f i) 0) (l : List ℕ) :
    Law.Calls m (untilBody f l) 0 := by
  induction l with
  | nil => trivial
  | cons i l ih =>
    refine Hop.calls_add (m := 0) (hf i) fun v => ?_
    split_ifs
    exacts [trivial, Law.calls_map.2 ih]
theorem foldlM_calls {α β : Type} {f : β → α → Prog G RG β} (hf : ∀ b x, Law.Calls m (f b x) 0) (l : List α) (b : β) :
    Law.Calls m (l.foldlM f b) 0 := by
  induction l generalizing b with
  | nil => trivial
  | cons x l ih => exact Hop.calls_add (m := 0) (hf b x) ih
/-- A simulated proof reads b and the claim, and nothing else. -/
theorem simProve_calls {H : Bytes → Prog G RG P.Stream} {claim : Input → Prog G RG (Option Bytes)} (k : Public P) (x : Input)
    (hH : Law.Calls m (H (hashIn P k.pk x 0 [])) u) (hc : Law.Calls m (claim x) v) (rnd : Seed) (s : Notes P) :
    Law.Calls m (simProve H claim k x rnd s) (u + v) := by
  unfold simProve
  generalize List.range 4096 = l
  split
  · trivial
  refine Hop.calls_add hH fun σ => Hop.calls_add (m := 0) hc fun c => ?_
  cases c with
  | none => trivial
  | some c =>
    refine Hop.calls_add (n := 0) (m := 0) (untilBody_calls (fun _ => Hop.calls_sample _) l) fun r =>
      Hop.calls_add (n := 0) (m := 0) (foldlM_calls (fun l v => ?_) _ _) fun _ => trivial
    cases v <;> first | trivial | exact Law.calls_map.2 (Hop.calls_sample _)
theorem lookup_plain {H : Bytes → Prog G RG P.Stream} {p : Bytes} (hH : Law.Plain a (H p) k) (s : Notes P) :
    Law.Plain a (lookup H s p) k := by
  unfold lookup; cases s.1.find? (·.1 = p)
  exacts [hH, trivial]
theorem lookup_reads {H : Bytes → Prog G RG P.Stream} {p : Bytes} (hH : Reads a m (H p) k) (s : Notes P) :
    Reads a m (lookup H s p) k := by
  unfold lookup; cases s.1.find? (·.1 = p)
  exacts [hH, trivial]

variable {first : J → Prog G RG (Public P × D)} {H : Public P × D → Bytes → Prog G RG P.Stream}
  {secret : Public P × D → Input → Prog G RG (Option Bytes × Bytes)}
/-- A request costs one call of `H`, at H(0, ·) or H(2, ·), and one of `secret`. -/
theorem request_calls (h0 : ∀ d x, Law.Calls m (H d (hashIn P d.1.pk x 0 [])) u)
    (h2 : ∀ d x w, Law.Calls m (H d (hashIn P d.1.pk x 2 w)) u) (hs : ∀ d x, Law.Calls m (secret d x) v) :
    ∀ c s, ¬ Sum.isLeft c → Law.Calls m ((simCode first H secret).host c s) (u + v)
  | .inl _, _, h => (h rfl).elim
  | .inr (.output _), _, _ => Hop.calls_le (hs ..) (fun _ => Hop.calls_add (m := 0) (h2 ..) fun _ => trivial) (by omega)
  | .inr (.act (.prove ..)), _, _ => Law.calls_map.2 (simProve_calls _ _ (h0 ..) (Law.calls_map.2 (hs ..)) _ _)
  | .inr (.act (.corrupt _)), _, _ => trivial
theorem own {A : Player P Prop} {N : ℕ} (hN : Sends Sum.isLeft A N) (hf : ∀ j, Law.Calls m (first j) n)
    (hw : ∀ c s, ¬ Sum.isLeft c → Law.Calls m ((simCode first H secret).host c s) u) (j : J) :
    Law.Spends m ((simCode first H secret).first j) n fun y _ => Law.Own Sum.isLeft m (simCode first H secret).host (A y.1) y.2 (u * N) :=
  Law.spends_of_calls (Law.calls_map.2 (hf j)) le_rfl fun y _ _ =>
    Lifting.own_of_calls (m := (!Sum.isLeft ·)) (fun x hx => by simpa using hx) hw (hN y.1) y.2
theorem pointwise (hH : ∀ d p, Law.Plain a (H d p) k) : Law.Pointwise Sum.isLeft a k (simCode first H secret).host
  | .inl _, s, _ => ⟨_, lookup_plain (hH ..) s.2, rfl⟩
variable {A : Attacker (Fin 1 → Bytes) _ (Reply P) Prop} {q d h N : ℕ}
/-- **The games and reductions of `simCode` are circuits.** Routines call what `a` marks, and calls that `m` marks count. -/
theorem simCode_lifts (hf : ∀ j, Law.Calls m (first j) n) (hH : ∀ d p, Law.Plain a (H d p) k) (hs : ∀ d x, Law.Calls m (secret d x) v)
    (hA : A.Caps Sum.isLeft 1 q d h) (hN : Sends Sum.isLeft A.shadow N) :
    (A.inside (simCode first H secret)).Within m (Law.Plain a · k) q d (n + (k + v) * N + k * h) ∧
      ∀ j, Same ((simCode first H secret).run A.shadow j) ((A.inside (simCode first H secret)).shadow j) := by
  have pw := pointwise (first := first) (secret := secret) hH
  have rd (d p) : Reads a m (H d p) k := .of_plain (hH d p) fun _ u => u
  refine ⟨⟨⟨hA.1, fun j => caps_after_none fun y => caps_serve _ (hA.2 y.1) (fun f s u => (plain_served pw u s).mono (one_mul k).le) _⟩,
    fun j => ?_⟩, fun j => same_of_alike ?_⟩
  · have : ((A.inside (simCode first H secret)).tree j).Live m A.start (n + ((k + v) * N + (0 + k * h))) :=
      live_after ((own hN hf (request_calls (fun _ _ => (rd ..).calls) (fun _ _ _ => (rd ..).calls) hs) j).imp fun y _ u =>
        (live_serve (host := (simCode first H secret).host) (last := (simCode first H secret).last) (m := 0)
          (fun | .inl _, s, _ => ⟨_, lookup_reads (rd ..) s.2, rfl⟩) (fun _ _ => trivial) (hA.2 y.1) u).mono (Nat.le_add_left ..))
    exact this.mono (by omega)
  · refine (congrArg (Alike _) (shadow_after _ _ A.start)).mpr ?_
    exact Alike.bind_right _ fun y => shadow_serve _ (hA.2 y.1) (fun f u => stays_plain pw u) _ _
/-- A class of calls that `H` does not make and `secret` makes once is called once for each request. -/
theorem simCode_requests (hf : ∀ j, Law.Calls m (first j) n) (hH : ∀ d p, Law.Calls m (H d p) 0) (hs : ∀ d x, Law.Calls m (secret d x) 1)
    {A : Player P Prop} (hN : Sends Sum.isLeft A N) (j : J) : Law.Calls m ((simCode first H secret).run A j) (n + N) := by
  have one : ∀ c s, Law.Calls m ((simCode first H secret).host c s) (!Sum.isLeft c).toNat
    | .inl p, s => Law.calls_map.2 (by unfold lookup; cases s.2.1.find? (·.1 = p); exacts [hH .., trivial])
    | .inr c, s => request_calls (u := 0) (fun _ _ => hH ..) (fun _ _ _ => hH ..) hs (.inr c) s (by simp)
  exact Hop.calls_add (Law.calls_map.2 (hf j)) fun y => Hop.calls_add (m := 0) (calls_serve one (hN y.1) _) fun _ => trivial
end Vrf.Lattice.Lifts
