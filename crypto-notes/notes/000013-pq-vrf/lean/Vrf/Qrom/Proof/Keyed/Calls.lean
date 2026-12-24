import Quantum.Proof.LoggedCut
import Quantum.Proof.BaseLaw
import Vrf.Qrom.Proof.Counted.Reads
import Common.OracleGames.Proof.CountLaw
/-! # A count of calls passes between programs with one law under every host -/
noncomputable section
namespace Vrf.Qrom
open Classical Common Quantum Function
variable {Q α β σ : Type} {R : Q → Type} {S : Regs} {c : Q → Bool}

/-- Replays a list of answers, and counts the marked calls. -/
def replay (c : Q → Bool) (d : ∀ x, R x) (x : Q) (u : List (∀ x, R x) × ℕ) : PMF (R x × List (∀ x, R x) × ℕ) :=
  .pure (u.1.headD d x, u.1.tail, u.2 + (c x).toNat)
theorem replay_le (d : ∀ x, R x) {p : Prog Q R α} : ∀ {n}, Law.Calls c p n → ∀ u,
    ∀ r ∈ (lawWith (replay c d) p u).support, r.2.2 ≤ u.2 + n := by
  induction p with
  | ret a => intro n _ u r m; rw [(PMF.mem_support_pure_iff _ _).1 m]; exact Nat.le_add_right ..
  | draw q k ih => intro n h u r m; obtain ⟨b, hb, m⟩ := (PMF.mem_support_bind_iff ..).1 m; exact ih b (h b hb) u r m
  | ask x k ih =>
    intro n h u r m
    rw [lawWith, replay, PMF.pure_bind] at m
    have := ih _ (h.2 _) _ r m
    have := h.1
    dsimp only at *; omega
theorem replay_ge (d : ∀ x, R x) (p : Prog Q R α) : ∀ u, ∀ r ∈ (lawWith (replay c d) p u).support, u.2 ≤ r.2.2 := by
  induction p with
  | ret a => intro u r m; rw [(PMF.mem_support_pure_iff _ _).1 m]
  | draw q k ih => intro u r m; obtain ⟨b, _, m⟩ := (PMF.mem_support_bind_iff ..).1 m; exact ih b u r m
  | ask x k ih =>
    intro u r m
    rw [lawWith, replay, PMF.pure_bind] at m
    exact (Nat.le_add_right ..).trans (ih _ _ r m)
theorem calls_of_replay (d : ∀ x, R x) {p : Prog Q R α} : ∀ {n m}, (∀ l, ∀ r ∈ (lawWith (replay c d) p (l, m)).support,
    r.2.2 ≤ m + n) → Law.Calls c p n := by
  induction p with
  | ret a => exact fun _ => trivial
  | draw q k ih => exact fun h b hb => ih b fun l r m => h l r ((PMF.mem_support_bind_iff ..).2 ⟨b, hb, m⟩)
  | ask x k ih =>
    intro n m h
    have step (v l r) (u : r ∈ (lawWith (replay c d) (k v) (l, m + (c x).toNat)).support) : r.2.2 ≤ m + n :=
      h (update d x v :: l) r (by rw [lawWith, replay, PMF.pure_bind]; simpa using u)
    obtain ⟨r, u⟩ := (lawWith (replay c d) (k (d x)) ([], m + (c x).toNat)).support_nonempty
    have a := step _ _ _ u
    have b := replay_ge d _ _ _ u
    have : (c x).toNat ≤ n := by dsimp only at b; omega
    exact ⟨this, fun v => ih v (m := m + (c x).toNat) fun l r u => (step v l r u).trans (by omega)⟩
theorem calls_of_same (d : ∀ x, R x) {p p' : Prog Q R α} (e : Same p p') {n} (h : Law.Calls c p n) : Law.Calls c p' n :=
  calls_of_replay d (m := 0) fun _ r m => replay_le d h _ r (e _ _ _ ▸ m)
theorem leaves_of_calls {p : Prog Q R β} {f : β → Prog Q R α} (u : NoDraw p) : ∀ {n}, Law.Calls c (p >>= f) n →
    Leaves (fun v => Law.Calls c (f v) n) p := by
  induction p with
  | ret a => exact id
  | draw => exact u.elim
  | ask x k ih => exact fun h r => ih r (u r) (Law.calls_mono (h.2 r) (Nat.sub_le ..))
theorem leaves_imp {p : Prog Q R β} {A B : β → Prop} (h : ∀ v, A v → B v) (u : Leaves A p) : Leaves B p := by
  induction p with
  | ret a => exact h a u
  | draw _ _ ih => exact fun b => ih b (u b)
  | ask _ _ ih => exact fun b => ih b (u b)
theorem noDraw_bind {p : Prog Q R β} {f : β → Prog Q R α} (u : NoDraw p) (v : ∀ b, NoDraw (f b)) : NoDraw (p >>= f) := by
  induction p with
  | ret a => exact v a
  | draw => exact u.elim
  | ask x k ih => exact fun r => ih r (u r)
theorem noDraw_each : ∀ (n : ℕ) (f : Fin n → Prog Q R β), (∀ i, NoDraw (f i)) → NoDraw (each n f)
  | 0, _, _ => trivial
  | n + 1, _, h => noDraw_bind (h 0) fun _ => noDraw_bind (noDraw_each n _ fun i => h i.succ) fun _ => trivial
theorem live_of_calls {t : Tree S Q R α} {o ok} (hok : ∀ f, ok f → NoDraw f) : ∀ {q d h n ψ}, t.Caps o ok q d h →
    Law.Calls c (t.shadow ψ) n → t.Live c ψ n := by
  induction t with
  | ret a => exact fun _ _ => trivial
  | draw p k ih => exact fun u v b m => ih b (u b m) (v b m)
  | ask x k ih => exact fun u v => ⟨v.1, fun r => ih r (u.2 r) (v.2 r)⟩
  | act m op k ih => exact fun u v b m => ih b (u.2 b) (v b m)
  | layer l f k ih =>
    intro _ _ _ _ _ u v
    exact leaves_imp (fun _ => ih u.2.2.2) (leaves_of_calls (p := every f)
      (noDraw_bind (noDraw_each _ _ fun _ => hok _ (u.1 _)) fun _ => trivial) v)
theorem skel_of_caps {t : Tree S Q R α} {ok} : ∀ {q d n}, t.Caps c ok q d n → Law.Calls c t.skel n := by
  induction t with
  | ret a => exact fun _ => trivial
  | draw p k ih => exact fun u b m => ih b (u b m)
  | ask x k ih => exact fun u => ⟨u.1, fun r => ih r (u.2 r)⟩
  | act m op k ih => exact fun u b _ => ih b (u.2 b)
  | layer l f k ih => exact fun u => ih u.2.2.2
/-- A counted program with at most n calls that c marks is played by an attacker with that count on all branches. -/
theorem Counted.withCalls [Nonempty α] (e : ∀ x, R x) {a o j q d h n} {p : Prog Q R α} (u : Counted a o j q d h p)
    (v : Law.Calls c p n) : ∃ B : Attacker Unit Q R α, B.Meets o (Reads a o · j) q d h ∧ Law.Calls c (B.tree ()).skel n ∧
      Same p (B.shadow ()) := by
  obtain ⟨B, m, s⟩ := u
  obtain ⟨x, y, z⟩ := Quantum.Log.cutOff _ _ _ _ _ c (Classical.arbitrary α) _ n _ _ _ _ _
    (live_of_calls (fun _ => Reads.noDraw) (m.2 ()) (calls_of_same e s v)) (m.2 ())
  exact ⟨⟨B.S, B.start, fun _ => (B.tree ()).cut c (Classical.arbitrary α) n⟩, ⟨m.1, fun _ => y⟩, skel_of_caps z, fun _ h w => (s _ h w).trans (x.lawWith_eq h w).symm⟩
end Vrf.Qrom
