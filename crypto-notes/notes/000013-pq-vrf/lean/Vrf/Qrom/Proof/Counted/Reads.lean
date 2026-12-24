import Vrf.Qrom.Statement.Counted
import Quantum.Lift.Proof.Serve
/-! # Routines with two marks, and trees under a host -/
noncomputable section
namespace Vrf.Qrom
open Classical Common Quantum
variable {Q G α β σ : Type} {R : Q → Type} {RG : G → Type} {S : Regs} {a o : Q → Bool} {a' o' : G → Bool}

namespace Reads
theorem mono {f : Prog Q R β} {j j' : ℕ} (u : Reads a o f j) (l : j ≤ j') : Reads a o f j' := by
  induction f generalizing j j' with
  | ret b => trivial
  | draw p k ih => exact u
  | ask x k ih => exact ⟨u.1, u.2.1.trans l, fun r => ih r (u.2.2 r) (Nat.sub_le_sub_right l _)⟩
theorem bind {f : Prog Q R α} {g : α → Prog Q R β} {j n : ℕ} (u : Reads a o f j) (v : ∀ r, Reads a o (g r) n) :
    Reads a o (f.bind g) (j + n) := by
  induction f generalizing j with
  | ret b => exact (v b).mono (Nat.le_add_left ..)
  | draw p k ih => exact u
  | ask x k ih =>
    refine ⟨u.1, u.2.1.trans (Nat.le_add_right ..), fun r => (ih r (u.2.2 r)).mono ?_⟩
    have := u.2.1; omega
theorem map {f : Prog Q R α} {j : ℕ} (u : Reads a o f j) (g : α → β) : Reads a o (g <$> f) j :=
  u.bind (n := 0) fun _ => trivial
theorem calls {f : Prog Q R β} {j : ℕ} (u : Reads a o f j) : Law.Calls o f j := by
  induction f generalizing j with
  | ret b => trivial
  | draw p k ih => exact u.elim
  | ask x k ih => exact ⟨u.2.1, fun r => ih r (u.2.2 r)⟩
theorem marked {f : Prog Q R β} {j : ℕ} (u : Reads a o f j) : Live.Marked a f := by
  induction f generalizing j with
  | ret b => trivial
  | draw p k ih => exact u
  | ask x k ih => exact ⟨u.1, fun r => ih r (u.2.2 r)⟩
theorem noDraw {f : Prog Q R β} {j : ℕ} (u : Reads a o f j) : NoDraw f := by
  induction f generalizing j with
  | ret b => trivial
  | draw p k ih => exact u
  | ask x k ih => exact fun r => ih r (u.2.2 r)
theorem of_plain {m : Q → Bool} {f : Prog Q R β} {j : ℕ} (u : Law.Plain o f j) (ha : ∀ x, o x → a x) : Reads a m f j := by
  induction f generalizing j with
  | ret b => trivial
  | draw p k ih => exact u
  | ask x k ih =>
    have := Bool.toNat_le (m x)
    exact ⟨ha x u.1, this.trans u.2.1, fun r => (ih r (u.2.2 r)).mono (by omega)⟩
/-- A routine under a host that answers from routines below and keeps its state. -/
theorem serve {h : (x : Q) → σ → Prog G RG (R x × σ)} {k : ℕ}
    (hh : ∀ x s, a x → ∃ g, Reads a' o' g (if o x then k else 0) ∧ h x s = (·, s) <$> g) {f : Prog Q R β} {j : ℕ}
    (u : Reads a o f j) (s : σ) : ∃ g, Reads a' o' g (j * k) ∧ f.serve h s = (·, s) <$> g := by
  induction f generalizing j with
  | ret b => exact ⟨.ret b, trivial, rfl⟩
  | draw p k ih => exact u.elim
  | ask x f ih =>
    obtain ⟨g, hg, e⟩ := hh x s u.1
    choose g' hg' e' using fun r => ih r (u.2.2 r)
    refine ⟨g.bind g', (hg.bind hg').mono ?_, ?_⟩
    · have := u.2.1
      cases hx : o x <;> simp only [hx] at this ⊢
      · simp
      · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' this
        simp [Nat.add_mul, Nat.add_comm]
    · rw [Prog.serve, e, Law.map_bind]
      exact (congrArg g.bind (funext e')).trans (Law.bind_assoc ..).symm
theorem served {h : (x : Q) → σ → Prog G RG (R x × σ)} {k : ℕ}
    (hh : ∀ x s, a x → ∃ g, Reads a' o' g (if o x then k else 0) ∧ h x s = (·, s) <$> g) {f : Prog Q R β} {j : ℕ}
    (u : Reads a o f j) : Stays h f ∧ ∀ s, Reads a' o' (Prod.fst <$> f.serve h s) (j * k) :=
  ⟨stays_of_eq fun s => let ⟨g, _, e⟩ := serve hh u s; ⟨g, e⟩, fun s => by
    obtain ⟨g, hg, e⟩ := serve hh u s
    rw [e]; exact (hg.map _).map _⟩
end Reads

theorem caps_mark {m : Q → Bool} {t : Tree S Q R α} {ok q d h} (c : t.Caps o ok q d h) (hm : ∀ x, m x → o x) :
    t.Caps m ok q d h := by
  induction t generalizing q d h with
  | ret b => trivial
  | draw p k ih => exact fun b hb => ih b (c b hb)
  | ask x k ih =>
    have : (m x).toNat ≤ (o x).toNat := by have := hm x; cases h1 : m x <;> cases h2 : o x <;> simp_all
    exact ⟨this.trans c.1, fun r => (ih r (c.2 r)).mono (fun _ u => u) le_rfl le_rfl (by omega)⟩
  | act m op k ih => exact ⟨c.1, fun i => ih i (c.2 i)⟩
  | layer l f k ih => exact ⟨c.1, c.2.1, c.2.2.1, ih c.2.2.2⟩
/-- Lifting.live_serve of note 000001, for hosts whose free calls are not bounded. -/
theorem live_serve {host : (x : Q) → σ → Prog G RG (R x × σ)} {last : α → σ → Prog G RG β} {j k m : ℕ}
    (pw : ∀ x s, o x → ∃ g, Reads a' o' g k ∧ host x s = (·, s) <$> g) (hl : ∀ r s, Law.Calls o' (last r s) m)
    {t : Tree S Q R α} {q d h ψ s n} (ht : t.Caps o (Law.Plain o · j) q d h) (u : Law.Own o o' host (t.shadow ψ) s n) :
    (t.serve host last s).Live o' ψ (n + (m + k * h)) := by
  induction t generalizing q d h ψ s n with
  | ret b =>
    have : (after (last b s) (.ret : β → Tree S G RG β)).Live o' ψ (m + 0) :=
      live_after ((Law.calls_iff.1 (hl b s)).imp fun _ _ _ => trivial)
    exact this.mono (by omega)
  | draw p f ih => exact fun b hb => ih b (ht b hb) (u b hb)
  | ask x f ih =>
    by_cases hx : o x
    · have h1 : 1 ≤ h := by simpa [hx] using ht.1
      have e : n + (m + k * h) = k + (n + (m + k * (h - (o x).toNat))) := by
        obtain ⟨h', rfl⟩ := Nat.exists_eq_add_of_le' h1
        simp [hx, Nat.mul_succ]; omega
      obtain ⟨g, hg, eq⟩ := pw x s hx
      rw [e]
      refine live_after ?_
      rw [eq]
      refine Law.spends_map.2 ((Law.calls_iff.1 hg.calls).imp fun r m _ => ?_)
      exact (ih r (ht.2 r) ((if_pos hx).mp u r)).mono (Nat.le_add_left ..)
    · refine live_after (Law.Spends.imp ((if_neg hx).mp u) fun r m v => ?_)
      simpa [hx] using ih r.1 (ht.2 r.1) v
  | act m op f ih => exact fun i hi => ih i (ht.2 i) (u i hi)
  | layer l f t ih =>
    have v := Live.serve (Live.imp (Lifting.own_leaves (Live.marked_every fun x => Live.of_plain (ht.1 x)) u)
      fun v hv => ih ht.2.2.2 hv) host s
    have pw' : ∀ x s, o x → ∃ g, Reads a' o' g (if o x then k else 0) ∧ host x s = (·, s) <$> g := fun x s hx => by
      simpa only [hx, if_true] using pw x s hx
    rw [serve_every fun x => (Reads.served pw' (Reads.of_plain (m := o) (ht.1 x) fun _ u => u)).1] at v
    exact Live.imp (Live.bind_iff.1 v) fun _ y => y
/-- Oracles computed from oracles below: the count holds on all branches. -/
theorem caps_via {f : (x : Q) → Prog G RG (R x)} {j k : ℕ} (hf : ∀ x, Reads a' o' (f x) (if o x then k else 0))
    {t : Tree S Q R α} {q d h} (ht : t.Caps o (Reads a o · j) q d h) :
    (t.serve (fun x (s : Unit) => (·, s) <$> f x) (fun y _ => .ret y) ()).Caps o' (Reads a' o' · (j * k)) q d (k * h) := by
  induction t generalizing q d h with
  | ret b => trivial
  | draw p g ih => exact fun b hb => ih b (ht b hb)
  | ask x g ih =>
    have h1 := ht.1
    have e : (if o x then k else 0) + k * (h - (o x).toNat) = k * h := by
      cases hx : o x <;> simp only [hx] at h1 ⊢
      · simp
      · obtain ⟨h, rfl⟩ := Nat.exists_eq_add_of_le' h1
        simp [Nat.mul_add, Nat.add_comm]
    exact caps_after.2 (Law.spends_map.2 (Law.spends_of_calls (hf x).calls (by omega) fun r m hm =>
      (ih r (ht.2 r)).mono (fun _ u => u) le_rfl le_rfl (by omega)))
  | act m op g ih => exact ⟨ht.1, fun i => ih i (ht.2 i)⟩
  | layer l g t ih =>
    exact ⟨fun x => (Reads.served (fun x s _ => ⟨f x, hf x, rfl⟩) (ht.1 x)).2 (), ht.2.1, ht.2.2.1, ih ht.2.2.2⟩
end Vrf.Qrom
