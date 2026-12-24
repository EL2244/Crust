import Vrf.Qrom.Proof.Counted.Budgets
/-! # Conditions on paths pass between programs with one law under every host -/
noncomputable section
namespace Vrf.Qrom
open Classical Common Quantum
variable {Q G α τ σ : Type} {R : Q → Type} {RG : G → Type}

/-- The calls and answers along a path that can occur. -/
def Trace : Prog Q R α → List ((x : Q) × R x) → Prop
  | .ret _, l => l = []
  | .draw p k, l => ∃ b ∈ p.support, Trace (k b) l
  | .ask x k, l => ∃ r l', l = ⟨x, r⟩ :: l' ∧ Trace (k r) l'
variable [∀ x, Nonempty (R x)]
theorem exists_trace (p : Prog Q R α) : ∃ l, Trace p l := by
  induction p with
  | ret a => exact ⟨[], rfl⟩
  | draw p k ih => obtain ⟨b, hb⟩ := p.support_nonempty; obtain ⟨l, u⟩ := ih b; exact ⟨l, b, hb, u⟩
  | ask x k ih => obtain ⟨l, u⟩ := ih (Classical.arbitrary _); exact ⟨_, _, l, rfl, u⟩
/-- The host that answers from a list, as long as the calls follow it. -/
def script (x : Q) : Option (List ((x : Q) × R x)) → PMF (R x × Option (List ((x : Q) × R x)))
  | some (c :: l) => if e : c.1 = x then .pure (e ▸ c.2, some l) else .pure (Classical.arbitrary _, none)
  | _ => .pure (Classical.arbitrary _, none)
theorem script_none (p : Prog Q R α) : ∀ r ∈ (lawWith script p none).support, r.2 = none := by
  induction p with
  | ret a => intro r hr; cases (PMF.mem_support_pure_iff _ _).1 hr; rfl
  | draw p k ih => intro r hr; obtain ⟨b, -, u⟩ := (PMF.mem_support_bind_iff ..).1 hr; exact ih b r u
  | ask x k ih => intro r hr; rw [lawWith, script, PMF.pure_bind] at hr; exact ih _ r hr; nofun
theorem trace_iff (p : Prog Q R α) (l) : Trace p l ↔ ∃ a, (a, some []) ∈ (lawWith script p (some l)).support := by
  induction p generalizing l with
  | ret a => simp [Trace, lawWith, eq_comm]
  | draw p k ih => simp only [Trace, lawWith, PMF.mem_support_bind_iff, ih]; tauto
  | ask x k ih =>
    have dead (r) : ¬ ∃ a, (a, some []) ∈ (lawWith script (k r) none).support := fun ⟨_, u⟩ => nomatch script_none _ _ u
    rcases l with _ | ⟨⟨y, r⟩, l⟩
    · rw [lawWith, script, PMF.pure_bind]
      · exact iff_of_false (by rintro ⟨_, _, e, _⟩; cases e) (dead _)
      · nofun
    · rw [lawWith, script]
      split
      · rename_i e
        cases e
        rw [PMF.pure_bind, ← ih]
        exact ⟨by rintro ⟨_, _, e, u⟩; cases e; exact u, fun u => ⟨r, l, rfl, u⟩⟩
      · rename_i e
        rw [PMF.pure_bind]
        exact iff_of_false (by rintro ⟨_, _, e', _⟩; cases e'; exact e rfl) (dead _)
theorem Trace.same {p p' : Prog Q R α} (e : Same p p') {l} (u : Trace p l) : Trace p' l := by
  rwa [trace_iff, ← e, ← trace_iff]

/-- A condition on programs that is checked call by call. -/
structure Check (P : Prog Q R α → τ → Prop) (step : (x : Q) → τ → (R x → τ → Prop) → Prop) : Prop where
  ret : ∀ a t, P (.ret a) t
  draw : ∀ (β : Type) (p : PMF β) k t, P (.draw p k) t ↔ ∀ b ∈ p.support, P (k b) t
  ask : ∀ x k t, P (.ask x k) t ↔ step x t fun r t' => P (k r) t'
  mono : ∀ x t F F', (∀ r t', F r t' → F' r t') → step x t F → step x t F'
  inter : ∀ x t (ι : Type) [Nonempty ι] (F : ι → R x → τ → Prop), (∀ i, step x t (F i)) → step x t fun r t' => ∀ i, F i r t'
def Along (step : (x : Q) → τ → (R x → τ → Prop) → Prop) : List ((x : Q) × R x) → τ → Prop
  | [], _ => True
  | c :: l, t => step c.1 t fun r t' => r = c.2 → Along step l t'
theorem Check.iff {P : Prog Q R α → τ → Prop} {step} (C : Check P step) (p t) : P p t ↔ ∀ l, Trace p l → Along step l t := by
  induction p generalizing t with
  | ret a => exact iff_of_true (C.ret a t) (by rintro _ rfl; trivial)
  | draw p k ih =>
    rw [C.draw]
    exact ⟨fun u l ⟨b, hb, v⟩ => (ih b t).1 (u b hb) l v, fun u b hb => (ih b t).2 fun l v => u l ⟨b, hb, v⟩⟩
  | ask x k ih =>
    rw [C.ask]
    refine ⟨?_, fun u => ?_⟩
    · rintro u _ ⟨r, l, rfl, v⟩
      exact C.mono _ _ _ _ (fun _ t' w (e : _ = r) => (ih r t').1 (e ▸ w) l v) u
    · have : Nonempty {c : R x × List ((x : Q) × R x) // Trace (k c.1) c.2} :=
        let ⟨l, v⟩ := exists_trace (k (Classical.arbitrary _)); ⟨⟨(_, l), v⟩⟩
      exact C.mono _ _ _ _ (fun r t' w => (ih r t').2 fun l v => w ⟨(r, l), v⟩ rfl)
        (C.inter x t _ _ fun c : {c : R x × List ((x : Q) × R x) // Trace (k c.1) c.2} => u _ ⟨c.1.1, c.1.2, rfl, c.2⟩)
theorem Check.same {P : Prog Q R α → τ → Prop} {step} (C : Check P step) {p p'} (e : Same p p') {t} (u : P p t) : P p' t :=
  (C.iff p' t).2 fun l v => (C.iff p t).1 u l (v.same fun σ h s => (e σ h s).symm)

theorem calls_same {o : Q → Bool} {p p' : Prog Q R α} (e : Same p p') {n} (u : Law.Calls o p n) : Law.Calls o p' n :=
  Check.same (step := fun x n F => (o x).toNat ≤ n ∧ ∀ r, F r (n - (o x).toNat)) ⟨fun _ _ => trivial, fun _ _ _ _ => .rfl,
    fun _ _ _ => .rfl, fun _ _ _ _ i v => ⟨v.1, fun r => i _ _ (v.2 r)⟩,
    fun _ _ _ _ _ v => ⟨(v (Classical.arbitrary _)).1, fun r i => (v i).2 r⟩⟩ e u
omit [∀ x, Nonempty (R x)] in
theorem spends_inter {o : G → Bool} {ι : Type} [Nonempty ι] {F : ι → α → ℕ → Prop} {p : Prog G RG α} {n}
    (u : ∀ i, Law.Spends o p n (F i)) : Law.Spends o p n fun r m => ∀ i, F i r m := by
  induction p generalizing n with
  | ret a => exact u
  | draw p k ih => exact fun b hb => ih b fun i => u i b hb
  | ask x k ih => exact ⟨(u (Classical.arbitrary _)).1, fun r => ih r fun i => (u i).2 r⟩
theorem own_same {a : Q → Bool} {o : G → Bool} {h : (x : Q) → σ → Prog G RG (R x × σ)} {p p' : Prog Q R α} (e : Same p p')
    {s n} (u : Law.Own a o h p s n) : Law.Own a o h p' s n := by
  refine Check.same (P := fun p (t : σ × ℕ) => Law.Own a o h p t.1 t.2) (step := fun x t F =>
    if a x then ∀ r, F r t else Law.Spends o (h x t.1) t.2 fun r m => F r.1 (r.2, m)) ⟨fun _ _ => trivial, fun _ _ _ _ => .rfl,
    fun _ _ _ => .rfl, fun x t F F' i v => ?_, fun x t ι _ F v => ?_⟩ e (t := (s, n)) u
  · split at v
    · exact (if_pos ‹_›).mpr fun r => i _ _ (v r)
    · exact (if_neg ‹_›).mpr (v.imp fun _ _ => i _ _)
  · split
    · exact fun r i => (if_pos ‹_›).mp (v i) r
    · exact spends_inter fun i => (if_neg ‹_›).mp (v i)
end Vrf.Qrom
