import Games.N000001.Strong
import Games.N000001.QuantumGames
import Common.Threshold.Proof.Mldsa
/-! With one party and any marks, the strong goal of note 000001 contains SUF-CMA of a scheme whose signatures always verify, for instance ML-DSA-65
with the commitment hash as the mark. -/
open Sylvanite Common Common.Threshold Classical
namespace Games.N000001.Strong
variable {Q Y α β : Type} {R : Q → Type} {Γ : SigScheme Q R} (μ : Γ.Sig → Y)

/-- The moves of `plays`, with a list of the answers. -/
def listing (pk : Γ.PK) : (x : Q ⊕ Bytes) → ℕ × List (Bytes × Option Γ.Sig) →
    Prog (Move (solo μ)) Move.Reply (Two R (fun _ => Option Γ.Sig) x × ℕ × List (Bytes × Option Γ.Sig))
  | .inl x, n => (·, n) <$> call (R := Move.Reply) (.oracle x)
  | .inr m, n => (fun r => (r.bind (·.1), n.1 + 1, (m, r.bind (·.1)) :: n.2)) <$> call (R := Move.Reply) (.step () n.1 (.inl (.sign (request pk m))))

/-- A signature that was issued on `m` with the mark of `s`, or else `s`. -/
noncomputable def twin (l : List (Bytes × Option Γ.Sig)) (m : Bytes) (s : Γ.Sig) : Γ.Sig := if h : ∃ s', μ s' = μ s ∧ (m, some s') ∈ l then h.choose else s

/-- A forger as an adversary, which names such a signature beside its own. -/
noncomputable def pairs (B : Γ.Forger (Bytes × Γ.Sig)) : Adversary (solo μ) (Forgery (types Γ Y) × Γ.Sig) := fun i =>
  (fun o => (⟨held i.1, o.1.1, o.1.2⟩, twin μ o.2.2 o.1.1 o.1.2)) <$> (B i.1).serve (listing μ i.1) (0, [])

/-- Under the oracle `H`, each signature of the signer verifies. -/
def Sound (Γ : SigScheme Q R) (H : ∀ x, R x) : Prop :=
  ∀ k ∈ (fixed H Γ.keygen).support, ∀ m s, some s ∈ (fixed H (Γ.sign k.2 m)).support → fixed H (Γ.verify k.1 m s) = PMF.pure True

variable {μ} (f : Committee (types Γ Y) → ℕ) (level : Fin 5)

theorem listed (k : Γ.PK × Γ.SK) (B : Prog (Q ⊕ Bytes) (Two R fun _ => Option Γ.Sig) α) (n : ℕ) (w : Threshold.Log (solo μ)) (pub : w.pub = k.1)
    (old : ∀ m t, w.Started () m t → m < n) :
    Same ((up (((B.serve (listing μ k.1) (n, signed w)).serve (relay μ) w).serve (Γ.oracle k.2) (signed w))).bind fun o => .pure (o.1.1.1, o.1.1.2.2, o.2))
      ((up (B.serve (Γ.oracle k.2) (signed w))).bind fun o => .pure (o.1, o.2, o.2)) := by
  induction B generalizing n w with
  | ret a => exact .refl _
  | draw p g ih => exact same_draw fun b => ih b n w pub old
  | ask x g ih =>
    rcases x with x | m
    · exact same_ask fun r => ih r n w pub old
    · have fresh : (Sum.inl (Command.sign (request (Y := Y) k.1 m)) : _ ⊕ Empty).isLeft → ∀ t, ¬ w.Started () n t := fun _ t h => (old _ _ h).false
      have e : asked (Y := Y) k.1 (.inl (.sign (request k.1 m))) = some m := by simp [asked, request]
      simp only [Prog.serve, listing, call, Functor.map, Prog.bind, relay, if_pos fresh, pub, e, Option.elim, Function.comp]
      erw [up_bind, bind_assoc, up_bind (Γ.oracle k.2 (.inr m) _), up_map, bind_assoc, bind_assoc, bind_assoc]
      refine (Same.refl _).bind fun s => ?_
      have := ih s (n + 1) (w.add (.step () n (.inl (.sign (request k.1 m))) s (marks μ s))) pub fun m t ⟨_, _, h⟩ => by
        rcases List.mem_cons.1 h with h | h
        · cases h; omega
        · exact (old _ _ ⟨_, _, h⟩).trans n.lt_succ_self
      simpa [signed, Log.add, e, pub, Comp.bind] using this

theorem _root_.Games.N000001.Ends.support (H : ∀ x, R x) {P : α → Prop} {c : Comp Q R α} (h : Ends P c) : ∀ a ∈ (c.eval H).support, P a := by
  induction c with
  | pure a => intro _ e; cases (PMF.mem_support_pure_iff ..).1 e; exact h
  | sample p k ih => intro a e; obtain ⟨b, -, e⟩ := (PMF.mem_support_bind_iff ..).1 e; exact ih b (h b) a e
  | query x k ih => exact ih _ (h _)

theorem eval_le (H : ∀ x, R x) (c : Comp Q R α) {u v : α → Comp Q R Bool} (uv : ∀ a ∈ (c.eval H).support, (u a).eval H true ≤ (v a).eval H true) :
    (c.bind u).eval H true ≤ (c.bind v).eval H true := by
  simp only [eval_bind, PMF.bind_apply]
  refine ENNReal.tsum_le_tsum fun a => ?_
  by_cases e : c.eval H a = 0
  exacts [by simp [e], mul_le_mul_right (uv a e) _]

theorem issued (H : ∀ x, R x) (sk) {P : Bytes × Option Γ.Sig → Prop} (h : ∀ m, ∀ s ∈ (fixed H (Γ.sign sk m)).support, P (m, s))
    (B : Prog (Q ⊕ Bytes) (Two R fun _ => Option Γ.Sig) α) (l) (hl : ∀ x ∈ l, P x) : ∀ o ∈ ((up (B.serve (Γ.oracle sk) l)).eval H).support, ∀ x ∈ o.2, P x := by
  induction B generalizing l with
  | ret a => intro _ e; cases (PMF.mem_support_pure_iff ..).1 e; exact hl
  | draw p k ih => intro a e; obtain ⟨b, -, e⟩ := (PMF.mem_support_bind_iff ..).1 e; exact ih b l hl a e
  | ask x k ih =>
    rcases x with x | m
    · exact ih _ l hl
    · intro a e
      erw [Prog.serve, up_bind, up_map, bind_assoc, eval_bind] at e
      obtain ⟨s, d, e⟩ := (PMF.mem_support_bind_iff ..).1 e
      exact ih s _ (List.forall_mem_cons.2 ⟨h m s (fixed_eq H _ ▸ d), hl⟩) a e

theorem pairs_fixed (H : ∀ x, R x) (h : Sound Γ H) (B) :
    Γ.suf (.fixed H) B ≤ (Model.static f).adv (.fixed H) ∅ ((Model.static f).strong (marking μ) level) (pairs μ B) := by
  rw [adv_strong, SigScheme.suf, pr_eq, law_fixed, law_fixed]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_
  simp only [bit, pairs, serve_map, up_map, up_bind, up_pure, bind_assoc, Comp.bind]
  refine eval_le H _ fun k hk => ?_
  obtain ⟨a, b⟩ := relayed f k ((B k.1).serve (listing μ k.1) (0, [])) _ (holds k)
  have c := ((listed (μ := μ) k (B k.1) 0 ⟨k.1, []⟩ rfl fun _ _ ⟨_, _, h⟩ => nomatch h).symm.trans (a.bind fun _ => .refl _))
  simp only [bind_assoc, Comp.bind] at c
  have d := c.bind (f := fun o => (up (Γ.verify k.1 o.1.1 o.1.2)).bind fun v => .pure (decide (v ∧ (o.1.1, some o.1.2) ∉ o.2.2))) fun _ => .refl _
  simp only [bind_assoc, Comp.bind] at d
  refine (le_of_eq (by convert congrArg (· true) (d.eval H); rfl)).trans (eval_le H _ fun o ho => ?_)
  obtain ⟨⟨_, pub, calm⟩, e⟩ := (b.and (serve_extends _ (P := Serves fun _ => True)
    (.serve (by rintro (x | m) n <;> exact ⟨trivial, fun _ => trivial⟩) ..) _)).support H o ho
  obtain ⟨t, ht, same⟩ : ∃ t ∈ ((up ((B k.1).serve (Γ.oracle k.2) [])).eval H).support, (t.1, t.2, t.2) = (o.1.1, o.1.2.2, signed o.2.log) := by
    have := c.eval H
    rw [eval_bind, eval_bind] at this
    obtain ⟨t, x, y⟩ := (PMF.mem_support_bind_iff ..).1 ((congrArg ((o.1.1, o.1.2.2, signed o.2.log) ∈ PMF.support ·) this).mpr
      ((PMF.mem_support_bind_iff ..).2 ⟨o, ho, (PMF.mem_support_pure_iff ..).2 rfl⟩))
    exact ⟨t, x, ((PMF.mem_support_pure_iff ..).1 y).symm⟩
  have list : o.1.2.2 = signed o.2.log := (congrArg (·.2.1) same).symm.trans (congrArg (·.2.2) same)
  have valid := issued H k.2 (P := fun x => ∀ s ∈ x.2, fixed H (Γ.verify k.1 x.1 s) = PMF.pure True)
    (fun m s x s' y => h k (fixed_eq H _ ▸ hk) m s' (y ▸ x)) _ [] nofun t ht
  rw [show t.2 = _ from congrArg (·.2.2) same] at valid
  obtain ⟨safe, new⟩ := wins' f level _ calm (pub ▸ e) o.1.1.1 o.1.1.2
  rw [pub] at safe new
  refine eval_le H _ fun v _ => ?_
  by_cases w : v ∧ (o.1.1.1, some o.1.1.2) ∉ signed o.2.log
  swap; · simp [Comp.eval, w]
  refine (PMF.coe_le_one ..).trans ?_
  rw [list, twin]; split
  · rename_i x
    have := valid _ x.choose_spec.2 _ rfl
    rw [fixed_eq] at this
    have ne : o.1.1.2 ≠ x.choose := fun y => w.2 (y ▸ x.choose_spec.2)
    simp [held, eval_bind, Comp.eval, this, w.1, x.choose_spec.1, ne, show (Model.static f).Protects _ _ ⟨k.1, 1, {()}, (0 : ℕ)⟩ from safe]
  · rename_i x
    simp [eval_bind, Comp.eval, w.1, safe, new fun s a b => x ⟨s, a, b⟩]

/-- At each fixed oracle under which signatures verify, and under the random oracle if they do under all. -/
theorem suf_le (B) : (∀ H, Sound Γ H → Γ.suf (.fixed H) B ≤ (Model.static f).adv (.fixed H) ∅ ((Model.static f).strong (marking μ) level) (pairs μ B)) ∧
    ((∀ x, Countable (R x)) → (∀ H, Sound Γ H) → ∀ ν, Γ.suf (.random ν) B ≤ (Model.static f).adv (.random ν) ∅ ((Model.static f).strong (marking μ) level) (pairs μ B)) := by
  refine ⟨fun H h => pairs_fixed f level H h B, fun _ h ν => ?_⟩
  have l (c : Prog Q R Prop) : (Env.random ν).law c = lazy ν c (Log.get []) := by rw [law_eq, law_random, lazy_eq]; rfl
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_
  rw [l, l]
  refine Witness.lazy_le_lazy _ _ _ _ fun H => (ENNReal.toReal_le_toReal (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).1 ?_
  have := pairs_fixed (μ := μ) f level H (h H) B
  rwa [SigScheme.suf, Model.adv, Env.Pr, Env.Pr, law_eq, law_eq, law_fixed, law_fixed, ← fixed_eq, ← fixed_eq] at this

/-- It makes the calls of the forger. -/
theorem pairs_calls (b : Bool) (n) (B : Γ.Forger (Bytes × Γ.Sig)) (i) (h : (B i.1).Calls (·.isLeft == b) n) : (pairs μ B i).Calls (·.isOracle == b) n :=
  calls_map _ (calls_serve _ (fun x s => .inr (by cases x <;> exact ⟨_, _, rfl, id⟩)) h _)

/-- ML-DSA-65 on ideal draws meets the premise. -/
theorem mldsa_sound (full L H) : Sound (World.rom.mldsa full Stock.key L 55) H := fun k hk m s hs => by
  obtain ⟨a, -, hk⟩ := (PMF.mem_support_bind_iff ..).1 hk
  obtain ⟨t, ht, hk⟩ := (PMF.mem_support_bind_iff ..).1 hk
  cases (PMF.mem_support_pure_iff ..).1 hk
  exact Witness.mldsa_correct full L H m a t ht s hs

end Games.N000001.Strong
