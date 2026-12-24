import Vrf.Vole.Proof.Hide.Tidy
/-! # Proofs that share a salt -/
noncomputable section
namespace Vrf.Vole.Setup
open Classical Common Gadget Shape Function
open scoped ENNReal
variable {S : Shape} {R : Rel S.K S.Wit S.Pad} {X : Space (S := S)} {ζ : Ending X} {A : Setup R X ζ} {Q N q n : ℕ} {r : A.End}
/-- The salt is more than the sent part. -/
def Named (A : Setup R X ζ) : Prop := ∀ e, A.sa ≠ .bare e
/-- The number of simulated proofs under the salt σ. -/
def under (r : A.End) (σ : X.Salt) : ℕ := r.sim.countP fun y => ∃ m ∈ y.2, m.σ = σ
theorem Salted.eq {s s' : A.St} {a a' σ} (c : ¬ collide r) (h : Salted s a σ r.2.log) (h' : Salted s' a' σ r.2.log) :
    a = a' ∧ (A.Named → A.U.st s = A.U.st s') := by
  unfold Salted at h h'
  unfold Named
  rcases e : A.sa with _ | e' | e' <;> simp only [e] at h h'
  · have : (A.U.st s, a) = (A.U.st s', a') := by_contra fun n => c ⟨e, _, _, _, _, σ, n, h, h'⟩
    exact ⟨congrArg Prod.snd this, fun _ => congrArg Prod.fst this⟩
  · have := e'.injective (h.symm.trans h')
    exact ⟨congrArg Prod.snd this, fun _ => congrArg Prod.fst this⟩
  · exact ⟨e'.injective (h.symm.trans h'), fun n => (n e' rfl).elim⟩
theorem countP_le_one {α : Type} {p : α → Bool} : ∀ {l : List α}, l.Pairwise (fun a b => ¬ (p a ∧ p b)) → l.countP p ≤ 1
  | [], _ => Nat.zero_le _
  | a :: l, h => by
    obtain ⟨h, h'⟩ := List.pairwise_cons.1 h
    rw [List.countP_cons]
    split
    · next e => rw [List.countP_eq_zero.2 fun b hb c => h b hb ⟨e, c⟩]
    · exact countP_le_one h'
theorem pairwise_ne {α β : Type} {f : α → β} : ∀ {l : List α}, l.Pairwise (fun a b => f a ≠ f b) →
    ∀ {a b}, a ∈ l → b ∈ l → a ≠ b → f a ≠ f b
  | x :: l, h, a, b, ha, hb, n => by
    obtain ⟨h, h'⟩ := List.pairwise_cons.1 h
    rcases List.mem_cons.1 ha with e | ha' <;> rcases List.mem_cons.1 hb with e' | hb'
    exacts [(n (e.trans e'.symm)).elim, e ▸ h _ hb', e' ▸ (h _ ha').symm, pairwise_ne h' ha' hb' n]
variable (T : Tidy Q N q n r)
include T
theorem Tidy.salts (o : A.co.once) (s : A.Named) (c : ¬ collide r) :
    r.sim.Pairwise fun y y' => ∀ m ∈ y.2, ∀ m' ∈ y'.2, m.σ ≠ m'.σ :=
  (T.apart o).imp_of_mem fun hy hy' n m hm m' hm' e => n (((T.salted _ hy m hm).1.eq c (e ▸ (T.salted _ hy' m' hm').1)).2 s)
theorem Tidy.under_once (o : A.co.once) (s : A.Named) (c : ¬ collide r) (t : 0 < A.t) (σ) : under r σ ≤ A.t :=
  (countP_le_one ((T.salts o s c).imp fun h ⟨a, b⟩ => by
    obtain ⟨m, hm, e⟩ := of_decide_eq_true a
    obtain ⟨m', hm', e'⟩ := of_decide_eq_true b
    exact h m hm m' hm' (e.trans e'.symm))).trans t
theorem Tidy.under_fresh (c : ¬ collide r) (d : ¬ crowd r) (σ) : under r σ ≤ A.t := by
  by_cases h : ∃ y ∈ r.sim, ∃ m ∈ y.2, m.σ = σ
  · obtain ⟨y, hy, m, hm, rfl⟩ := h
    refine le_trans (List.countP_mono_left fun y' hy' a => ?_) (not_lt.1 fun e => d ⟨m.π.sent, e⟩)
    obtain ⟨m', hm', e⟩ := of_decide_eq_true a
    exact decide_eq_true ⟨m', hm', ((T.salted _ hy' m' hm').1.eq c (e ▸ (T.salted _ hy m hm).1)).1⟩
  · exact (List.countP_eq_zero.2 fun y hy a => h ⟨y, hy, of_decide_eq_true a⟩).trans_le (Nat.zero_le _)
omit T in
theorem jobs_sub : ∀ (L : List (A.St × A.W)) (l : A.Sim), ((jobs L l).map fun j => some j.m).Sublist (l.map Prod.snd)
  | [], _ => by simp [jobs]
  | _ :: _, [] => by simp [jobs]
  | x :: L, (s, none) :: l => (jobs_sub L l).cons _
  | x :: L, (s, some m) :: l => (jobs_sub L l).cons₂ _
theorem Tidy.jobs_salts (o : A.co.once) (s : A.Named) (c : ¬ collide r) : r.jobs.Pairwise fun j j' => j.m.σ ≠ j'.m.σ := by
  have : (r.sim.map Prod.snd).Pairwise fun y y' => ∀ m ∈ y, ∀ m' ∈ y', m.σ ≠ m'.σ := List.pairwise_map.2 (T.salts o s c)
  exact (List.pairwise_map.1 (this.sublist (jobs_sub ..))).imp fun h => h _ rfl _ rfl
theorem Tidy.not_meet (o : A.co.once) (s : A.Named) (c : ¬ collide r) (k : ¬ stuck r) {n} (ω : A.Ω n) : ¬ meet r ω := by
  have p := T.jobs_salts o s c
  rintro (⟨j, hj, z, hz, new, h⟩ | h)
  · rcases T.calls z hz with ⟨y, hy, e⟩ | e | e | ⟨j', hj', e, no⟩
    · exact new y hy e
    · rw [hid_salt h] at e; cases e
    · exact k e
    · have : j = j' := by_contra fun n => pairwise_ne (f := fun j : A.Job => j.m.σ) p hj hj' n
          (Option.some.inj ((hid_salt h).symm.trans e))
      exact no _ (this ▸ h)
  · exact h (p.imp fun n z a => n (Option.some.inj ((hid_salt a.1).symm.trans (hid_salt a.2))))
omit T
/-- With one proof for each statement and a salt that names it, proofs meet only if salts collide. -/
theorem meet_once (hU : A.U.Direct A.x A.a) (o : A.co.once) (s : A.Named) :
    A.Rare (fun n r => mean (unif (A.Ω n)) fun ω => ind (meet r ω ∧ ¬ collide r ∧ ¬ stuck r)) fun _ _ => 0 :=
  fun _ _ _ E B _ _ hB => mean_le _ fun r hr => mean_le _ fun ω _ =>
    (ind_neg fun h => (tidy hU E B hB r hr).not_meet o s h.2.1 h.2.2 ω h.1).le
end Vrf.Vole.Setup
