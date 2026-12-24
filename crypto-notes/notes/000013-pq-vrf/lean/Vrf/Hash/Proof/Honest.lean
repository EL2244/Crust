import Vrf.Hash.Proof.Finder
/-! A scheme with no state whose honest runs verify at each fixed hash has no gap in any game. -/
noncomputable section
namespace Vrf.Hash
open Classical Common Quantum Vrf.Core
variable {Q G α β σ : Type} {R : Q → Type} {RG : G → Type}
theorem fixed_map (g : (z : Q) → R z) (p : Prog Q R α) (f : α → β) : fixed g (f <$> p) = (fixed g p).map f := by
  rw [← bind_pure_comp, fixed_bind]; rfl
theorem fixed_pure (g : (z : Q) → R z) (a : α) : fixed g (pure a) = .pure a := rfl
theorem fixed_sample (g : (z : Q) → R z) (l : PMF α) : fixed g (sample l) = l := PMF.bind_pure _
theorem fixed_serve_inv {g : (z : G) → RG z} {h : (x : Q) → σ → Prog G RG (R x × σ)} {Inv : σ → Prop}
    (hh : ∀ x s, Inv s → ∀ r ∈ (fixed g (h x s)).support, Inv r.2) (p : Prog Q R α) :
    ∀ s, Inv s → ∀ r ∈ (fixed g (p.serve h s)).support, Inv r.2 := by
  induction p with
  | ret a => intro s hs r hr; cases (PMF.mem_support_pure_iff ..).1 hr; exact hs
  | draw p k ih => intro s hs r hr; obtain ⟨b, -, hb⟩ := (PMF.mem_support_bind_iff ..).1 hr; exact ih b s hs r hb
  | ask x k ih =>
    intro s hs r hr
    rw [show (Prog.ask x k).serve h s = h x s >>= fun r => (k r.1).serve h r.2 from rfl, fixed_bind] at hr
    obtain ⟨b, hb, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
    exact ih _ _ (hh x s hs b hb) r hr
theorem mem_fixed_each {g : (z : Q) → R z} {n : ℕ} {f : Fin n → Prog Q R α} {v} (h : v ∈ (fixed g (each n f)).support) (i) :
    v i ∈ (fixed g (f i)).support := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    simp only [each, fixed_bind, fixed_pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at h
    obtain ⟨a, ha, w, hw, rfl⟩ := h
    cases i using Fin.cases with
    | zero => exact ha
    | succ i => exact ih hw i
theorem bind_true_zero {l : PMF α} {f : α → PMF Prop} (h : ∀ a ∈ l.support, f a True = 0) : l.bind f True = 0 := by
  refine le_antisymm ((bind_true_le l (f' := fun _ => .pure False) fun a ha => (h a ha).le.trans zero_le).trans ?_) zero_le
  simp [PMF.pure_apply]
theorem correct_of (S : Scheme Q R) {E : Env Q R} (hE : Tabled E All)
    (h : ∀ g, ∀ k ∈ (fixed g S.keygen).support, ∀ x a, (∀ r ∈ (fixed g (S.prove k.1 k.2 x a)).support, r.2 = k.2) ∧
      ∀ b, fixed g (S.fails b k.1 (k.2, k.2) x a) = .pure False) : (∀ x a, S.gapAt E x a = 0) ∧
    ∀ U due A, (S.system U).chance E (Scheme.gaps U due) A = 0 ∧ (S.system U).chance E (Scheme.errs U) A = 0 := by
  refine ⟨fun x a => tabled_zero hE fun g => ?_, fun U due A => ?_⟩
  · rw [fixed_bind]; exact bind_true_zero fun k hk => by simp [(h g k hk x a).2, PMF.pure_apply]
  have (win : (S.system U).Goal (Fin U.n × S.In × S.Aux)) (hw : ∀ g a s, (∀ i, ∃ k ∈ (fixed g S.keygen).support,
      s.1 i = k.1 ∧ s.2.1 i = (k.2, k.2)) → fixed g (win a s) True = 0) : (S.system U).chance E win A = 0 := by
    refine tabled_zero hE fun g => ?_
    simp only [Code.run, System.game, fixed_bind]
    refine bind_true_zero fun y hy => bind_true_zero fun r hr => hw g _ _ (fixed_serve_inv (Inv := fun s : (S.system U).State =>
      ∀ i, ∃ k ∈ (fixed g S.keygen).support, s.1 i = k.1 ∧ s.2.1 i = (k.2, k.2)) (fun x s hs r hr => ?_) _ _ ?_ r hr)
    · rcases x with x | x | (⟨i, x, a⟩ | i) | x <;>
        simp only [System.host, fixed_map, fixed_pure, PMF.mem_support_map_iff, PMF.mem_support_pure_iff] at hr
      · obtain ⟨_, -, rfl⟩ := hr; exact hs
      · obtain ⟨_, -, rfl⟩ := hr; exact hs
      · obtain ⟨_, ⟨w, hw, rfl⟩, rfl⟩ := hr
        intro j
        obtain ⟨k, hk, e₁, e₂⟩ := hs i
        rw [e₁, e₂] at hw
        by_cases hj : j = i
        · subst hj; exact ⟨k, hk, e₁, by simp [e₂, (h g k hk x a).1 w hw]⟩
        · simpa [Function.update_of_ne hj] using hs j
      · obtain ⟨_, rfl, rfl⟩ := hr; exact hs
      · exact x.elim
    · simp only [fixed_map, PMF.mem_support_map_iff] at hy
      obtain ⟨_, ⟨v, hv, rfl⟩, rfl⟩ := hy
      exact fun i => ⟨v i, mem_fixed_each hv i, rfl, rfl⟩
  refine ⟨this _ fun g a s hs => ?_, this _ fun g a s hs => ?_⟩ <;> obtain ⟨k, hk, e₁, e₂⟩ := hs a.1
  · simp only [Scheme.gaps, fixed_map, e₁, e₂, (h g k hk _ _).2, PMF.pure_map]; simp [PMF.pure_apply]
  · simp only [Scheme.errs, e₁, e₂, (h g k hk _ _).2]; simp [PMF.pure_apply]
end Vrf.Hash
