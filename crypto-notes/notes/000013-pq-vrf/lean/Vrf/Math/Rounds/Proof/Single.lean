import Vrf.Math.Rounds.Proof.Lucky
import Vrf.Nizk.Proof.Basic
/-! # One challenge at a time, and a check at the end of a run -/
noncomputable section
namespace Vrf.Rounds
open Classical Common Nizk Function
open scoped ENNReal
variable {G Z D α β : Type} {RG : G → Type} {V : Z → Type} {T T' : Table V} {ν : (z : Z) → PMF (V z)}

theorem single : Single := by
  intro Z D V Λ ν ε γ k hε ok
  have closed : ∀ z, ∀ x ∈ Λ.game.cell z, Λ.game.cell x ⊆ Λ.game.cell z := fun z x hx => by
    rcases List.mem_append.1 hx with h | h
    · show Λ.also x ++ [x] ⊆ _
      rw [(ok.side z x h).2.1]; simpa using hx
    · cases List.mem_singleton.1 h; exact List.Subset.refl _
  refine ⟨ok.spread, ok.few, fun z => List.mem_append_right _ (by simp), closed, fun z => ?_, ?_, fun T z hT nc nw hz => ?_⟩
  · show ((Λ.also z ++ [z]).filter _).length ≤ 1
    rw [List.filter_append, List.filter_eq_nil_iff.2 fun x hx => by simpa using (show Λ.game.Loose x from (ok.side z x hx).1), List.nil_append]
    exact List.length_filter_le _ [z]
  · rintro ⟨z, v, h, -⟩; cases h
  refine chance_le_of_mean hε ?_
  show mean (reveal ν (Λ.also z ++ [z]) T) _ ≤ _
  rw [reveal_append, mean_bind]
  refine mean_le _ fun T₁ h₁ => ?_
  obtain ⟨g, known, off⟩ := mem_reveal h₁
  have old : ∀ x, T₁ x ≠ none → x ∉ Λ.also z → T x ≠ none := fun x h m => off x m ▸ h
  have nz : z ∉ Λ.also z := fun m => by rw [(ok.side z z m).2.1] at m; cases m
  have z₁ : T₁ z = none := (off z nz).trans hz
  have quiet : ∀ A, Λ.Quiet A T T₁ := fun A => ⟨g, fun x d a b => by
    by_cases m : x ∈ Λ.also z
    · obtain ⟨v, -, e⟩ := b; simp [(ok.side z x m).1.2 v] at e
    · exact (old x b.ne_none m a).elim⟩
  have ready : Λ.game.Ready T₁ := fun x hx y hy => by
    by_cases m : x ∈ Λ.also z
    · have : y ∈ Λ.also x ++ [x] := hy
      rw [(ok.side z x m).2.1] at this; cases List.mem_singleton.1 this; exact hx
    · exact g.ne_none (hT x (old x hx m) y hy)
  have nc₁ : ¬ Λ.Clash T₁ := fun ⟨x, y, d, n, a, b⟩ =>
    nc ⟨x, y, d, n, ((quiet {d}).has (by simp)).1 a, ((quiet {d}).has (by simp)).1 b⟩
  have nw₁ : ¬ Λ.game.Won T₁ := fun ⟨x, v, a, b⟩ => by
    by_cases m : x ∈ Λ.also z
    · exact (ok.side z x m).2.2 _ _ b
    · have k := old x (by simp [a]) m
      exact nw ⟨x, v, off x m ▸ a, ok.steady T T₁ x v hT (fun y hy => hT x k y (List.mem_append_left _ hy)) (quiet _) b⟩
  rw [reveal_one z₁, mean_map]
  refine le_trans (mean_ind_mono _ fun v _ ⟨⟨x, w, a, b⟩, _, hq⟩ => ?_) (mean_le_of_chance (ok.rare T₁ z ready nc₁ nw₁ known z₁))
  have quiet' : Λ.Quiet (Λ.names z) T₁ (update T₁ z (some v)) := ⟨.update z₁ v, fun y d c e => by
    have : y = z := by by_contra n; exact e.ne_none ((update_of_ne n ..).trans c)
    subst this
    obtain ⟨p, r⟩ := hq.2 y d hz e
    refine ⟨fun m => p (Finset.mem_biUnion.2 ⟨y, List.mem_toFinset.2 (List.mem_append_right _ (by simp)), m⟩), fun u hu => ?_⟩
    by_cases m : u ∈ Λ.also y
    · simp [(ok.side y u m).1.1]
    · exact r u (old u hu m)⟩
  by_cases e : x = z
  · subst e; rw [update_self] at a; cases a; exact ok.steady _ _ x _ ready known quiet' b
  · rw [update_of_ne e] at a
    have k : T₁ x ≠ none := by simp [a]
    exact (nw₁ ⟨x, w, a, ok.steady _ _ x w ready (fun y hy => ready x k y (List.mem_append_left _ hy)) (quiet'.names k) b⟩).elim

namespace Game
variable {Γ : Game V D} (E : Env G RG) {ε γ : ℝ} {k c : ℕ}
/-- Code that draws nothing can be read from the last table of the game. -/
theorem look_own (self : ∀ z, z ∈ Γ.cell z) {p : Prog Z V α} (hp : NoDraw p) (u : (Γ.env ν E).σ) :
    ∀ r ∈ (lawWith (Γ.env ν E).answer (own p) u).support, Grows u.2.1 r.2.2.1 ∧ look r.2.2.1 p = some r.1 := by
  induction p generalizing u with
  | ret a => intro r hr; rw [mem_lawWith_pure.1 hr]; exact ⟨.refl _, rfl⟩
  | draw l k ih => exact hp.elim
  | ask z k ih =>
    intro r hr
    obtain ⟨x, hx, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
    obtain ⟨a, b, -⟩ := mem_env_inr E (self z) hx
    obtain ⟨g, l⟩ := ih x.1 (hp x.1) x.2 r hr
    exact ⟨(mem_reveal a).1.trans g, Option.bind_eq_some_iff.2 ⟨x.1, g z _ b, l⟩⟩
/-- A player, then a check that draws nothing. An event that no table without a win or a clash allows is rare. -/
theorem Ok.check (ok : Γ.Ok ν ε γ k c) (hε : 0 ≤ ε) (hγ : 0 ≤ γ) (B : World RG V β) (f : β → Prog Z V α) (A : β → α → Prop)
    (hf : ∀ x, NoDraw (f x)) {q : ℕ} (hq : Law.Calls Sum.isRight (B >>= fun x => own (f x) >>= fun a => pure (A x a)) q)
    (h : ∀ x a T, Γ.Ready T → ¬ Γ.Clash T → ¬ Γ.Won T → look T (f x) = some a → ¬ A x a) :
    (rom E ν).Pr (B >>= fun x => own (f x) >>= fun a => pure (A x a)) ≤ bound ε γ k c q := by
  obtain ⟨same, rare⟩ := lucky G Z D Prop RG V Γ ν E (B >>= fun x => own (f x) >>= fun a => pure (A x a))
  refine le_trans ?_ (rare ε γ k c q ok hε hγ hq)
  rw [Env.Pr, ← same, ← mean_ind_true, mean_map, chance_eq]
  refine ENNReal.toReal_mono (mean_ind_ne_top _ _) (mean_ind_mono _ fun r hr a => ?_)
  obtain ⟨u, hu, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  obtain ⟨e, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hu
  obtain ⟨i, keep⟩ := lawWith_inv (Inv := fun u : (Γ.env ν E).σ => ∃ i, Keeps Γ c i u.2.1 u.2.2)
    (fun x u ⟨i, h⟩ r hr => ⟨_, ok.keeps E x u i h r hr⟩) _ ⟨0, fun _ h => (h rfl).elim, by
      rintro (w | ⟨z, _, _, _, a, _⟩); exacts [ok.start w, a.ne_none rfl], by simp [Links.tied]⟩ y hy
  obtain ⟨x, -, hy⟩ := mem_lawWith_seq.1 hy
  obtain ⟨w, hw, hy⟩ := mem_lawWith_seq.1 hy
  cases mem_lawWith_pure.1 hy
  by_contra m
  exact h _ _ _ keep.ready (fun b => m (keep.mark (.inr b))) (fun b => m (keep.mark (.inl b)))
    (look_own E ok.self (hf _) _ w hw).2 a
end Game
end Vrf.Rounds
