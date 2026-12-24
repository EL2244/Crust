import Vrf.Math.Rounds.Proof.Single
/-! # A chain of digests -/
noncomputable section
namespace Vrf.Rounds.Chain
open Classical Common Nizk Function
variable {S M C Y D : Type} (X : Chain S M C Y D) {T T' : Table fun _ : S ⊕ D × M => Y}

def links : Links (fun _ : S ⊕ D × M => Y) D where
  head _ y := some (X.digest y)
  names | .inl _ => ∅ | .inr x => {x.1}
/-- The table leads from the statement s along the transcript t to the digest d. -/
inductive Leads (T : Table fun _ : S ⊕ D × M => Y) (s : S) : D → List (M × C) → Prop
  | start {d} : X.links.pre T d = some (.inl s) → Leads T s d []
  | step {d d' m y c t} : X.links.pre T d = some (.inr (d', m)) → T (.inr (d', m)) = some y → X.pick y = some c →
      Leads T s d' t → Leads T s d ((m, c) :: t)
def luck : Luck (fun _ : S ⊕ D × M => Y) D where
  toLinks := X.links
  also _ := []
  lucky T | .inl _, _ => False | .inr x, y => ∃ s t, X.Leads T s x.1 t ∧ X.doomed s t ∧ ∃ c ∈ X.pick y, ¬ X.doomed s ((x.2, c) :: t)
variable {X}
theorem Leads.unique {s s' d t t'} (a : X.Leads T s d t) (b : X.Leads T s' d t') : s = s' ∧ t = t' := by
  induction a generalizing t' with
  | start h => cases b with
    | start h' => rw [h] at h'; cases h'; exact ⟨rfl, rfl⟩
    | step h' => rw [h] at h'; cases h'
  | step h hy hc _ ih => cases b with
    | start h' => rw [h] at h'; cases h'
    | step h' hy' hc' b =>
      rw [h] at h'; cases h'; rw [hy] at hy'; cases hy'; rw [hc] at hc'; cases hc'
      exact ⟨(ih b).1, by rw [(ih b).2]⟩
theorem Leads.back {s d t} (a : X.Leads T' s d t) (q : X.links.Quiet {d} T T') : X.Leads T s d t := by
  induction a with
  | start h => exact .start ((q.pre (by simp)).symm.trans h)
  | step h hy hc _ ih =>
    rw [q.pre (by simp)] at h
    have k := (Links.has_pre h).ne_none
    obtain ⟨w, hw⟩ := Option.ne_none_iff_exists'.1 k
    rw [q.1 _ w hw] at hy; cases hy
    exact .step h hw hc (ih (q.names k))
theorem ok {ν : PMF Y} {ε γ : ℝ} (hε : 0 ≤ ε) (hγ : ∀ d, chance ν (X.digest · = d) ≤ γ)
    (h : ∀ s t m, X.doomed s t → chance ν (fun y => ∃ c ∈ X.pick y, ¬ X.doomed s ((m, c) :: t)) ≤ ε) :
    X.luck.Ok (fun _ => ν) ε γ 1 where
  spread _ d := by simpa [luck, links] using hγ d
  few | .inl _ => by simp [luck, links] | .inr _ => by simp [luck, links]
  side _ _ h := by cases h
  steady | _, _, .inl _, _, _, _, _, h => h | _, _, .inr _, _, _, _, q, ⟨s, t, a, b⟩ => ⟨s, t, a.back q, b⟩
  rare T z _ _ _ _ _ := by
    by_cases c : ∃ y, X.luck.lucky T z y
    · obtain ⟨y, hy⟩ := c
      rcases z with s | x
      · cases hy
      obtain ⟨s, t, a, b, -⟩ := hy
      refine chance_le_of_mean hε (le_trans (mean_ind_mono _ fun y _ ⟨s', t', a', _, e⟩ => ?_) (mean_le_of_chance (h s t x.2 b)))
      obtain ⟨rfl, rfl⟩ := a.unique a'; exact e
    · exact chance_le_of_mean hε (mean_le _ fun y _ => (ind_neg fun l => c ⟨y, l⟩).le.trans zero_le)
theorem walk_doomed (nc : ¬ X.links.Clash T) (nw : ¬ X.luck.game.Won T) {s d t l t'} (a : X.Leads T s d t) (b : X.doomed s t)
    (h : look T (X.walk d t l) = some (some t')) : X.doomed s t' := by
  induction l generalizing d t with
  | nil => cases h; exact b
  | cons m l ih =>
    obtain ⟨y, hy, h⟩ := Option.bind_eq_some_iff.1 h
    rcases hc : X.pick y with _ | c
    · simp [Prog.bind, hc] at h
    simp only [Prog.bind, hc, Option.elim] at h
    refine ih (.step (Links.pre_eq nc ⟨y, hy, rfl⟩) hy hc a) ?_ h
    by_contra n; exact nw ⟨_, y, hy, s, t, a, b, c, hc, n⟩
theorem walk_plain (d t l) : NoDraw (X.walk d t l) ∧ Law.Calls (fun _ => true) (X.walk d t l) l.length := by
  induction l generalizing d t with
  | nil => exact ⟨trivial, trivial⟩
  | cons m l ih =>
    refine ⟨fun y => ?_, by simp, fun y => ?_⟩ <;> rcases hc : X.pick y with _ | c <;> simp only [Prog.bind, hc, Option.elim]
    exacts [trivial, (ih _ _).1, trivial, (ih _ _).2]
end Chain
open Classical Common Nizk
theorem calls_bind_leaves {Q α β : Type} {R : Q → Type} {o : Q → Bool} {p : Prog Q R α} {f : α → Prog Q R β} {A : α → Prop}
    {a b : ℕ} (hp : Law.Calls o p a) (hl : Leaves A p) (hf : ∀ x, A x → Law.Calls o (f x) b) : Law.Calls o (p >>= f) (a + b) := by
  induction p generalizing a with
  | ret x => exact Law.calls_mono (hf x hl) (by omega)
  | draw l k ih => exact fun y hy => ih y (hp y hy) (hl y)
  | ask x k ih =>
    have := hp.1
    exact ⟨by omega, fun r => Law.calls_mono (ih r (hp.2 r) (hl r)) (by omega)⟩
theorem chained : Chained := by
  intro G S M C Y D RG X ν E B ε γ q n hε hγ sp st hB hl
  refine (single _ _ _ X.luck _ ε γ 1 hε (Chain.ok hε sp st)).check E hε hγ B
    (fun x => call (Sum.inl x.1) >>= fun y => X.walk (X.digest y) [] x.2) (fun x t => X.doomed x.1 [] ∧ ∃ t' ∈ t, ¬ X.doomed x.1 t')
    (fun x y => (Chain.walk_plain _ _ _).1) (calls_bind_leaves (b := n + 1) hB hl fun x hx => ?_) ?_
  · refine Law.calls_map.2 (calls_own ⟨by simp, fun y => Law.calls_mono (Chain.walk_plain _ _ _).2 (by simpa using hx)⟩)
  · rintro x _ T - nc nw h ⟨b, t, rfl, n⟩
    obtain ⟨y, hy, h⟩ := Option.bind_eq_some_iff.1 h
    exact n (Chain.walk_doomed nc nw (.start (Links.pre_eq nc ⟨y, hy, rfl⟩)) b h)
end Vrf.Rounds
