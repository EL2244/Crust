import Vrf.Transparency.Proof.Hidden.Desk
/-! # Hidden entries, labels and shares when all counted entries are random -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Vrf.Transparency.Anchored
open Classical Common Vrf.Nizk Vrf.Core Vrf.Early Alternating Function
open scoped ENNReal
variable {X Key S F Sh C Sd Z P K α β ρ : Type} [Field F] [Fintype F] [AddCommGroup Sh] {V : Z → Type} {N : ℕ}
variable {ω : Type} (c : Cipher Key F Sh) (dig : Placed S F C → F) (le : F → F → Bool)
  (cutA : List (AnchorRow F) → List (List (AnchorRow F))) (cut : List (CarryRow F Sh) → List (List (CarryRow F Sh)))
  (first : ℕ) (hidden : X → Prop) [Inhabited C]

/-- A random sealing, by calls to the back. -/
def rnd (k : Key) (p : Pk S F) (y : F) : Server X Key S F Sh C P Sd V N (Key × (Fin 5 → F) × (Fin 4 → F)) := do
  let h : Fin 4 → F ← back' (pt (p, y)); let h₀ ← hashOf (.entry p y); let v ← sample (unif (Fin 4 → F)); pure (k, Fin.cons h₀ h, v)
def inline (k : Key) : (x : Mid X S F Sh C P Sd Z N) → Server X Key S F Sh C P Sd V N (Mid.Ans X Key S F Sh C P Sd V N x)
  | .inl q => call (Sum.inl q)
  | .inr (j, late, hid, p, y) => if late ∧ hid then rnd k p y else call (Sum.inr (j, late, hid, p, y))
/-- Calls that ask for points. -/
def asks : Mid X S F Sh C P Sd Z N → Option (Pk S F × F) | .inl (pt z) => some z | .inl _ => none | .inr x => some x.2.2.2
/-- What the last step needs of the host below the server. -/
structure Nice (hidden : X → Prop) (k : Key) (H : Host (Mid.Ans X Key S F Sh C P Sd V N) ω) (seen : ω → List (Pk S F × F)) : Prop where
  lab : ∀ j a u, once hidden a → H (.inl (.label j true a)) u = (unif F).map (·, u)
  new : ∀ j p y u, (p, y) ∉ seen u → H (.inr (j, true, true, p, y)) u = lawWith H (rnd k p y) u
  grow : ∀ x u, ∀ r ∈ (H x u).support, seen r.2 = (asks x).toList ++ seen u
  calm : ∀ x y s (ψ : Mid.Ans X Key S F Sh C P Sd V N y → ω → ℝ≥0∞),
    mean (H (.inl (.pass (.inl (.inr (.name x))))) s) (fun r => mean (H y r.2) fun r' => ψ r'.1 r'.2) =
    mean (H y s) fun r' => mean (H (.inl (.pass (.inl (.inr (.name x))))) r'.2) fun r => ψ r'.1 r.2
variable {k : Key} {H : Host (Mid.Ans X Key S F Sh C P Sd V N) ω} {seen : ω → List (Pk S F × F)}

/-- The item with the shown values `v` and the pointer `a`. -/
def item (p : Pub S F) (y : F) (z : Link F) (kind : Kind) (com : C) (e : ℕ) (r : Key × (Fin 5 → F) × (Fin 4 → F)) (a : F) :
    Item F C × Opening Key C :=
  (⟨y, ⟨r.2.2 0, r.2.2 1, r.2.2 2, kind, com, e⟩, r.2.1,
    (a, z.2.1, if kind = .carried then z.2.2 else dig (pk p, y, ⟨r.2.2 0, r.2.2 1, r.2.2 2, kind, com, e⟩)), z⟩, ⟨r.1, kind, com, e⟩)
theorem mean_inline {j : Fin N} (hj : first ≤ j) {x} (hx : hidden x) (p : Pub S F) (y z kind com e u) (ψ : _ → ℝ≥0∞) :
    mean (lawWith H ((place dig first hidden j p x y z kind com e).via (inline k)) u) ψ =
    mean (lawWith H (rnd k (pk p) y) u) fun r => mean (unif F) fun a => ψ (item dig p y z kind com e r.1 a, r.2) := by
  simp only [place, via_bind, via_call, via_pure, inline, hj, hx, decide_true, and_self, if_true, rnd, mean_lawWith_seq,
    mean_lawWith_sample, mean_lawWith_pure]
  refine mean_congr _ fun h _ => mean_congr _ fun h₀ _ => ?_
  rw [← mean_unif_equiv (Equiv.addRight ![0, -z.2.1, -z.2.2, 0]), unif_again 3]
  simp [item]
variable {hidden} (nice : Nice hidden k H seen)
include nice
theorem mean_place {j : Fin N} (hj : first ≤ j) {x} (hx : hidden x) (p : Pub S F) {y u} (n : (pk p, y) ∉ seen u) (z kind com e) (ψ : _ → ℝ≥0∞) :
    mean (lawWith H (place dig first hidden j p x y z kind com e) u) ψ =
    mean (lawWith H (rnd k (pk p) y) u) fun r => mean (unif F) fun a => ψ (item dig p y z kind com e r.1 a, r.2) := by
  rw [← mean_inline dig first hidden hj hx]
  unfold place; rw [decide_eq_true hj, decide_eq_true hx]
  simp only [via_bind, via_call, via_pure, inline, and_self, if_true, mean_lawWith_seq, lawWith_call, nice.new _ _ _ _ n]
theorem seen_le {p : Server X Key S F Sh C P Sd V N α} {n} (hp : Law.Calls (fun x => (asks x).isSome) p n) (u) :
    ∀ r ∈ (lawWith H p u).support, (seen r.2).length ≤ (seen u).length + n := by
  induction p generalizing n u with
  | ret a => intro r hr; rw [mem_lawWith_pure.1 hr]; simp
  | draw l k ih => intro r hr; simp only [lawWith, PMF.mem_support_bind_iff] at hr; obtain ⟨b, hb, hr⟩ := hr; exact ih b (hp b hb) u r hr
  | ask x k ih =>
    intro r hr; simp only [lawWith, PMF.mem_support_bind_iff] at hr; obtain ⟨b, hb, hr⟩ := hr
    have := ih b.1 (hp.2 _) _ r hr
    have e := hp.1
    rw [nice.grow x u b hb] at this
    cases h : asks x <;> simp [h] at this e <;> omega
theorem seen_rnd (p y u) : ∀ r ∈ (lawWith H (rnd k p y) u).support, seen r.2 = (p, y) :: seen u := by
  intro r hr
  simp only [rnd, hashOf, back', mem_lawWith_seq, mem_lawWith_map, mem_lawWith_sample, mem_lawWith_pure, lawWith_call] at hr
  obtain ⟨a, ha, _, ⟨b, hb, rfl⟩, d, ⟨-, hd⟩, rfl⟩ := hr
  have e₁ := nice.grow (.inl (.pass (.inl (.inr (.entry p y))))) _ b hb
  have e₂ := nice.grow (.inl (pt (p, y))) _ a ha
  simp only [hd]; exact e₁.trans e₂
omit nice in
theorem hit_le (p : Pk S F) (l : List (Pk S F × F)) : mean (unif F) (fun y => ind ((p, y) ∈ l)) ≤ l.length / Fintype.card F := by
  refine (mean_ind_mono _ fun y _ h => ?_).trans (mean_unif_set {y | y ∈ l.map (·.2)} l.length ?_)
  · exact List.mem_map.2 ⟨_, h, rfl⟩
  · simpa using (Set.encard_coe_eq_coe_finsetCard (l.map (·.2)).toFinset).le.trans
      (Nat.cast_le.2 ((List.toFinset_card_le _).trans (List.length_map _).le))

/-- Slots that the attacker cannot tell apart. -/
def Like (hidden : X → Prop) (s s' : Slot X Key S F C) : Prop := (hidden s.x ↔ hidden s'.x) ∧ s.last.1 = s'.last.1 ∧ (¬ hidden s.x → s = s')
theorem labels_like {j : Fin N} (hj : first ≤ j) (p : Pk S F) {l l' : List (Slot X Key S F C)} (h : List.Forall₂ (Like hidden) l l') : ∀ u,
    Coupled (fun r r' => r = r' ∧ seen r.2 = seen u ∧ List.Forall₂ (fun s y => hidden s.x → (p, y) ∉ seen u) l r.1) 1
      (l.length * ((seen u).length / Fintype.card F)) (lawWith H (labels first j l) u) (lawWith H (labels first j l') u) := by
  induction h with
  | nil => exact fun u => (Coupled.pure ⟨rfl, rfl, .nil⟩).mono (fun _ _ => id) le_rfl zero_le
  | @cons s s' l l' d _ ih =>
    intro u
    unfold labels at ih ⊢; rw [decide_eq_true hj] at ih ⊢
    simp only [List.mapM_cons, lawWith_seq, back', lawWith_call] at ih ⊢
    have one : Coupled (fun r r' => r = r' ∧ seen r.2 = seen u ∧ (hidden s.x → (p, r.1) ∉ seen u)) 1 ((seen u).length / Fintype.card F)
        (H (.inl (.label j true (.name s.x))) u) (H (.inl (.label j true (.name s'.x))) u) := by
      by_cases e : hidden s.x
      · rw [nice.lab _ (.name _) _ e, nice.lab _ (.name _) _ (d.1.1 e)]
        refine .map fun G G' h1 hG => ?_
        rw [one_mul]
        exact (mean_le_add_bad _ h1 fun y _ n => hG y y ⟨rfl, rfl, fun _ => n⟩).trans (add_le_add_right (hit_le p _) _)
      · cases d.2.2 e
        exact (coupled_self _ fun r hr => ⟨rfl, nice.grow _ _ r hr, fun h => (e h).elim⟩).mono (fun _ _ => id) le_rfl zero_le
    refine (one.bind (k₂ := 1) (ε₂ := l.length * ((seen u).length / Fintype.card F) + 0) ?_).mono (fun _ _ => id) (by simp)
      (by simp [add_mul, add_comm])
    rintro r _ ⟨rfl, e, n⟩
    refine ((e ▸ ih r.2).bind (k₂ := 1) ?_).mono (fun _ _ => id) (by simp) le_rfl
    rintro a _ ⟨rfl, e', n'⟩
    exact .pure ⟨rfl, e', .cons n n'⟩

/-- New anchors that the attacker cannot tell apart, where `π` gives the hidden pointers. -/
def Out (hidden : X → Prop) (π : X → F) (a a' : Slot X Key S F C × Item F C × Opening Key C) : Prop :=
  Like hidden a.1 a'.1 ∧ a.2.1.y = a'.2.1.y ∧ a.2.1.entry = a'.2.1.entry ∧ a.2.1.h = a'.2.1.h ∧ a.2.1.takes = a.1.last ∧
  a'.2.1.takes = a'.1.last ∧ a.2.1.entry.kind = .carried ∧ (hidden a.1.x → a.2.1.gives.1 = π a.1.x) ∧ (¬ hidden a.1.x → a = a')
theorem anchors_like {j : Fin N} (hj : first ≤ j) (p : Pub S F) (e : ℕ) (D : List X) {l l' : List (Slot X Key S F C × F)}
    (h : List.Forall₂ (fun s s' => Like hidden s.1 s'.1 ∧ s.2 = s'.2) l l') (d : (l.map (·.1.x)).Nodup) (d' : (l.map (·.2)).Nodup) :
    ∀ u (ψ ψ' : _ → ℝ≥0∞), (∀ s ∈ l, hidden s.1.x → s.1.x ∈ D ∧ (pk p, s.2) ∉ seen u) →
    (∀ (r : (X → F) → _) r' u, (∀ π, List.Forall₂ (Out hidden π) (r π) r' ∧ (r π).map (·.1) = l.map (·.1)) →
      mean (scatter F D) (fun π => ψ (r π, u)) ≤ ψ' (r', u)) →
    mean (lawWith H (anchors dig first hidden j p e l) u) ψ ≤ mean (lawWith H ((anchors dig first hidden j p e l').via (inline k)) u) ψ' := by
  induction h with
  | nil => intro u ψ ψ' _ hψ; simpa [anchors] using hψ (fun _ => []) [] u fun _ => ⟨.nil, rfl⟩
  | @cons s s' l l' a _ ih =>
    intro u ψ ψ' hl hψ
    simp only [List.map_cons, List.nodup_cons] at d d'
    simp only [anchors, List.mapM_cons, via_bind, via_map, via_pure, mean_lawWith_seq, mean_lawWith_map, mean_lawWith_pure] at ih ⊢
    have far (u') (e : seen u' = (pk p, s.2) :: seen u) : ∀ s' ∈ l, hidden s'.1.x → s'.1.x ∈ D ∧ (pk p, s'.2) ∉ seen u' := fun s' hs h => by
      have := hl s' (List.mem_cons_of_mem _ hs) h
      refine ⟨this.1, ?_⟩
      simp only [e, List.mem_cons, this.2, or_false, Prod.mk.injEq, true_and]
      exact fun e => d'.1 (List.mem_map.2 ⟨s', hs, e⟩)
    by_cases hx : hidden s.1.x
    · have := hl s List.mem_cons_self hx
      rw [mean_place dig first nice hj hx p this.2, mean_inline dig first hidden hj (a.1.1.1 hx), ← a.2]
      refine mean_mono _ fun r hr => ?_
      dsimp only; rw [mean_comm, mean_comm (unif F)]
      refine ih d.2 d'.2 r.2 _ _ (far _ (seen_rnd nice _ _ _ r hr)) fun f r' u hf => ?_
      rw [spread_swap this.1]
      refine mean_le _ fun v _ => le_mean _ fun v' _ => hψ (fun π => (s.1, item dig p s.2 s.1.last .carried default e r.1 (π s.1.x)) ::
        f (update π s.1.x v)) _ u fun π => ⟨.cons ⟨a.1, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl, fun n => (n hx).elim⟩ ?_, by simp [(hf _).2]⟩
      refine List.forall₂_of_mem (hf (update π s.1.x v)).1 fun x hx' x' o => ?_
      have : x.1.x ≠ s.1.x := fun e => d.1 (by
        have := List.mem_map_of_mem (f := (·.1)) hx'
        rw [(hf _).2] at this
        obtain ⟨w, hw, e'⟩ := List.mem_map.1 this
        exact List.mem_map.2 ⟨w, hw, e' ▸ e⟩)
      unfold Out at o ⊢; rwa [update_of_ne this] at o
    · obtain ⟨s₁, y⟩ := s; obtain ⟨s₁', y'⟩ := s'
      cases a.1.2.2 hx; cases a.2
      simp only [place, via_bind, via_call, via_pure, inline, hx, decide_false, Bool.false_eq_true, and_false, if_false, mean_lawWith_seq,
        lawWith_call, mean_lawWith_pure]
      refine mean_mono _ fun r hr => ih d.2 d'.2 r.2 _ _ (far _ (nice.grow (.inr (j, _, _, pk p, y)) u r hr)) fun f r' u hf => ?_
      exact hψ (fun π => _ :: f π) _ u fun π => ⟨.cons ⟨a.1, rfl, rfl, rfl, rfl, rfl, rfl, fun h => (hx h).elim, fun _ => rfl⟩ (hf π).1,
        by simp [(hf _).2]⟩
end Vrf.Transparency.Anchored
