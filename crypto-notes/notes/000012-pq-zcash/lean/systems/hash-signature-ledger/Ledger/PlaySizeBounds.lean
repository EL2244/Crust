import Ledger.BadEventBound
/-! The premises Bounded and Counted hold with the written size of a play. -/
namespace Hide
variable {τ : Type} [DecidableEq τ] {N Q : Nat}
mutual
def Tm.sz : Tm τ → Nat | .w _ => 0 | .atom _ => 3 | .h _ a => Tm.szs a + 3
def Tm.szs : List (Tm τ) → Nat | [] => 0 | x :: a => x.sz + Tm.szs a + 1
end
def Small : Play τ → Nat → Prop
  | .ret _, _ => True
  | .ask _ a k, c => a.length + 2 ≤ c ∧ ∀ v, Small (k v) (c - (a.length + 2))
  | .shw x k, c | .dec x k, c => x.sz + 1 ≤ c ∧ ∀ v, Small (k v) (c - (x.sz + 1))
  | .test x y k, c => x.sz + y.sz + 2 ≤ c ∧ ∀ v, Small (k v) (c - (x.sz + y.sz + 2))
def St.μ (σ : St τ) : Nat := σ.seen.card + σ.sec.length + σ.rep + σ.tab.length + σ.next
def BC (N Q : Nat) (p : O τ) : Prop := ∀ T, Bounded N Q Q p T ∧ Counted N Q p T
theorem bc_H {g c} {k : Nat → O τ} (h : ∀ v, BC N Q (k v)) : BC N Q (LeakSimulator.H g c k) := by
  unfold LeakSimulator.H; split
  · exact h _
  · intro T; simp only [Bounded, Counted]; cases T c
    · exact ⟨fun v _ => (h v _).1, fun v _ => (h v _).2⟩
    · exact h _ T
theorem bc_note {σ : St τ} {k} (m : σ.μ ≤ Q) (h : BC N Q k) : BC N Q (σ.note k) := fun T =>
  ⟨⟨by unfold St.μ at m; omega, by unfold St.μ at m; omega, (h T).1⟩, (h T).2⟩
theorem bc_flag {σ : St τ} {k b} (m : σ.μ ≤ Q) (h : BC N Q k) : BC N Q (σ.flag b k) := fun T =>
  ⟨(h T).1, by unfold St.μ at m; omega, (h T).2⟩
omit [DecidableEq τ] in
theorem μ_see (σ : St τ) (l) : (σ.see l).μ ≤ σ.μ + l.length := by
  have := Finset.card_union_le σ.seen l.toFinset; have := List.toFinset_card_le l
  simp only [St.μ, St.see]; omega
omit [DecidableEq τ] in
theorem μ_put (σ : St τ) (i v) : (σ.put i v).μ ≤ σ.μ + 1 := by
  have := Finset.card_insert_le v σ.seen; have := List.length_erase_le (a := i) (l := σ.sec)
  simp only [St.μ, St.put, List.length_map]; omega
theorem bc_look {σ : St τ} {p k} (m : σ.μ + 2 ≤ Q) (h : ∀ v σ', σ'.μ ≤ σ.μ + 2 → BC N Q (k v σ')) : BC N Q (σ.look p k) :=
  bc_H fun v => by
    have : (σ.got p v).μ ≤ σ.μ + 2 := by
      have := Finset.card_insert_le v σ.seen; simp only [St.μ, St.got]; split <;> omega
    exact bc_flag (by omega) (h v _ this)
theorem bc_node {σ : St τ} {c : K τ Ref} {k} (m : σ.μ + c.args.length + 3 ≤ Q)
    (h : ∀ r σ', σ'.μ ≤ σ.μ + c.args.length + 3 → BC N Q (k r σ')) : BC N Q (node c σ k) := by
  have := μ_see σ (c.args.filterMap Ref.word); have := List.length_filterMap_le Ref.word c.args
  unfold node
  generalize σ.see (c.args.filterMap Ref.word) = ρ at *
  dsimp only; split
  · exact bc_look (by omega) fun v σ' g => h _ _ (by omega)
  · split
    · exact h _ _ (by omega)
    · exact h _ _ (by simp only [St.μ, List.length_cons] at *; omega)
mutual
theorem bc_ev : ∀ (x : Tm τ) {σ : St τ} {k}, σ.μ + x.sz ≤ Q → (∀ r σ', σ'.μ ≤ σ.μ + x.sz → BC N Q (k r σ')) → BC N Q (evI x σ k)
  | .w _, _, _, _, h => h _ _ le_rfl
  | .atom i, _, _, m, h => bc_node (c := .atom i) m h
  | .h t a, σ, k, m, h => by
    simp only [evI, Tm.sz] at *
    exact bc_evs a (by omega) fun rs σ' g => bc_node (c := .call t rs) (by simp only [K.args]; omega)
      fun r σ2 g2 => h _ _ (by simp only [K.args] at g2; omega)
theorem bc_evs : ∀ (a : List (Tm τ)) {σ : St τ} {k}, σ.μ + Tm.szs a ≤ Q →
    (∀ rs σ', σ'.μ + rs.length ≤ σ.μ + Tm.szs a → BC N Q (k rs σ')) → BC N Q (evIs a σ k)
  | [], _, _, _, h => h _ _ le_rfl
  | x :: a, σ, k, m, h => by
    simp only [evIs, Tm.szs] at *
    exact bc_ev x (by omega) fun r σ' g => bc_evs a (by omega) fun rs σ2 g2 => h _ _ (by simp only [List.length_cons]; omega)
end
theorem bc_settle {k : St τ → O τ} : ∀ n (σ : St τ), σ.μ ≤ Q → (∀ σ', σ'.μ ≤ σ.μ → BC N Q (k σ')) → BC N Q (settle n σ k)
  | 0, _, _, h => h _ le_rfl
  | n + 1, σ, m, h => by
    unfold settle
    cases hp : pick σ.tab with
    | none => exact h _ le_rfl
    | some x =>
      obtain ⟨p, r, l⟩ := x
      obtain ⟨l1, l2, c, e, rfl, _⟩ := pick_some _ hp
      have len : (l1 ++ l2).length + 1 = σ.tab.length := by rw [e]; simp; omega
      cases r with
      | w v => exact bc_settle n _ (by simp only [St.μ] at *; omega) fun σ' g => h _ (by simp only [St.μ] at *; omega)
      | s i =>
        refine bc_note m (bc_H fun v => bc_flag m ?_)
        have := μ_put { σ with tab := l1 ++ l2, pts := insert p σ.pts } i v
        have e : St.μ { σ with tab := l1 ++ l2, pts := insert p σ.pts } + 1 = σ.μ := by simp only [St.μ]; omega
        exact bc_settle n _ (by omega) fun σ' g => h _ (by omega)
theorem bc_play (p : Play τ) : ∀ (σ : St τ) c, Small p c → σ.μ + c ≤ Q → BC N Q (ideal p σ) := by
  have dr : ∀ (x : Tm τ) (k : Nat → Play τ), (∀ v (σ : St τ) c, Small (k v) c → σ.μ + c ≤ Q → BC N Q (ideal (k v) σ)) →
      ∀ (σ : St τ) c, Small (.dec x k) c → σ.μ + c ≤ Q → BC N Q (ideal (.dec x k) σ) := fun x k ih σ c s m => by
    rw [ideal]; have := s.1
    refine bc_ev x (by omega) fun r σ' g => ?_
    cases r with
    | w v => exact ih v _ _ (s.2 v) (by omega)
    | s i =>
      have : ∀ v, BC N Q (σ'.draw i v (ideal (k v))) := fun v => by
        have : St.μ _ ≤ σ'.μ + 1 := μ_put { σ' with drawn := v :: σ'.drawn } i v
        exact bc_flag (by omega) (bc_settle _ _ (by omega) fun σ2 g => ih v _ _ (s.2 v) (by omega))
      exact bc_note (by omega) fun T => ⟨fun v _ => (this v T).1, fun v _ => (this v T).2⟩
  induction p with
  | ret => exact fun σ c _ m => bc_note (by omega) fun _ => ⟨trivial, trivial⟩
  | ask t a k ih =>
    intro σ c s m; have := s.1; have := μ_see σ a
    exact bc_look (by omega) fun v σ' g => ih v _ _ (s.2 v) (by omega)
  | shw x k ih =>
    intro σ c s m
    have e : ideal (.shw x k) σ = ideal (.dec x k) σ := by rw [ideal, ideal]; congr 1
    rw [e]; exact dr x k ih σ c s m
  | dec x k ih => exact dr x k ih
  | test x y k ih =>
    intro σ c s m; rw [ideal]; have := s.1
    refine bc_ev x (by omega) fun r σ' g => bc_ev y (by omega) fun r' σ2 g2 => ih _ _ _ (s.2 _) ?_
    have := μ_see σ2 ([r, r'].filterMap Ref.word); have := List.length_filterMap_le Ref.word [r, r']
    simp only [List.length_cons, List.length_nil] at this; omega
theorem small_bounded (p : Play τ) (c) (s : Small p c) :
    Bounded N (c + 1) (c + 1) (ideal p .init) (fun _ => none) ∧ Counted N (c + 1) (ideal p .init) fun _ => none :=
  bc_play p _ c s (by simp [St.μ, St.init]; omega) _
end Hide
