import Vrf.Core.Witness.Groups
/-! # The committee: keys, votes and uniqueness -/
noncomputable section
namespace Vrf.Core.Table
open Classical Common Function Pins Common.Hop Quantum Vrf.Core.Proof
open scoped ENNReal
variable {n N : ℕ} {K C Y : Type} [Fintype K] [Nonempty K] [Fintype C] [Nonempty C] [Fintype Y] [Nonempty Y]
variable [AddCommGroup Y] {may : List (committee n N K C Y).Act → Fin n → Prop} {h : Fin N × K → C} {h' : Outs N K C Y}
omit [Fintype Y] [Nonempty Y] in
theorem total_some {v : Fin n → Option Y} {f : Fin n → Y} (e : ∀ i, v i = some (f i)) : total v = some (∑ i, f i) := by simp [total, e]
theorem sum_verify (k x p) : Holds (join h h') (fun v => ((∀ i, h (x, p i) = k i x) → v ≠ none) ∧
    (v ≠ none → (∀ i, h (x, p i) = k i x) ∧ v = some (∑ i, h' ((k i, x), p i)))) ((committee n N K C Y).verify k x p) :=
  (Holds.eachAt fun i => verify_at (k i) x (p i)).map fun v hv => by
    by_cases e : ∀ i, h (x, p i) = k i x
    · rw [total_some fun i => (hv i).trans (if_pos (e i))]; exact ⟨fun _ => by simp, fun _ => ⟨e, rfl⟩⟩
    · obtain ⟨i, u⟩ := not_forall.1 e
      have : total v = none := if_neg fun a => by have := a i; rw [hv i, if_neg u] at this; cases this
      exact ⟨fun a => absurd a e, fun a => absurd this a⟩
theorem sum_eval (s k x) : Holds (join h h') (· = some (∑ i, h' ((k i, x), (s.st i).2 x))) ((rules n N K C Y may).truth s k x) :=
  (Holds.eachAt fun i => eval_at (k i) (s.st i).2 x).map fun _ hv => total_some hv
/-- All members hold the public key, whose parts fit their seeds. -/
def Dealt (h : Fin N × K → C) (s : (Threshold.system (rules n N K C Y may)).State) : Prop :=
  s.2.1.world = s.1 ∧ ∀ i, (s.2.1.st i).1 = s.1 ∧ ∀ x, h (x, (s.2.1.st i).2 x) = s.1 i x
omit [Fintype C] [Nonempty C] [Fintype Y] [Nonempty Y] in
theorem Dealt.held {s : (Threshold.system (rules n N K C Y may)).State} (u : Dealt h s) {k} (e : s.2.1.Held k) : k = s.1 :=
  let ⟨i, _, e⟩ := e; (Option.some.inj e).symm.trans (u.2 i).1
theorem members_at {α : Type} {win : (Threshold.system (rules n N K C Y may)).Goal α} (A)
    (H : ∀ a s, Dealt h s → Holds (join h h') Not (win a s)) :
    Holds (join h h') Not (((Threshold.system (rules n N K C Y may)).game win).run A ()) := by
  have a : Holds (join h h') (fun y => ∀ i, (y.1 i).1 = y.2 ∧ ∀ x, h (x, (y.1 i).2 x) = y.2 i x) (committee n N K C Y).setup :=
    (Holds.each fun _ => keygen_at).map fun k u i => ⟨rfl, u i⟩
  have b : Holds (join h h') (fun y => Dealt (may := may) h (y.1, y.2, [])) (Threshold.system (rules n N K C Y may)).start :=
    a.map fun _ u => ⟨rfl, u⟩
  refine Holds.bind (P := fun y => Dealt h y.2) (b.map fun _ u => u)
    fun y hy => (Holds.serve (I := Dealt h) (fun x s hs => ?_) _ hy).bind fun r u => H _ _ u
  rcases x with x | e | (⟨i, m⟩ | m | ⟨i, x⟩ | i) | p
  · exact (Holds.any _).map fun _ _ => hs
  · exact (Holds.any _).map fun _ _ => hs
  · exact .pure ⟨hs.1, by simpa using hs.2⟩
  · exact .pure hs
  · exact .pure ⟨hs.1, by simpa using hs.2⟩
  · refine Holds.map (P := fun r => r.2.st = s.2.1.st ∧ r.2.world = s.2.1.world) (.pure ?_) fun r u => ⟨u.2.trans hs.1, u.1 ▸ hs.2⟩
    split <;> exact ⟨rfl, rfl⟩
  · exact p.elim
theorem sound : Sound n N K C Y may := by
  refine ⟨fun due A => eq_zero fun h h' => members_at A fun a s u => .pure fun w => (nomatch w.2.2),
    fun A => eq_zero fun h h' => members_at A fun a s u => .pure fun ⟨k, k', e, e', ne⟩ => ne ((u.held e).trans (u.held e').symm),
    fun due A => eq_zero fun h h' => members_at A fun a s u => ?_,
    fun A => le_clash fun h h' ap => members_at A fun a s u => ?_,
    fun A => le_clash fun h h' ap => members_at A fun a s u => (sum_verify _ _ _).bind fun v hv => (sum_eval _ _ _).bind fun y hy => .pure fun w => ?_,
    fun A => le_clash fun h h' ap => members_at A fun a s u => (sum_verify _ _ _).bind fun v hv => (sum_verify _ _ _).bind fun y hy => .pure fun w => ?_,
    fun A => le_clash fun h h' ap => (Holds.any _).bind fun l _ => .anyOf fun c => (sum_verify _ _ _).bind fun v hv => ?_,
    fun A => le_clash fun h h' ap => (Holds.any _).bind fun c _ => (sum_verify _ _ _).bind fun v hv => (sum_verify _ _ _).bind fun y hy => .pure fun w => ?_⟩
  · exact ((verify_at _ _ _).map (P' := (· = true)) fun v hv => by rw [hv, if_pos ((u.2 _).1 ▸ (u.2 _).2 _)]; rfl).bind
      fun ok e => .pure fun w => w.2.2 e
  · obtain ⟨k, x, v⟩ := a
    refine (Holds.eachAt (P := fun i b => b = true → ∀ p, v i = some p → h (x, p) = k i x) fun i => ?_).bind fun ok hok => ?_
    · dsimp only
      cases v i with
      | none => refine .pure ?_; exact fun _ _ e => nomatch e
      | some p =>
        refine (verify_at (k i) x p).map fun z hz => ?_
        intro a p' e; cases e; by_contra ne; rw [hz, if_neg ne] at a; cases a
    by_cases all : ∀ i, (v i).isSome
    · refine Holds.bind (P := fun z => (∀ i, ok i) → z = some (∑ i, h' ((k i, x), (v i).get (all i))))
        (Holds.bind (.pure (P := (· = some fun i => (v i).get (all i))) (dif_pos all)) fun p hp => ?_) fun z hz =>
        (sum_eval _ _ _).bind fun y hy => .pure fun w => ?_
      · subst hp; exact (sum_verify _ _ _).mono fun z hz o => (hz.2 (hz.1 fun i => hok i (o i) _ (Option.some_get _).symm)).2
      · obtain rfl := u.held w.1
        have e i : (v i).get (all i) = (s.2.1.st i).2 x := ap _ _ _ ((hok i (w.2.1 i) _ (Option.some_get _).symm).trans ((u.2 i).2 x).symm)
        have := hz w.2.1
        simp only [e] at this
        exact w.2.2.2.elim (fun z => by rw [z] at this; cases this) fun ne => ne (this.trans hy.symm)
    · exact (Holds.any _).bind fun z _ => (Holds.any _).bind fun y _ => .pure fun w => all fun i =>
        Option.isSome_iff_ne_none.2 (Set.eq_univ_iff_forall.1 w.2.2.1 i)
  · obtain ⟨k, x, p⟩ := a
    obtain rfl := u.held w.1
    refine w.2.2 (((hv.2 w.2.1).2.trans ?_).trans hy.symm)
    rw [show p = fun i => (s.2.1.st i).2 x from funext fun i => ap _ _ _ (((hv.2 w.2.1).1 i).trans ((u.2 i).2 x).symm)]
  · exact w.2.2.2 (by rw [(hv.2 w.2.1).2, (hy.2 w.2.2.1).2, funext fun i => ap _ _ _ (((hv.2 w.2.1).1 i).trans ((hy.2 w.2.2.1).1 i).symm)])
  · by_cases e : v = none
    · exact (Holds.any _).bind fun t _ => .pure fun w => w.1 e
    · exact ((Holds.eachAt fun i => truth_at ap ((hv.2 e).1 i)).map (P' := (· = v)) fun t ht => (total_some ht).trans (hv.2 e).2.symm).bind
        fun t ht => .pure fun w => w.2 ht.symm
  · exact w.2.2 (by rw [(hv.2 w.1).2, (hy.2 w.2.1).2, funext fun i => ap _ _ _ (((hv.2 w.1).1 i).trans ((hy.2 w.2.1).1 i).symm)])
end Vrf.Core.Table
