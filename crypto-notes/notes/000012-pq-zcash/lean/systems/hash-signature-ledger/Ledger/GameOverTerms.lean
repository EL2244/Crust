import Ledger.FlaggedGame
import Ledger.LeakStateTrees
/-! Game 1 over terms: the real game until the flag; its unflagged last game is Leak with Sim off Bad -/
namespace PrunedLedger
open Hide KeyedHops Function Classical
variable {N Z : Nat} {H : Hash Nat} {b : Bool}
local notation "T0" => Tω (om H fun _ => 0)
theorem cmp1_keep {p : T1 → Prop} (h : ∀ x y k, p k → p (.neq x y k)) {u u' k} (g : p k) : p (cmp1 u u' k) := by
  unfold cmp1; split; exact h _ _ _ g; split; exacts [h _ _ _ g, g]
theorem ties1_keep {p : T1 → Prop} (h : ∀ x y k, p k → p (.neq x y k)) {x D} {k : List T → T1} (g : ∀ D, p (k D)) :
    p (ties1 x D k) := by
  unfold ties1; split
  · split
    · exact g _
    · rename_i u _ _
      have : ∀ l : List T, p (l.foldr (cmp1 u) (k (u :: D))) := fun l => by
        induction l with | nil => exact g _ | cons _ _ ih => exact cmp1_keep h ih
      exact this D
  · exact g _
def Dr1 (Z : Nat) (H : Hash Nat) (d : List Nat) (g : T1) : Prop := ∀ X, (g.named Z X).Drawn H d
theorem Dr1.neq {d} (x y k) (h : Dr1 Z H d k) : Dr1 Z H d (.neq x y k) := fun X => by
  simp only [T1.named]; split; exact h _; trivial
theorem dr_look {σ : St Tag} {p} {k : Nat → St Tag → T1}
    (h : ∀ v σ', σ'.drawn = σ.drawn → Dr1 Z H σ.drawn (k v σ')) : Dr1 Z H σ.drawn (look1 H σ p k) := by
  unfold look1; split
  · rename_i c; exact fun _ => by simpa [ans, c.1, G1.Drawn, T1.named] using c.2
  · exact h _ _ rfl
theorem dr_node {c} {σ : St Tag} {k : Ref → St Tag → T1}
    (h : ∀ r σ', σ'.drawn = σ.drawn → Dr1 Z H σ.drawn (k r σ')) : Dr1 Z H σ.drawn (node1 H c σ k) := by
  unfold node1
  cases c.plain with
  | some p => exact dr_look (σ := σ.see _) fun v σ' e => h _ _ e
  | none =>
    simp only []
    cases List.lookup c (σ.see (c.args.filterMap Ref.word)).tab with
    | some r => exact h _ _ rfl
    | none => exact h _ _ (by rfl)
mutual
theorem dr_ev : ∀ (x : T) (σ : St Tag) (k : Ref → St Tag → T1),
    (∀ r σ', σ'.drawn = σ.drawn → Dr1 Z H σ.drawn (k r σ')) → Dr1 Z H σ.drawn (ev1 H x σ k)
  | .w _, _, _, h => h _ _ rfl
  | .atom _, _, _, h => dr_node (c := .atom _) h
  | .h _ a, σ, _, h => dr_evs a σ _ fun _ _ e => e ▸ dr_node fun _ _ e' => e.symm ▸ h _ _ (e'.trans e)
theorem dr_evs : ∀ (a : List T) (σ : St Tag) (k : List Ref → St Tag → T1),
    (∀ r σ', σ'.drawn = σ.drawn → Dr1 Z H σ.drawn (k r σ')) → Dr1 Z H σ.drawn (evs1 H a σ k)
  | [], _, _, h => h _ _ rfl
  | x :: a, σ, _, h => dr_ev x σ _ fun _ σ' e => e ▸ dr_evs a σ' _ fun _ _ e' => e.symm ▸ h _ _ (e'.trans e)
end
theorem dr_settle {k : St Tag → T1} (h : ∀ σ, Dr1 Z H σ.drawn (k σ)) : ∀ n (σ : St Tag), Dr1 Z H σ.drawn (settle1 H n σ k)
  | 0, σ => by unfold settle1; split; exact h σ; exact fun _ => trivial
  | n + 1, σ => by
    unfold settle1; split
    · split; exact h σ; exact fun _ => trivial
    · exact fun _ => trivial
    · split; exact fun _ => trivial; exact dr_settle h n _
theorem dr_play (p : Play Tag) : ∀ (σ : St Tag) L D, Dr1 Z H σ.drawn (gameOne H p σ L D) := by
  induction p with
  | ret a => exact fun _ _ _ _ => trivial
  | ask t a k ih => exact fun σ L D => dr_look (σ := σ.see a) fun v σ' e => e ▸ ih v σ' L D
  | test x y k ih =>
    intro σ L D; rw [gameOne]
    refine dr_ev x σ _ fun r σ1 e => e ▸ dr_ev y σ1 _ fun r' σ2 e' => e' ▸ ?_
    simp only []; split
    · exact ih _ (σ2.see _) L D
    · exact ties1_keep Dr1.neq fun D => ties1_keep Dr1.neq fun D => cmp1_keep Dr1.neq (ih _ (σ2.see _) L D)
  | shw x k ih | dec x k ih =>
    intro σ L D; rw [gameOne]
    refine dr_ev x σ _ fun r σ1 e => ?_
    rw [← e]
    cases r with
    | w v => exact ih v σ1 L D
    | s i =>
      refine ties1_keep Dr1.neq fun D X => ?_
      simp only [T1.named]; split
      · exact fun v => dr_settle (fun σ => ih v σ ((x, v) :: L) D) σ1.tab.length ({ σ1 with drawn := v :: σ1.drawn }.put i v) _
      · trivial
def Wt1 (N Z : Nat) (b : Bool) (u : ℚ) (g : T1) : Prop := ∀ X, (g.named Z X).wt N (good b) ≤ u
theorem Wt1.neq {u} (hu : 0 ≤ u) (x y k) (h : Wt1 N Z b u k) : Wt1 N Z b u (.neq x y k) := fun X => by
  simp only [T1.named]; split; exact h _; exact hu
theorem wt_play (hN : 0 < N) (p : Play Tag) : ∀ σ L an D u, IV (om H fun _ => 0) σ L an → Closed σ →
    UB N (om H fun _ => 0) b p L an (nOf (ST (om H fun _ => 0) σ)) u → Wt1 N Z b u (gameOne H p σ L D) := by
  induction p with
  | ret a => exact fun _ _ _ _ _ _ _ h _ => h
  | ask t a k ih =>
    intro σ L an D u w cl ub
    refine p_look (fun _ _ => ub.1) w cl fun v σ' w' cl' ex s => ih v σ' _ _ D u w' cl' ?_
    rw [← ex.2.2] at ub
    exact ub.2 v (w'.fix cl') ((n_w (w'.func cl')).2 ⟨_, ress_w _ a, si_st _ _ _ s⟩)
  | test x y k ih =>
    intro σ L an D u w cl ub; rw [gameOne]
    have hu := ub.nonneg hN
    refine p_ev (fun _ _ => hu) x w cl fun r σ' w' cl' ex g => p_ev (fun _ _ => hu) y w' cl' fun r' σ2 w2 cl2 ex2 g2 => ?_
    rw [← (ex.trans ex2).2.2] at ub
    have f := w2.func cl2
    have g1 := (g.mono ex2.2.1).mono (si_st _); have g3 := g2.mono (si_st _)
    have e : r = r' ↔ nOf _ x = nOf _ y :=
      ⟨fun e => k2 f w2.uniq _ _ _ g1 (e ▸ g3), fun e => Res.func f _ _ _ (k1 f _ _ _ e g1) g3⟩
    have := fun D => ih (decide (r = r')) (σ2.see ([r, r'].filterMap Ref.word)) L an D u (w2.see _) cl2
      (by rw [decide_eq_decide.2 e]; exact ub)
    dsimp only; split
    · exact this D
    · exact ties1_keep (Wt1.neq hu) fun D => ties1_keep (Wt1.neq hu) fun D => cmp1_keep (Wt1.neq hu) (this D)
  | shw x k ih | dec x k ih =>
    intro σ L an D u w cl ub; rw [gameOne]
    have hu := ub.nonneg hN
    refine p_ev (fun _ _ => hu) x w cl fun r σ' w' cl' ex g => ?_
    rw [← ex.2.2] at ub
    have f := w'.func cl'
    cases r with
    | w v => exact ih v σ' L an D u w' cl' (ub.1 v ((n_w f).2 (g.mono (si_st _))))
    | s i =>
      obtain ⟨F, h1, h2⟩ := ub.2 fun o => by
        have := n_sec f (g.mono (si_st _)); revert o this
        cases nOf _ x <;> simp [Tm.IsW]
      refine ties1_keep (Wt1.neq hu) fun D X => ?_
      simp only [T1.named]; split
      · refine le_trans (avg_mono fun v hv => ?_) h1
        split
        · exact (h2 v hv).1
        · exact p_settle (Φ := Wt1 N Z b (F v)) (fun _ => (h2 v hv).1)
            (fun σ2 w2 cl2 => ih v σ2 _ _ D _ w2 cl2 ((h2 v hv).2 _ (w2.fix cl2))) _ _ (w'.draw g ‹_›) (by simp [St.put]) _
      · exact hu

variable {ρ : Nm Z → Nat}
local notation "ω" => om H fun i => ρ (Tbl.atom (tbl Z) i)
local notation "B" => tbl Z
mutual
theorem ann_ev (X) : ∀ x : T, (ann Z X x).ev H keyPos [] ρ = x.ev ω
  | .w _ => rfl
  | .atom _ => rfl
  | .h t a => by
    have := anns_ev X a
    have em : ∀ l, KT.evs H keyPos [] ρ l = l.map (KT.ev H keyPos [] ρ) := evs_map («B» := tbl Z) []
    simp only [ann, Tm.ev, om, ← this]; split
    · rename_i k _ g
      simp only [KT.ev, KT.under, List.not_mem_nil, decide_false, Option.any_false, keyed]
      rw [if_neg (by cases k.name <;> simp), em, em]
      conv => rhs; rw [← ins_erase _ _ _ g]
      simp
    · simp only [KT.ev]
theorem anns_ev (X) : ∀ a : List T, KT.evs H keyPos [] ρ (anns Z X a) = Tm.evs ω a
  | [] => rfl
  | x :: a => by simp only [anns, KT.evs, Tm.evs, ann_ev X x, anns_ev X a]
end
theorem can_ev {w : K Tag Nat → Nat} {L : List (T × Nat)} (h : ∀ e ∈ L, e.1.ev w = e.2) (x : T) :
    (can L x).ev w = x.ev w := by
  have s : ∀ y, (sw L y).ev w = y.ev w := fun y => by
    unfold sw; split
    · rename_i e g
      have := h e (List.mem_of_find?_eq_some g)
      rw [show e.1 = y by simpa using List.find?_some g] at this; exact this.symm
    · rfl
  unfold can; split
  · split
    · simp only [Tm.ev, Tm.evs, s]
    · rfl
  · rfl
theorem can_w {L : List (T × Nat)} {x : T} (h : (can L x).IsW) : x.IsW := by
  unfold can at h; split at h
  · split at h <;> exact h
  · exact h
def Win1 (H : Hash Nat) (ρ : Nm Z → Nat) (b : Bool) (g : T1) : Prop := ∀ X, Win (tbl Z) H ρ b (g.named Z X)
theorem Win1.neq (x y k) (h : Win1 H ρ b k) : Win1 H ρ b (.neq x y k) := fun X => by
  simp only [T1.named]; split; exact Win.neq _ _ _ (h _); rfl
theorem Win1.hit {x y : T} {k} (h : x.ev ω = y.ev ω) : Win1 H ρ b (.neq x y k) := fun X => by
  simp only [T1.named]; split
  · simp [Win, G1.pg, Pg.run, show (B).pos = keyPos from rfl, ann_ev, h]
  · rfl
theorem win1_look {σ Γ p} {k : Nat → St Tag → T1} (t : Tru B H ρ σ Γ)
    (h : ∀ σ', Tru B H ρ σ' Γ → Win1 H ρ b (k (om H (fun _ => 0) p) σ')) : Win1 H ρ b (look1 H σ p k) := by
  unfold look1; split
  · exact fun _ => rfl
  · rw [t.ans]; exact h _ ⟨t.1, t.2, t.3⟩
theorem win1_node {c p σ Γ} {k : Ref → St Tag → T1} (t : Tru B H ρ σ Γ) (g : HasK B H ρ Γ c p)
    (h : ∀ r σ' Γ', Tru B H ρ σ' Γ' → Γ <+: Γ' → Has B H ρ Γ' r (ω p) → Win1 H ρ b (k r σ')) :
    Win1 H ρ b (node1 H c σ k) := by
  have t' : Tru B H ρ (σ.see (c.args.filterMap Ref.word)) Γ := ⟨t.1, t.2, t.3⟩
  unfold node1; simp only []; split
  · rename_i q e
    obtain ⟨a, e⟩ := HasK.plain («B» := tbl Z) (H := H) (ρ := ρ) (Γ := Γ) e
    exact win1_look t' fun σ' t => h _ _ _ t (List.prefix_refl _) (by rw [e, a.uq g]; exact .w)
  · split
    · rename_i r e
      obtain ⟨l1, l2, e, -⟩ := List.lookup_eq_some_iff.1 e
      obtain ⟨q, a, e⟩ := t'.tab (c, r) (by simp [e])
      exact h _ _ _ t' (List.prefix_refl _) (a.uq g ▸ e)
    · have x := List.prefix_append Γ [mkT B Γ c]
      have n : Has B H ρ (Γ ++ [mkT B Γ c]) (.s σ.next) (ω p) :=
        ⟨fun i e => by cases e; simp [t.1], by simpa [kt, ← t.1] using mkT_ev g⟩
      refine h _ _ _ ⟨by simp [t.1, St.see], ?_, t.3⟩ x n
      exact List.forall_mem_cons.2 ⟨⟨p, g.ext x, n⟩, fun e m => let ⟨q, a, c⟩ := t.tab e m; ⟨q, a.ext x, c.ext x⟩⟩
mutual
theorem win1_ev : ∀ (x : T) σ Γ (k : Ref → St Tag → T1), Tru B H ρ σ Γ →
    (∀ r σ' Γ', Tru B H ρ σ' Γ' → Γ <+: Γ' → Has B H ρ Γ' r (x.ev ω) → (x.IsW → r = .w (x.ev ω)) → Win1 H ρ b (k r σ')) →
    Win1 H ρ b (ev1 H x σ k)
  | .w _, _, _, _, t, h => h _ _ _ t (List.prefix_refl _) .w fun _ => rfl
  | .atom _, _, _, _, t, h => win1_node (c := .atom _) (p := .atom _) t rfl fun _ _ _ t e g => h _ _ _ t e g nofun
  | .h _ a, σ, Γ, _, t, h => win1_evs a σ Γ _ t fun _ _ _ t e g =>
      win1_node t ⟨_, rfl, g⟩ fun _ _ _ t e' g => h _ _ _ t (e.trans e') g nofun
theorem win1_evs : ∀ (a : List T) σ Γ (k : List Ref → St Tag → T1), Tru B H ρ σ Γ →
    (∀ r σ' Γ', Tru B H ρ σ' Γ' → Γ <+: Γ' → List.Forall₂ (Has B H ρ Γ') r (Tm.evs ω a) → Win1 H ρ b (k r σ')) →
    Win1 H ρ b (evs1 H a σ k)
  | [], _, _, _, t, h => h _ _ _ t (List.prefix_refl _) .nil
  | x :: a, σ, Γ, _, t, h => win1_ev x σ Γ _ t fun _ σ' Γ' t e g _ => win1_evs a σ' Γ' _ t fun _ _ _ t e' g' =>
      h _ _ _ t (e.trans e') (.cons (g.ext e') g')
end
theorem win1_settle {Γ} {k : St Tag → T1} (h : ∀ σ, Tru B H ρ σ Γ → Win1 H ρ b (k σ)) : ∀ n σ,
    Tru B H ρ σ Γ → Win1 H ρ b (settle1 H n σ k)
  | 0, σ, t => by unfold settle1; split; exact h σ t; exact fun _ => rfl
  | n + 1, σ, t => by
    have key : ∀ {p r l}, pick σ.tab = some (p, r, l) → l ⊆ σ.tab ∧ Has B H ρ Γ r (om H (fun _ => 0) p) := by
      intro p r l e0
      obtain ⟨l1, l2, c, e, rfl, g⟩ := pick_some _ e0
      obtain ⟨q, a, d⟩ := t.tab (c, r) (by simp [e])
      obtain ⟨a', f⟩ := HasK.plain («B» := tbl Z) (H := H) (ρ := ρ) (Γ := Γ) g
      exact ⟨by rw [e]; intro x; simp; tauto, by rw [f, a'.uq a]; exact d⟩
    unfold settle1; split
    · split; exact h σ t; exact fun _ => rfl
    · exact fun _ => rfl
    · rename_i p i l e
      split
      · exact fun _ => rfl
      · exact win1_settle h n _ (Tru.put ⟨t.1, fun x m => t.tab x ((key e).1 m), t.3⟩ (t.ans p ▸ (key e).2))
theorem win1_play (p : Play Tag) : ∀ σ Γ L D, Tru B H ρ σ Γ → (∀ e ∈ L, e.1.ev ω = e.2) → p.run ω = b →
    Win1 H ρ b (gameOne H p σ L D) := by
  induction p with
  | ret a => intro _ _ _ _ _ _ e X; simpa [Win, gameOne, T1.named, G1.pg, Pg.run, Play.run] using e
  | ask t a k ih => exact fun σ Γ L D t l e => win1_look (σ := σ.see a) ⟨t.1, t.2, t.3⟩ fun σ' t => ih _ σ' Γ L D t l e
  | test x y k ih =>
    intro σ Γ L D t l e; rw [gameOne]
    refine win1_ev x σ Γ _ t fun r σ1 Γ1 t _ g w => win1_ev y σ1 Γ1 _ t fun r' σ2 Γ2 t e' g' w' => ?_
    have g := (g.ext e').2; have g' := g'.2
    have go : ∀ D, (k (r = r')).run ω = b → Win1 H ρ b (gameOne H (k (r = r')) (σ2.see ([r, r'].filterMap Ref.word)) L D) :=
      fun D => ih _ _ _ _ _ ⟨t.1, t.2, t.3⟩ l
    by_cases c : r = r' ↔ x.ev ω = y.ev ω
    · have e : (k (r = r')).run ω = b := by simpa only [c, Play.run] using e
      simp only []; split
      · exact go _ e
      · exact ties1_keep Win1.neq fun D => ties1_keep Win1.neq fun D => cmp1_keep Win1.neq (go _ e)
    · have n : r ≠ r' := fun n => c (iff_of_true n (by rw [← g, ← g', n]))
      have m : x.ev ω = y.ev ω := by tauto
      simp only []; split
      · exact absurd ‹_› n
      · have v : ∀ {x : T} {r}, (kt Γ2 r).ev H (B).pos [] ρ = x.ev ω → (x.IsW → r = .w (x.ev ω)) →
            (rep L x r).ev ω = x.ev ω ∧ ((rep L x r).IsW → r = .w (x.ev ω)) := fun {x r} g w => by
          cases r with
          | w u => exact ⟨g, fun _ => congrArg _ g⟩
          | s i => exact ⟨can_ev l x, fun q => w (can_w q)⟩
        have q := (v g w).1.trans (m.trans (v g' w').1.symm)
        refine ties1_keep Win1.neq fun D => ties1_keep Win1.neq fun D => ?_
        unfold cmp1; split
        · exact .hit q
        · split
          · exact .hit q.symm
          · rename_i a a'; exact absurd (by rw [(v g w).2 (not_not.1 a), (v g' w').2 (not_not.1 a'), m]) n
  | shw x k ih | dec x k ih =>
    intro σ Γ L D t l e; rw [gameOne]
    refine win1_ev x σ Γ _ t fun r σ1 Γ1 t _ g _ => ?_
    cases r with
    | w v => exact ih v σ1 Γ1 L D t l ((show v = _ from g.2) ▸ e)
    | s i =>
      refine ties1_keep Win1.neq fun D X => ?_
      simp only [T1.named]; split
      · simp only [Win, G1.pg, Pg.run, show (B).pos = keyPos from rfl, ann_ev, can_ev l]; split
        · rfl
        · exact win1_settle (fun σ t => ih _ σ Γ1 ((x, x.ev ω) :: L) D t (List.forall_mem_cons.2 ⟨rfl, l⟩) e) _ _ (Tru.put (σ := { σ1 with drawn := _ :: σ1.drawn }) ⟨t.1, t.2, t.3⟩ g) _
      · rfl
end PrunedLedger
