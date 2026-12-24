import Vrf.Nizk.Proof.DigestsEager
/-! # Two-step hashes: the invariant between the two worlds -/
noncomputable section
namespace Vrf.Nizk
open Classical Common Function
open scoped ENNReal
variable {G S W Z P α : Type} {RG : G → Type} {V : Z → Type}
namespace Digests
variable {δ : Digests V}
local instance : DecidableEq δ.Out := fun a b => propDecidable (a = b)
/-- The entries of a log at points that are not marked, or that `own` allows. -/
def mine (own : δ.Mark → Prop) (L : Log V) : Log V := L.filter fun x => decide (∀ τ, δ.ι.e τ = x.1 → own τ)
theorem mine_e (own : δ.Mark → Prop) (τ v) (L : Log V) :
    mine own (⟨δ.ι.e τ, v⟩ :: L) = if own τ then ⟨δ.ι.e τ, v⟩ :: mine own L else mine own L := by
  have : (∀ τ', δ.ι.e τ' = δ.ι.e τ → own τ') ↔ own τ := ⟨fun h => h τ rfl, fun h _ e => δ.ι.inj e ▸ h⟩
  simp only [mine, List.filter_cons, this, decide_eq_true_eq]
theorem mine_rest (own : δ.Mark → Prop) (y : δ.ι.Rest) (v) (L : Log V) : mine own (⟨y.1, v⟩ :: L) = ⟨y.1, v⟩ :: mine own L :=
  List.filter_cons_of_pos (by simpa using fun τ e => (y.2 τ e).elim)
variable (own : S → δ.Mark → Prop) (Good : S → Prop)
def allowed (τ : δ.Mark) : Prop := ∃ s, Good s ∧ own s τ
def seen (s : δ.Desk) (a : δ.A) : Prop := a ∈ s.K ∨ a ∈ s.T
structure Link (H : δ.A → δ.D) (L' : Log δ.Ans) (T' : Tab δ.Ans) (s : δ.Desk) (U : Tab δ.OutV) (T : Tab V) : Prop where
  rest : ∀ y, T' (.rest y) = T y.1
  priv : ∀ o v, U o = some v → T' (.outer o.1 o.2) = some v ∧ o ∈ s.U
  mark : ∀ τ v, T (δ.ι.e τ) = some v → T' (.outer τ.1 fun j => H (δ.parts τ.1 τ.2 j)) = some (δ.ι.m τ v) ∧
    allowed own Good τ ∧ ∀ j, seen s (δ.parts τ.1 τ.2 j)
  only : ∀ b d, T' (.outer b d) ≠ none → U ⟨b, d⟩ ≠ none ∨ ∃ p, T (δ.ι.e ⟨b, p⟩) ≠ none ∧ (fun j => H (δ.parts b p j)) = d
  graph : ∀ a d, ⟨.inner a, d⟩ ∈ L' → seen s a ∧ H a = d
  known : ∀ a ∈ s.K, ⟨.inner a, H a⟩ ∈ L'
  logs : ∀ x, Good x → δ.back (own x) L' = mine (own x) s.L
variable {own Good} {H : δ.A → δ.D} {L' : Log δ.Ans} {T' : Tab δ.Ans} {s : δ.Desk} {U : Tab δ.OutV} {T : Tab V}
namespace Link
theorem inner (i : Link own Good H L' T' s U T) (a) : Link own Good H (⟨.inner a, H a⟩ :: L') T' { s with K := a :: s.K } U T where
  rest := i.rest
  priv := i.priv
  mark τ v h := ⟨(i.mark τ v h).1, (i.mark τ v h).2.1, fun j => ((i.mark τ v h).2.2 j).imp_left (.tail _)⟩
  only := i.only
  graph x d h := by
    rcases List.mem_cons.1 h with e | h
    · cases e; exact ⟨.inl (.head _), rfl⟩
    · exact ⟨(i.graph x d h).1.imp_left (.tail _), (i.graph x d h).2⟩
  known x h := by
    rcases List.mem_cons.1 h with rfl | h
    exacts [.head _, .tail _ (i.known x h)]
  logs := i.logs
theorem grow (i : Link own Good H L' T' s U T) (l : List δ.A) {I : Log δ.Ans} (hI : ∀ x ∈ I, ∃ a ∈ l, x = ⟨.inner a, H a⟩) :
    Link own Good H (I ++ L') T' { s with T := l ++ s.T } U T where
  rest := i.rest
  priv := i.priv
  mark τ v h := ⟨(i.mark τ v h).1, (i.mark τ v h).2.1, fun j => ((i.mark τ v h).2.2 j).imp_right (List.mem_append_right _)⟩
  only := i.only
  graph x d h := by
    rcases List.mem_append.1 h with e | h
    · obtain ⟨a, ha, e⟩ := hI _ e; cases e; exact ⟨.inr (List.mem_append_left _ ha), rfl⟩
    · exact ⟨(i.graph x d h).1.imp_right (List.mem_append_right _), (i.graph x d h).2⟩
  known x h := List.mem_append_right _ (i.known x h)
  logs x g := by
    refine Eq.trans ?_ (i.logs x g)
    induction I with
    | nil => rfl
    | cons y I ih =>
      obtain ⟨a, -, rfl⟩ := hI y (.head _)
      exact ih fun x h => hI x (.tail _ h)
theorem other (i : Link own Good H L' T' s U T) (y : δ.ι.Rest) (v) : Link own Good H (⟨.rest y, v⟩ :: L') (update T' (.rest y) (some v))
    { s with L := ⟨y.1, v⟩ :: s.L } U (update T y.1 (some v)) where
  rest x := by
    by_cases e : x = y
    · subst e; simp
    · rw [update_of_ne (fun h => e (Pt.rest.inj h)), update_of_ne fun h => e (Subtype.ext h), i.rest]
  priv o w h := by rw [update_of_ne (by nofun)]; exact i.priv o w h
  mark τ w h := by rw [update_of_ne (y.2 τ)] at h; rw [update_of_ne (by nofun)]; exact i.mark τ w h
  only b d h := by rw [update_of_ne (by nofun)] at h; simpa only [update_of_ne (y.2 _)] using i.only b d h
  graph x d h := i.graph x d ((List.mem_cons.1 h).resolve_left nofun)
  known x h := .tail _ (i.known x h)
  logs x g := by rw [mine_rest, ← i.logs x g]; rfl

variable (inj : ∀ b p p', allowed own Good ⟨b, p⟩ → allowed own Good ⟨b, p'⟩ → δ.parts b p = δ.parts b p' → p = p')
theorem fits (i : Link own Good H L' T' s U T) {b d p} (h : ∀ j, ⟨.inner (δ.parts b p j), d j⟩ ∈ L') : Fits H (seen s) ⟨b, d⟩ p :=
  fun j => i.graph _ _ (h j)
theorem outer_ne {b d b' d'} (h : (⟨b, d⟩ : δ.Out) ≠ ⟨b', d'⟩) : Pt.outer (δ := δ) b d ≠ .outer b' d' := fun e => by cases e; exact h rfl
/-- An outer query that matches no point. -/
theorem unmatched (i : Link own Good H L' T' s U T) {b d} (n : ¬ Bad (allowed own Good) H { s with U := ⟨b, d⟩ :: s.U }) :
    T' (.outer b d) = (U ⟨b, d⟩).map id ∧ ∀ v, Link own Good H (⟨.outer b d, v⟩ :: L') (update T' (.outer b d) (some v))
      { s with U := ⟨b, d⟩ :: s.U } (update U ⟨b, d⟩ (some v)) T := by
  have no : ∀ p, allowed own Good ⟨b, p⟩ → ¬ Fits H (seen s) ⟨b, d⟩ p := fun p a f => n (.inr ⟨_, .head _, p, a, f⟩)
  have ne : ∀ τ w, T (δ.ι.e τ) = some w → Pt.outer (δ := δ) τ.1 (fun j => H (δ.parts τ.1 τ.2 j)) ≠ .outer b d := fun τ w h e => by
    cases e; exact no _ (i.mark _ _ h).2.1 fun j => ⟨(i.mark _ _ h).2.2 j, rfl⟩
  refine ⟨?_, fun v => ⟨fun y => (update_of_ne (by nofun) ..).trans (i.rest y), fun o w h => ?_, fun τ w h => ?_, fun b' d' h => ?_,
    fun x d h => i.graph x d ((List.mem_cons.1 h).resolve_left nofun), fun x h => .tail _ (i.known x h), fun x g => ?_⟩⟩
  · cases h : U ⟨b, d⟩ with
    | some v => exact (i.priv _ _ h).1
    | none =>
      by_contra c
      rcases i.only b d c with c' | ⟨p, c', rfl⟩
      · exact c' h
      · obtain ⟨w, x⟩ := Option.ne_none_iff_exists'.1 c'; exact ne _ _ x rfl
  · by_cases e : o = ⟨b, d⟩
    · subst e; simpa using h
    · rw [update_of_ne e] at h; rw [update_of_ne (outer_ne e)]; exact (i.priv o w h).imp_right (.tail _)
  · rw [update_of_ne (ne τ w h)]; exact i.mark τ w h
  · by_cases e : (⟨b', d'⟩ : δ.Out) = ⟨b, d⟩
    · cases e; simp
    · rw [update_of_ne (outer_ne e)] at h; rw [update_of_ne e]; exact i.only _ _ h
  · rw [back, dif_neg, i.logs x g]
    exact fun ⟨p, a, f⟩ => no p ⟨x, g, a⟩ (i.fits f)
include inj
theorem uniq (n : ¬ Bad (allowed own Good) H s) {b d p p'} (a : allowed own Good ⟨b, p⟩) (a' : allowed own Good ⟨b, p'⟩)
    (f : Fits H (seen s) ⟨b, d⟩ p) (f' : Fits H (seen s) ⟨b, d⟩ p') : p = p' :=
  inj b p p' a a' (funext fun j => by_contra fun e => n (.inl ⟨_, _, (f j).1, (f' j).1, e, (f j).2.trans (f' j).2.symm⟩))
/-- An outer query at the digests of a marked point. -/
theorem matched (i : Link own Good H L' T' s U T) {b d p} (a : allowed own Good ⟨b, p⟩) (l : ∀ j, ⟨.inner (δ.parts b p j), d j⟩ ∈ L')
    (n : ¬ Bad (allowed own Good) H s) : T' (.outer b d) = (T (δ.ι.e ⟨b, p⟩)).map (δ.ι.m ⟨b, p⟩) ∧ ∀ v,
      Link own Good H (⟨.outer b d, δ.ι.m ⟨b, p⟩ v⟩ :: L') (update T' (.outer b d) (some (δ.ι.m ⟨b, p⟩ v)))
      { s with L := ⟨δ.ι.e ⟨b, p⟩, v⟩ :: s.L } U (update T (δ.ι.e ⟨b, p⟩) (some v)) := by
  have f := i.fits l
  obtain rfl : (fun j => H (δ.parts b p j)) = d := funext fun j => (f j).2
  have np : ∀ o w, U o = some w → o ≠ ⟨b, fun j => H (δ.parts b p j)⟩ := fun o w h e => by subst e; exact n (.inr ⟨_, (i.priv _ _ h).2, p, a, f⟩)
  have ne : ∀ τ w, T (δ.ι.e τ) = some w → τ ≠ ⟨b, p⟩ → Pt.outer (δ := δ) τ.1 (fun j => H (δ.parts τ.1 τ.2 j)) ≠
      .outer b fun j => H (δ.parts b p j) := fun ⟨b', p'⟩ w h x e => by
    obtain ⟨rfl, e⟩ := Pt.outer.inj e
    exact x (congrArg _ (uniq inj n (i.mark _ _ h).2.1 a (fun j => ⟨(i.mark _ _ h).2.2 j, congrFun (eq_of_heq e) j⟩) f))
  refine ⟨?_, fun v => ⟨fun y => ?_, fun o w h => ?_, fun τ w h => ?_, fun b' d' h => ?_,
    fun x d h => i.graph x d ((List.mem_cons.1 h).resolve_left nofun), fun x h => .tail _ (i.known x h), fun x g => ?_⟩⟩
  · cases h : T (δ.ι.e ⟨b, p⟩) with
    | some v => exact (i.mark _ _ h).1
    | none =>
      by_contra c
      rcases i.only b _ c with c | ⟨p', c, e⟩
      · obtain ⟨w, c⟩ := Option.ne_none_iff_exists'.1 c; exact np _ _ c rfl
      · obtain ⟨w, c'⟩ := Option.ne_none_iff_exists'.1 c
        exact ne _ _ c' (fun x => c (x ▸ h)) (congrArg _ e)
  · rw [update_of_ne (by nofun), update_of_ne (y.2 _).symm, i.rest]
  · rw [update_of_ne (outer_ne (np o w h))]; exact i.priv o w h
  · by_cases e : τ = ⟨b, p⟩
    · subst e; rw [update_self] at h; cases h; exact ⟨update_self .., a, fun j => (f j).1⟩
    · rw [update_of_ne fun x => e (δ.ι.inj x)] at h; rw [update_of_ne (ne τ w h e)]; exact i.mark τ w h
  · by_cases e : (⟨b', d'⟩ : δ.Out) = ⟨b, fun j => H (δ.parts b p j)⟩
    · cases e; exact .inr ⟨p, by simp, rfl⟩
    · rw [update_of_ne (outer_ne e)] at h
      refine (i.only _ _ h).imp_right fun ⟨p', c, x⟩ => ⟨p', ?_, x⟩
      by_cases y : δ.ι.e ⟨b', p'⟩ = δ.ι.e ⟨b, p⟩
      · cases δ.ι.inj y; simp
      · rwa [update_of_ne y]
  · rw [back, mine_e, ← i.logs x g]
    split
    · rename_i h
      have e : h.choose = p := uniq inj n ⟨x, g, h.choose_spec.1⟩ a (i.fits h.choose_spec.2) f
      rw [if_pos (e ▸ h.choose_spec.1)]
      generalize h.choose = q at e
      subst e; simp
    · rename_i h; rw [if_neg fun o => h ⟨p, o, l⟩]
end Link
end Digests
end Vrf.Nizk
