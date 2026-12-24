import Vrf.Symmetric.Many.Proof.SimReal
import Vrf.Symmetric.Proof.SimIdeal
/-! # The lister plays the simulated world from values alone -/
noncomputable section
namespace Vrf.Symmetric.Many
open Classical Vrf.Core Function Vrf.Math
open Common hiding right
open Nizk (World own Asker Ask)
open scoped ENNReal
variable {G Z W P K α : Type} {RG : G → Type} {V : Z → Type} (F : Frame RG V W K) {N : ℕ} {rel : F.St → W → Prop}
  (Γ : Nizk.System rel V P K) (T : Watch V F.St P) (g : (c : G ⊕ Z) → Two RG V c) (pk : Fin N → F.PK) (k : Fin N → F.Key)

abbrev Notes (N : ℕ) := (keys F N).values.guessing.Log
/-- The guess (x, y) came before any request for x. -/
def Told (l : Notes F N) (x : Seat F N) (y : F.Val) : Prop := ∃ l', ⟨.act (.inr (x, y)), ()⟩ :: l' <:+ l ∧ System.Fresh l' x
variable {F} in
theorem Told.mono {l l' : Notes F N} {x y} (h : Told F l x y) (s : l <:+ l') : Told F l' x y := h.imp fun _ h => ⟨h.1.trans s, h.2⟩
theorem told_now {l : Notes F N} {x} (y) (h : ∀ r, ⟨.output x, r⟩ ∉ l) : Told F (⟨.act (.inr (x, y)), ()⟩ :: l) x y :=
  ⟨l, List.suffix_rfl, fun ⟨_, _, o⟩ => o, h⟩
theorem early_mono {l l' : Notes F N} (h : (keys F N).Early l) (s : l <:+ l') : (keys F N).Early l' :=
  let ⟨x, y, m, a, b, c⟩ := h; ⟨x, y, m, a.trans s, b, s.subset c⟩
theorem left_values (p : World RG V α) (s) : (left p).serve (keys F N).values.guessing.host s = (·, s) <$> p := by
  rw [left, serve_via]; exact (serve_still call p s).trans (by rw [via_self])
abbrev noted (t : F.St) (l : Notes F N) : Notes F N := tips pk (fun u => ⟨.act (.inr u), ()⟩) t.pk t.x t.y l
def handed (ts : List F.St) (l : Notes F N) : Notes F N := ts.foldl (fun l t => noted F pk t l) l
theorem hand (ts : List F.St) (l) : (ts.foldr (fun (t : F.St) w => do
      tip pk (fun u => right (R := Two RG V) (call (R := (keys F N).values.guessing.Reply) (.act (.inr u)))) t.pk t.x t.y; w) (pure ())).serve
    (keys F N).values.guessing.host (pk, k, l) = pure ((), pk, k, handed F pk ts l) := by
  induction ts generalizing l with
  | nil => rfl
  | cons t ts ih =>
    rw [List.foldr_cons, handed, List.foldl_cons, noted, tips, tip]
    cases holder pk t.pk <;> exact ih _
theorem handed_spec (ts : List F.St) (l) : l <:+ handed F pk ts l ∧ (∀ x r, ⟨.output x, r⟩ ∈ handed F pk ts l → ⟨.output x, r⟩ ∈ l) ∧
    ∀ t ∈ ts, ∀ i, holder pk t.pk = some i → (∀ r, ⟨.output (i, t.x), r⟩ ∉ l) → Told F (handed F pk ts l) (i, t.x) t.y := by
  induction ts generalizing l with
  | nil => exact ⟨List.suffix_rfl, fun _ _ => id, by simp⟩
  | cons t ts ih =>
    obtain ⟨a, b, c⟩ := ih (noted F pk t l)
    refine ⟨(tips_suffix ..).trans a, fun x r h => mem_tips (b x r h) (by simp), List.forall_mem_cons.2 ⟨fun i e h => Told.mono ?_ a,
      fun t' m i e h => c t' m i e fun r j => h r (mem_tips j (by simp))⟩⟩
    rw [noted, tips, e]; exact told_now F _ h
def asked (w : List (Seat F N)) (l : Notes F N) : Notes F N := w.foldl (fun l x => ⟨.output x, some (v F g pk k x)⟩ :: l) l
theorem ask_all (w : List (Seat F N)) (l) : fixed g ((w.foldr (fun x w => do
      let _ ← right (R := Two RG V) (call (R := (keys F N).values.guessing.Reply) (.output x)); w) (pure ())).serve
    (keys F N).values.guessing.host (pk, k, l)) = .pure ((), pk, k, asked F g pk k w l) := by
  induction w generalizing l with
  | nil => rfl
  | cons x w ih =>
    simp only [List.foldr_cons, right, via_call, serve_seq, serve_call, System.host, fixed_seq, fixed_map, value_eq, PMF.pure_map,
      PMF.pure_bind]
    exact ih _
theorem asked_spec (w : List (Seat F N)) (l) : l <:+ asked F g pk k w l ∧ ∀ x ∈ w, ⟨.output x, some (v F g pk k x)⟩ ∈ asked F g pk k w l := by
  induction w generalizing l with
  | nil => exact ⟨List.suffix_rfl, by simp⟩
  | cons x w ih => exact ⟨(List.suffix_cons ..).trans (ih _).1, List.forall_mem_cons.2 ⟨(ih _).1.subset List.mem_cons_self, (ih _).2⟩⟩

variable (once : Prop)
structure Link (l : (proving F N Γ).guessing.Log) (m : Memo F N P) (u : List F.St × List F.St × Prop) (L : List (F.St × W))
    (a a' : Nizk.Log V) (n : Notes F N) : Prop where
  (alike : F.Alike Γ a a') (served : Served F g pk k L)
  some : ∀ x r, m x = some r → r.1 = v F g pk k x ∧ ⟨.output x, .some (v F g pk k x)⟩ ∈ n ∧ ∃ r, ⟨.act (.inl x), r⟩ ∈ l
  none : ∀ x, m x = none → ∀ r, ⟨.output x, r⟩ ∉ n
  acts : ∀ x y π, ⟨.act (.inl x), (y, π)⟩ ∈ l → ⟨.output x, .some y⟩ ∈ n
  hits : ∀ x y l', ⟨.act (.inr (x, y)), ()⟩ :: l' <:+ l → (∀ r, ⟨.act (.inl x), r⟩ ∉ l') → Told F n x y
  salts : ∀ s ∈ u.1, once ∧ ∀ j, holder pk s.pk = .some j → m (j, s.x) = .none → Told F n (j, s.x) s.y
  won : u.2.2 → (keys F N).Early n
variable {F Γ g pk k once} {l m u L a a' n} (i : Link F Γ g pk k once l m u L a a' n)
include i
/-- A request for a proof of x is answered by r. -/
theorem Link.proved {x r n' u' L' b b'} (hr : r.1 = v F g pk k x) (s : n <:+ n') (o : ⟨.output x, .some (v F g pk k x)⟩ ∈ n')
    (new : ∀ x' r, x' ≠ x → ⟨.output x', r⟩ ∈ n' → ⟨.output x', r⟩ ∈ n) (alike : F.Alike Γ b b') (served : Served F g pk k L')
    (e : u'.1 = u.1) (won : u'.2.2 → (keys F N).Early n') :
    Link F Γ g pk k once (⟨.act (.inl x), r⟩ :: l) (update m x (.some r)) u' L' b b' n' where
  alike := alike
  served := served
  some x' r' h := by
    by_cases q : x' = x
    · subst q; rw [update_self] at h; cases h; exact ⟨hr, o, _, List.mem_cons_self⟩
    · rw [update_of_ne q] at h; exact (i.some x' r' h).imp_right (And.imp (s.subset ·) fun ⟨r, h⟩ => ⟨r, .tail _ h⟩)
  none x' h r' c := by
    by_cases q : x' = x
    · subst q; simp at h
    · rw [update_of_ne q] at h; exact i.none x' h r' (new x' r' q c)
  acts x' y π h := by
    rcases List.mem_cons.1 h with h | h
    · cases h; exact (show y = _ from hr) ▸ o
    · exact s.subset (i.acts x' y π h)
  hits x' y l' h f := (i.hits x' y l' ((List.suffix_cons_iff.1 h).resolve_left (by simp)) f).mono s
  salts t h := (i.salts t (e ▸ h)).imp_right fun c j o z => (c j o (by
    by_cases q : (j, t.x) = x
    · rw [q, update_self] at z; cases z
    · rwa [update_of_ne q] at z)).mono s
  won := won
omit i
variable (F Γ g pk k once) (good : F.Key → Prop) (y₀ : F.Val)
abbrev Asking (N : ℕ) := (((Fin N → F.D) × Memo F N P) × (proving F N Γ).guessing.State) × F.Sim Γ
abbrev Listing (N : ℕ) := ((Fin N → F.PK) × (Fin N → F.D) × Memo F N P × Γ.σ × Nizk.Log V) × (keys F N).values.guessing.State
def asking (c) (s : Asking F Γ N) : PMF (Two (Two RG V) (proving F N Γ).guessing.Reply c × Asking F Γ N) :=
  fixed g (Law.nest (asker F N Γ good once).host (F.sim Γ T) c s)
def listing (c) (s : Listing F Γ N) : PMF (Two (Two RG V) (proving F N Γ).guessing.Reply c × Listing F Γ N) :=
  fixed g (Law.nest (lister F N Γ T once y₀).host (keys F N).values.guessing.host c s)
def Tied (s : Asking F Γ N) (t : Listing F Γ N) : Prop :=
  ∃ l m u L c a a' n, s = (((datas F g pk, m), pk, k, l), u, L, c, a) ∧ t = ((pk, datas F g pk, m, c, a'), pk, k, n) ∧
    Link F Γ g pk k once l m u L a a' n
theorem ideal_step (h : Fine F Γ g pk k) (o : ¬ once → ∀ z, T.salted z = []) (c s t) (j : Tied F Γ g pk k once s t)
    (φ φ' : _ → ℝ≥0∞) (H : ∀ r s' t', Tied F Γ g pk k once s' t' → φ (r, s') ≤ φ' (r, t')) :
    mean (asking F Γ T g once good c s) φ ≤ mean (listing F Γ T g once y₀ c t) φ' := by
  obtain ⟨l, m, u, L, c₀, a, a', n, rfl, rfl, i⟩ := j
  rcases c with (c | z) | x | (x | ⟨x, y⟩) | p
  · refine (mean_pure ..).trans_le (.trans ?_ (mean_pure ..).ge); exact H _ _ _ ⟨_, _, _, _, _, _, _, _, rfl, rfl, i⟩
  · obtain ⟨y, e⟩ := F.fixed_query Γ g z c₀
    obtain ⟨s₁, s₂, s₃⟩ := handed_spec F pk (T.salted z) n
    simp only [asking, listing, Law.nest, asker, lister, System.host, Frame.up, via_map, via_call, serve_map, serve_call, Frame.sim, fixed_map, e, PMF.pure_map, mean_pure,
      serve_seq, left_values]
    erw [hand]
    simp only [pure_bind, fixed_map, e, PMF.pure_map, mean_pure]
    refine H _ _ _ ⟨_, _, _, _, _, _, _, _, rfl, rfl, i.alike.cons _, i.served,
      fun x r e => (i.some x r e).imp_right (And.imp_left (s₁.subset ·)), fun x e r c => i.none x e r (s₂ x r c),
      fun x y π e => s₁.subset (i.acts x y π e), fun x y l' a b => (i.hits x y l' a b).mono s₁, fun s hs => ?_, fun w => early_mono F (i.won w) s₁⟩
    rcases List.mem_append.1 hs with hs | hs
    · exact ⟨by_contra fun c => by simp [o c] at hs, fun j o e => s₃ s hs j o (i.none _ e)⟩
    · exact (i.salts s hs).imp_right fun c j o e => (c j o e).mono s₁
  · refine (mean_pure ..).trans_le (.trans ?_ (mean_pure ..).ge)
    exact H _ _ _ ⟨_, _, _, _, _, _, _, _, rfl, rfl, { i with
      some := fun x r e => (i.some x r e).imp_right (And.imp_right fun ⟨r, h⟩ => ⟨r, .tail _ h⟩)
      acts := fun x y π e => i.acts x y π (by simpa using e)
      hits := fun x y l' a => i.hits x y l' ((List.suffix_cons_iff.1 a).resolve_left (by simp)) }⟩
  · simp only [asking, listing, Law.nest, asker, lister, serve_seq, fixed_map, fixed_seq, mean_map, mean_bind, serve_pure, fixed_pure, mean_pure]
    cases e : (m x).filter fun _ => once with
    | some r =>
      obtain ⟨e, -⟩ := Option.filter_eq_some_iff.1 e
      simp only [Option.elim_some, serve_pure, fixed_pure, mean_pure]
      have := i.proved (i.some x r e).1 List.suffix_rfl (i.some x r e).2.1 (fun _ _ _ => id) i.alike i.served rfl i.won
      have q : update m x (some r) = m := by rw [← e, update_eq_self]
      rw [q] at this ⊢
      exact H _ _ _ ⟨_, _, _, _, _, _, _, _, rfl, rfl, this⟩
    | none =>
      obtain ⟨n', e', s₁, s₂, s₃⟩ : ∃ n', fixed g (((m x).elim (right (R := Two RG V) (call (R := (keys F N).values.guessing.Reply) (.output x)))
          (pure <| some ·.1)).serve (keys F N).values.guessing.host (pk, k, n)) = .pure (some (v F g pk k x), pk, k, n') ∧ n <:+ n' ∧
          ⟨.output x, .some (v F g pk k x)⟩ ∈ n' ∧ ∀ x' r, x' ≠ x → ⟨.output x', r⟩ ∈ n' → ⟨.output x', r⟩ ∈ n := by
        cases q : m x with
        | some r => exact ⟨n, by rw [← (i.some x r q).1]; rfl, List.suffix_rfl, (i.some x r q).2.1, fun _ _ _ => id⟩
        | none =>
          refine ⟨_, ?_, List.suffix_cons .., List.mem_cons_self, fun x' r d c => (List.mem_cons.1 c).resolve_left fun c => d (by cases c; rfl)⟩
          simp only [Option.elim_none, right, via_call, serve_call, System.host, fixed_map, value_eq, PMF.pure_map]
      simp only [Option.elim_none, serve_seq, Frame.left_sim, bind_map_left, fixed_seq, value_eq, PMF.pure_bind, claim_eq, wt_eq,
        serve_map, serve_call, Frame.sim, if_pos (h.admits i.served x), fixed_map, mean_map, mean_bind, e', left_values, Option.getD_some,
        mean_pure, serve_pure, fixed_pure]
      refine mean_mono _ fun r _ => ?_
      obtain ⟨_ | π, c'⟩ := r
      · simp only [Option.elim_none, serve_pure, fixed_pure, mean_pure]
        exact H _ _ _ ⟨_, _, _, _, _, _, _, _, rfl, rfl, i.proved rfl s₁ s₂ s₃ i.alike (i.served.cons x) rfl fun w => early_mono F (i.won w) s₁⟩
      simp only [Option.elim_some, fixed_map, mean_map, serve_map, left_values]
      refine F.audit_le Γ g _ c' i.alike fun r b b' j => H _ _ _ ⟨_, _, _, _, _, _, _, _, rfl, rfl,
        i.proved rfl s₁ s₂ s₃ j (i.served.cons x) rfl fun w => w.elim (fun w => early_mono F (i.won w) s₁) fun w => ?_⟩
      obtain ⟨o', c⟩ := i.salts _ w.1
      obtain ⟨l', d, f⟩ := c x.1 (holder_self h.inj _) (by
        cases q : m x with
        | none => exact q
        | some r => rw [q] at e; simp [o'] at e)
      exact ⟨x, _, l', d.trans s₁, f, s₂⟩
  · refine (mean_pure ..).trans_le (.trans ?_ (mean_pure ..).ge)
    have s : n <:+ ⟨.act (.inr (x, y)), ()⟩ :: n := List.suffix_cons ..
    refine H _ _ _ ⟨_, _, _, _, _, _, _, _, rfl, rfl, i.alike, i.served,
      fun x r e => (i.some x r e).imp_right (And.imp (s.subset ·) fun ⟨r, h⟩ => ⟨r, .tail _ h⟩), fun x e r c => i.none x e r (by simpa using c),
      fun x y π e => s.subset (i.acts x y π (by simpa using e)), fun x' y' l' a b => ?_,
      fun t ht => (i.salts t ht).imp_right fun c j o e => (c j o e).mono s, fun w => early_mono F (i.won w) s⟩
    rcases List.suffix_cons_iff.1 a with a | a
    · cases a
      refine told_now F _ (i.none x ?_)
      cases q : m x with
      | none => rfl
      | some r => obtain ⟨r, h⟩ := (i.some x r q).2.2; exact absurd h (b r)
    · exact (i.hits x' y' l' a b).mono s
  · exact p.elim
end Vrf.Symmetric.Many
