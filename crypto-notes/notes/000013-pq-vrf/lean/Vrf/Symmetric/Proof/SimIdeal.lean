import Vrf.Symmetric.Proof.SimReal
/-! # The lister plays the simulated world from values alone -/
noncomputable section
namespace Vrf.Symmetric.Frame
open Classical Vrf.Core Function Vrf.Math
open Common hiding right
open Nizk (World own Asker Ask Trier Try)
open scoped ENNReal
variable {G Z W P K α : Type} {RG : G → Type} {V : Z → Type} (F : Frame RG V W K) {rel : F.St → W → Prop}
  (Γ : Nizk.System rel V P K) (T : Watch V F.St P) (g : (c : G ⊕ Z) → Two RG V c) (pk : F.PK) (k : F.Key)

abbrev Notes := F.keyed.values.guessing.Log
/-- The guess (x, y) came before any request for x. -/
def Told (l : F.Notes) (x : F.In) (y : F.Val) : Prop := ∃ l', ⟨.act (.inr (x, y)), ()⟩ :: l' <:+ l ∧ System.Fresh l' x
variable {F} in
theorem Told.mono {l l' x y} (h : F.Told l x y) (s : l <:+ l') : F.Told l' x y := h.imp fun _ h => ⟨h.1.trans s, h.2⟩
theorem told_now {l : F.Notes} {x} (y) (h : ∀ r, ⟨.output x, r⟩ ∉ l) : F.Told (⟨.act (.inr (x, y)), ()⟩ :: l) x y :=
  ⟨l, List.suffix_rfl, fun ⟨_, _, o⟩ => o, h⟩
theorem early_mono {l l' : F.Notes} (h : F.keyed.Early l) (s : l <:+ l') : F.keyed.Early l' :=
  let ⟨x, y, m, a, b, c⟩ := h; ⟨x, y, m, a.trans s, b, s.subset c⟩
theorem left_values (p : World RG V α) (s) : (left p).serve F.keyed.values.guessing.host s = (·, s) <$> p := by
  rw [left, serve_via]; exact (serve_still call p s).trans (by rw [via_self])
def handed (ts : List F.St) (l : F.Notes) : F.Notes := ts.foldl (fun l t => ⟨.act (.inr (t.x, t.y)), ()⟩ :: l) l
theorem hand (ts : List F.St) (l) : (ts.foldr (fun (t : F.St) w => do
      right (R := Two RG V) (call (R := F.keyed.values.guessing.Reply) (.act (.inr (t.x, t.y)))); w) (pure ())).serve
    F.keyed.values.guessing.host (pk, k, l) = pure ((), pk, k, F.handed ts l) := by
  induction ts generalizing l with
  | nil => rfl
  | cons t ts ih => exact ih _
theorem handed_spec (ts : List F.St) (l) : l <:+ F.handed ts l ∧ (∀ x r, ⟨.output x, r⟩ ∈ F.handed ts l → ⟨.output x, r⟩ ∈ l) ∧
    ∀ t ∈ ts, (∀ r, ⟨.output t.x, r⟩ ∉ l) → F.Told (F.handed ts l) t.x t.y := by
  induction ts generalizing l with
  | nil => exact ⟨List.suffix_rfl, fun _ _ => id, by simp⟩
  | cons t ts ih =>
    obtain ⟨a, b, c⟩ := ih (⟨.act (.inr (t.x, t.y)), ()⟩ :: l)
    refine ⟨(List.suffix_cons ..).trans a, fun x r h => by simpa using b x r h, List.forall_mem_cons.2 ⟨fun h => (F.told_now _ h).mono a,
      fun t' m h => c t' m fun r => by simpa using h r⟩⟩
def asked (w : List F.In) (l : F.Notes) : F.Notes := w.foldl (fun l x => ⟨.output x, some (F.v g pk k x)⟩ :: l) l
theorem ask_all (w : List F.In) (l) : fixed g ((w.foldr (fun x w => do
      let _ ← right (R := Two RG V) (call (R := F.keyed.values.guessing.Reply) (.output x)); w) (pure ())).serve
    F.keyed.values.guessing.host (pk, k, l)) = .pure ((), pk, k, F.asked g pk k w l) := by
  induction w generalizing l with
  | nil => rfl
  | cons x w ih =>
    simp only [List.foldr_cons, right, via_call, serve_seq, serve_call, System.host, fixed_seq, fixed_map, fixed_value, PMF.pure_map,
      PMF.pure_bind]
    exact ih _
theorem asked_spec (w : List F.In) (l) : l <:+ F.asked g pk k w l ∧ ∀ x ∈ w, ⟨.output x, some (F.v g pk k x)⟩ ∈ F.asked g pk k w l := by
  induction w generalizing l with
  | nil => exact ⟨List.suffix_rfl, by simp⟩
  | cons x w ih => exact ⟨(List.suffix_cons ..).trans (ih _).1, List.forall_mem_cons.2 ⟨(ih _).1.subset List.mem_cons_self, (ih _).2⟩⟩
theorem fixed_query (z t) : ∃ y, ∀ a, fixed g (F.query Γ z (t, a)) = .pure (y, t, ⟨z, y⟩ :: a) := by
  unfold query Nizk.System.patched
  cases e : Γ.set t z with
  | none => exact ⟨g (.inr z), fun a => by simp [e, PMF.pure_map]⟩
  | some y => exact ⟨y, fun a => by simp only [e]; rfl⟩
variable {F Γ} in
theorem Alike.cons {a a'} (h : F.Alike Γ a a') (z) : F.Alike Γ (z :: a) (z :: a') := fun u => by rw [List.flatMap_cons, List.flatMap_cons, h]
theorem audit_le (p : Prog Z V α) (t) {a a'} (h : F.Alike Γ a a') {φ φ'} (H : ∀ r b b', F.Alike Γ b b' → φ (r, t, b) ≤ φ' (r, t, b')) :
    mean (fixed g (p.serve (F.query Γ) (t, a))) φ ≤ mean (fixed g (p.serve (F.query Γ) (t, a'))) φ' := by
  rw [Qrom.Normal.fixed_serve, Qrom.Normal.fixed_serve]
  refine Qrom.Normal.run_le (fun s s' => s.1 = t ∧ s'.1 = t ∧ F.Alike Γ s.2 s'.2) (fun _ => False) (fun _ _ h => h.elim) ?_
    (fun _ _ h => h.elim) ?_ p ⟨rfl, rfl, h⟩
  · rintro z ⟨_, b⟩ ⟨_, b'⟩ ⟨rfl, rfl, j⟩ ψ ψ' H -
    obtain ⟨y, e⟩ := F.fixed_query Γ g z _
    rw [e, e, mean_pure, mean_pure]; exact H _ _ _ ⟨rfl, rfl, j.cons _⟩
  · rintro r ⟨_, b⟩ ⟨_, b'⟩ ⟨rfl, rfl, j⟩; exact H r b b' j

variable (once : Prop)
structure Link (l : (F.proving Γ).guessing.Log) (m : F.Memo (P := P)) (u : List F.St × List F.St × Prop) (L : List (F.St × W))
    (a a' : Nizk.Log V) (n : F.Notes) : Prop where
  (alike : F.Alike Γ a a') (served : F.Served g pk k L)
  some : ∀ x r, m x = some r → r.1 = F.v g pk k x ∧ ⟨.output x, .some (F.v g pk k x)⟩ ∈ n ∧ ∃ r, ⟨.act (.inl x), r⟩ ∈ l
  none : ∀ x, m x = none → ∀ r, ⟨.output x, r⟩ ∉ n
  acts : ∀ x y π, ⟨.act (.inl x), (y, π)⟩ ∈ l → ⟨.output x, .some y⟩ ∈ n
  hits : ∀ x y l', ⟨.act (.inr (x, y)), ()⟩ :: l' <:+ l → (∀ r, ⟨.act (.inl x), r⟩ ∉ l') → F.Told n x y
  salts : ∀ s ∈ u.1, once ∧ (m s.x = .none → F.Told n s.x s.y)
  won : u.2.2 → F.keyed.Early n
variable {F Γ g pk k once} {l m u L a a' n} (i : F.Link Γ g pk k once l m u L a a' n)
include i
/-- A request for a proof of x is answered by r. -/
theorem Link.proved {x r n' u' L' b b'} (hr : r.1 = F.v g pk k x) (s : n <:+ n') (o : ⟨.output x, .some (F.v g pk k x)⟩ ∈ n')
    (new : ∀ x' r, x' ≠ x → ⟨.output x', r⟩ ∈ n' → ⟨.output x', r⟩ ∈ n) (alike : F.Alike Γ b b') (served : F.Served g pk k L')
    (e : u'.1 = u.1) (won : u'.2.2 → F.keyed.Early n') :
    F.Link Γ g pk k once (⟨.act (.inl x), r⟩ :: l) (update m x (.some r)) u' L' b b' n' where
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
  salts t h := (i.salts t (e ▸ h)).imp_right fun c z => (c (by
    by_cases q : t.x = x
    · rw [q, update_self] at z; cases z
    · rwa [update_of_ne q] at z)).mono s
  won := won
omit i
variable (F Γ g pk k once) (good : F.Key → Prop) (y₀ : F.Val)
abbrev Asking := ((F.D × F.Memo (P := P)) × (F.proving Γ).guessing.State) × F.Sim Γ
abbrev Listing := (F.PK × F.D × F.Memo (P := P) × Γ.σ × Nizk.Log V) × F.keyed.values.guessing.State
def asking (c) (s : F.Asking Γ) : PMF (Two (Two RG V) (F.proving Γ).guessing.Reply c × F.Asking Γ) :=
  fixed g (Law.nest (F.asker Γ good once).host (F.sim Γ T) c s)
def listing (c) (s : F.Listing Γ) : PMF (Two (Two RG V) (F.proving Γ).guessing.Reply c × F.Listing Γ) :=
  fixed g (Law.nest (F.lister Γ T once y₀).host F.keyed.values.guessing.host c s)
def Tied (s : F.Asking Γ) (t : F.Listing Γ) : Prop :=
  ∃ l m u L c a a' n, s = (((F.data g pk, m), pk, k, l), u, L, c, a) ∧ t = ((pk, F.data g pk, m, c, a'), pk, k, n) ∧
    F.Link Γ g pk k once l m u L a a' n
theorem ideal_step (h : Fine F Γ g pk k) (o : ¬ once → ∀ z, T.salted z = []) (c s t) (j : F.Tied Γ g pk k once s t)
    (φ φ' : _ → ℝ≥0∞) (H : ∀ r s' t', F.Tied Γ g pk k once s' t' → φ (r, s') ≤ φ' (r, t')) :
    mean (F.asking Γ T g once good c s) φ ≤ mean (F.listing Γ T g once y₀ c t) φ' := by
  obtain ⟨l, m, u, L, c₀, a, a', n, rfl, rfl, i⟩ := j
  rcases c with (c | z) | x | (x | ⟨x, y⟩) | p
  · refine (mean_pure ..).trans_le (.trans ?_ (mean_pure ..).ge); exact H _ _ _ ⟨_, _, _, _, _, _, _, _, rfl, rfl, i⟩
  · obtain ⟨y, e⟩ := F.fixed_query Γ g z c₀
    obtain ⟨s₁, s₂, s₃⟩ := F.handed_spec (T.salted z) n
    simp only [asking, listing, Law.nest, asker, lister, System.host, up, via_map, via_call, serve_map, serve_call, sim, fixed_map, e, PMF.pure_map, mean_pure,
      serve_seq, left_values]
    erw [hand]
    simp only [pure_bind, fixed_map, e, PMF.pure_map, mean_pure]
    refine H _ _ _ ⟨_, _, _, _, _, _, _, _, rfl, rfl, i.alike.cons _, i.served,
      fun x r e => (i.some x r e).imp_right (And.imp_left (s₁.subset ·)), fun x e r c => i.none x e r (s₂ x r c),
      fun x y π e => s₁.subset (i.acts x y π e), fun x y l' a b => (i.hits x y l' a b).mono s₁, fun s hs => ?_, fun w => F.early_mono (i.won w) s₁⟩
    rcases List.mem_append.1 hs with hs | hs
    · exact ⟨by_contra fun c => by simp [o c] at hs, fun e => s₃ s hs (i.none _ e)⟩
    · exact (i.salts s hs).imp_right fun c e => (c e).mono s₁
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
      obtain ⟨n', e', s₁, s₂, s₃⟩ : ∃ n', fixed g (((m x).elim (right (R := Two RG V) (call (R := F.keyed.values.guessing.Reply) (.output x)))
          (pure <| some ·.1)).serve F.keyed.values.guessing.host (pk, k, n)) = .pure (some (F.v g pk k x), pk, k, n') ∧ n <:+ n' ∧
          ⟨.output x, .some (F.v g pk k x)⟩ ∈ n' ∧ ∀ x' r, x' ≠ x → ⟨.output x', r⟩ ∈ n' → ⟨.output x', r⟩ ∈ n := by
        cases q : m x with
        | some r => exact ⟨n, by rw [← (i.some x r q).1]; rfl, List.suffix_rfl, (i.some x r q).2.1, fun _ _ _ => id⟩
        | none =>
          refine ⟨_, ?_, List.suffix_cons .., List.mem_cons_self, fun x' r d c => (List.mem_cons.1 c).resolve_left fun c => d (by cases c; rfl)⟩
          simp only [Option.elim_none, right, via_call, serve_call, System.host, fixed_map, fixed_value, PMF.pure_map]
      simp only [Option.elim_none, serve_seq, left_sim, bind_map_left, fixed_seq, fixed_value, PMF.pure_bind, fixed_claim, fixed_wt,
        serve_map, serve_call, sim, if_pos (h.admits i.served x), fixed_map, mean_map, mean_bind, e', left_values, Option.getD_some,
        mean_pure, serve_pure, fixed_pure]
      refine mean_mono _ fun r _ => ?_
      obtain ⟨_ | π, c'⟩ := r
      · simp only [Option.elim_none, serve_pure, fixed_pure, mean_pure]
        exact H _ _ _ ⟨_, _, _, _, _, _, _, _, rfl, rfl, i.proved rfl s₁ s₂ s₃ i.alike (i.served.cons x) rfl fun w => F.early_mono (i.won w) s₁⟩
      simp only [Option.elim_some, fixed_map, mean_map, serve_map, left_values]
      refine F.audit_le Γ g _ c' i.alike fun r b b' j => H _ _ _ ⟨_, _, _, _, _, _, _, _, rfl, rfl,
        i.proved rfl s₁ s₂ s₃ j (i.served.cons x) rfl fun w => w.elim (fun w => F.early_mono (i.won w) s₁) fun w => ?_⟩
      obtain ⟨o', c⟩ := i.salts _ w.1
      obtain ⟨l', d, f⟩ := c (by
        cases q : m x with
        | none => exact q
        | some r => rw [q] at e; simp [o'] at e)
      exact ⟨x, _, l', d.trans s₁, f, s₂⟩
  · refine (mean_pure ..).trans_le (.trans ?_ (mean_pure ..).ge)
    have s : n <:+ ⟨.act (.inr (x, y)), ()⟩ :: n := List.suffix_cons ..
    refine H _ _ _ ⟨_, _, _, _, _, _, _, _, rfl, rfl, i.alike, i.served,
      fun x r e => (i.some x r e).imp_right (And.imp (s.subset ·) fun ⟨r, h⟩ => ⟨r, .tail _ h⟩), fun x e r c => i.none x e r (by simpa using c),
      fun x y π e => s.subset (i.acts x y π (by simpa using e)), fun x' y' l' a b => ?_,
      fun t ht => (i.salts t ht).imp_right fun c e => (c e).mono s, fun w => F.early_mono (i.won w) s⟩
    rcases List.suffix_cons_iff.1 a with a | a
    · cases a
      refine F.told_now _ (i.none x ?_)
      cases q : m x with
      | none => rfl
      | some r => obtain ⟨r, h⟩ := (i.some x r q).2.2; exact absurd h (b r)
    · exact (i.hits x' y' l' a b).mono s
  · exact p.elim
end Vrf.Symmetric.Frame
