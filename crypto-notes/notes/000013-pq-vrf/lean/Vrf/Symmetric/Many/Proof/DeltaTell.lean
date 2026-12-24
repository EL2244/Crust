import Vrf.Symmetric.Many.Proof.DeltaVerdict
import Vrf.Symmetric.Secret.Proof.DeltaTell
/-! # The teller plays the lister's game, with no log and no checks -/
noncomputable section
namespace Vrf.Symmetric.Many
open Classical Vrf.Core Function
open Vrf.Math hiding val
open Vole hiding fixed_map fixed_bind
open Quantum (Code Tabled)
open Quantum.Borrow (past)
open Common hiding right
open Nizk (World own Asker Ask)
open scoped ENNReal
variable {G Z W P P' K α : Type} {RG : G → Type} {V : Z → Type} (F : Frame RG V W K) {N : ℕ} {rel rel' : F.St → W → Prop}
  (Γ : Nizk.System rel V P K) (T : Watch V F.St P) (g : (c : G ⊕ Z) → Two RG V c) (once : Prop) (y₀ : F.Val) (φ : Prop → Prop)
def owner : (c : _) → (Fin N → F.PK) × (Fin N → F.Key) → World RG V (Two (Two RG V) (F.keyed.testedAny N).Reply c × (Fin N → F.PK) × (Fin N → F.Key)) := (F.keyed.testedAny N).bare.host
theorem left_owner (p : World RG V α) (s) : (left p).serve (owner F (N := N)) s = (·, s) <$> p := by
  rw [left, serve_via]; exact (serve_still call p s).trans (by rw [via_self])
theorem faked_serve {Q Q' σ : Type} {A : Q → Type} {A' : Q' → Type} (rc : P → P') {up up' value value'} {H : (c : Q) → σ → Prog Q' A' (A c × σ)} {t}
    (h : ∀ c, (up c).serve H t = (·, t) <$> up' c) (h' : value.serve H t = (·, t) <$> value') (x s) :
    (faked F N Γ rc once up value x s).serve H t = (·, t) <$> faked F N Γ rc once up' value' x s := by
  have l {β} (p : World RG V β) : (p.via up).serve H t = (·, t) <$> p.via up' := by
    induction p using Prog.induction_do with
    | hp a => rfl
    | hs _ d k ih => simp only [via_bind, via_sample, serve_seq, serve_sample, bind_map_left, ih, _root_.map_bind]
    | hc c k ih => simp only [via_bind, via_call, serve_seq, h, bind_map_left, ih, _root_.map_bind]
  unfold faked
  cases (s.2.2.1 x).filter fun _ => once
  · simp only [Option.elim_none, serve_map, serve_seq, h', l, bind_map_left, serve_pure, _root_.map_bind, map_pure]
  · rfl
abbrev below₂ : (x : _) → Listing F Γ N → World RG V (Two (Two RG V) (proving F N Γ).guessing.Reply x × Listing F Γ N) :=
  Law.nest (lister F N Γ T once y₀).host (keys F N).values.guessing.host
theorem through (p : World RG V α) (pk d m c a k n) {ψ : α × Listing F Γ N → ℝ≥0∞} {χ : α → ℝ≥0∞}
    (h : ∀ r a n, ψ (r, (pk, d, m, c, a), pk, k, n) ≤ χ r) :
    mean (fixed g ((left p).serve (below₂ F (N := N) Γ T once y₀) ((pk, d, m, c, a), pk, k, n))) ψ ≤ mean (fixed g (p.via (F.patch Γ c))) χ := by
  rw [left]
  induction p using Prog.induction_do generalizing a n with
  | hp r => exact (mean_pure ..).trans_le ((h ..).trans (mean_pure ..).ge)
  | hs _ l f ih =>
    simp only [via_bind, via_sample, serve_seq, serve_sample, bind_map_left, fixed_seq, fixed_sample, mean_bind]
    exact mean_mono _ fun b _ => ih b a n
  | hc x f ih =>
    simp only [via_bind, via_call, serve_seq, serve_call, fixed_seq, mean_bind]
    rcases x with x | z
    · exact (mean_pure ..).trans_le ((ih _ a n).trans (Eq.ge (mean_pure ..)))
    simp only [below₂, Law.nest, lister, serve_seq, left_values, serve_map, fixed_map, mean_map]
    erw [hand]
    simp only [pure_bind, fixed_map, mean_map, Frame.query, Frame.patch]
    exact mean_mono _ fun _ _ => ih _ _ _
variable [Nonempty F.D] [Nonempty F.H] [Nonempty F.X] (Γ' : Nizk.System rel' V P' K) (J : Subjects V F.St) (rc : P → P') (pk : Fin N → F.PK) (k : Fin N → F.Key)
abbrev Telling (N : ℕ) := Mimic F N Γ × (Fin N → F.PK) × (Fin N → F.Key)
def renaming' (c) (s : Held F N × Listing F Γ N) : PMF (Two (Two RG V) (proving F N Γ').guessing.Reply c × Held F N × Listing F Γ N) :=
  fixed g (Law.nest (renamer F N Γ Γ' J rc).host (below₂ F (N := N) Γ T once y₀) c s)
def telling' (c) (s : Telling F Γ N) : PMF (Two (Two RG V) (proving F N Γ').guessing.Reply c × Telling F Γ N) :=
  fixed g (Law.nest (teller F N Γ' Γ J rc once y₀).host (owner F (N := N)) c s)
def Joined (s : Held F N × Listing F Γ N) (t : Telling F Γ N) : Prop := ∃ m c a n, s = ((pk, datas F g pk), (pk, datas F g pk, m, c, a), pk, k, n) ∧
  t = ((pk, datas F g pk, m, c), pk, k) ∧ ∀ x r, m x = some r → r.1 = v F g pk k x
theorem tell_step (c s t) (j : Joined F Γ g pk k s t) (ψ ψ' : _ → ℝ≥0∞) (H : ∀ r s' t', Joined F Γ g pk k s' t' → ψ (r, s') ≤ ψ' (r, t')) :
    mean (renaming' F Γ T g once y₀ Γ' J rc c s) ψ ≤ mean (telling' F Γ g once y₀ Γ' J rc c t) ψ' := by
  obtain ⟨m, c₀, a, n, rfl, rfl, i⟩ := j
  rcases c with c | x | (x | y) | p
  · simp only [renaming', telling', Law.nest, renamer, teller, serve_map, left_owner, fixed_map, mean_map]
    refine through F Γ T g once y₀ _ _ _ _ _ _ _ _ fun r a n => ?_
    exact H _ _ _ ⟨_, _, _, _, rfl, rfl, i⟩
  · refine (mean_pure ..).trans_le (.trans ?_ (mean_pure ..).ge); exact H _ _ _ ⟨_, _, _, _, rfl, rfl, i⟩
  · refine .trans ?_ ((congrArg (fun p => mean (fixed g (_ <$> p)) ψ') (faked_serve F Γ once rc (up' := call) (value' := (keys F N).value pk k x)
      (fun c => left_owner F _ _) (by simp only [serve_map, right, via_call, serve_call, owner, System.bare, Functor.map_map]; rfl) x _)).trans
      ((congrArg (mean · _) ((fixed_map ..).trans (congrArg _ (fixed_map ..)))).trans ((mean_map ..).trans (mean_map ..)))).ge
    simp only [renaming', Law.nest, renamer, faked, serve_map, right, via_call, serve_call, fixed_map, mean_map, below₂, lister, via_self]
    cases e : (m x).filter fun _ => once with
    | some r =>
      simp only [Option.elim_some, serve_pure, fixed_pure, mean_pure]
      exact H _ _ _ ⟨_, _, _, _, rfl, rfl, i⟩
    | none =>
      obtain ⟨n', e'⟩ : ∃ n', fixed g (((m x).elim (call (R := Two (Two RG V) (keys F N).values.guessing.Reply) (.inr (.output x)))
          (pure <| some ·.1)).serve (keys F N).values.guessing.host (pk, k, n)) = .pure (some (v F g pk k x), pk, k, n') := by
        cases q : m x with
        | some r => exact ⟨n, by rw [← i x r q]; rfl⟩
        | none => exact ⟨_, by simp only [Option.elim_none, serve_call, System.host, fixed_map, value_eq, PMF.pure_map]; rfl⟩
      simp only [Option.elim_none, serve_seq, bind_map_left, fixed_seq, e', PMF.pure_bind, left_values, Option.getD_some, claim_eq,
        mean_bind, serve_call, fixed_map, value_eq, PMF.pure_map, serve_pure, fixed_pure, mean_pure, mean_map]
      refine mean_mono _ fun r _ => ?_
      have more (π) : ∀ x' r', update m x (some (v F g pk k x, π)) x' = some r' → r'.1 = v F g pk k x' := fun x' r' => by
        by_cases q : x' = x
        · subst q; rw [update_self]; rintro ⟨⟩; rfl
        · rw [update_of_ne q]; exact i x' r'
      obtain ⟨_ | π, c'⟩ := r
      · simp only [Option.elim_none, serve_pure, fixed_pure, mean_pure]
        exact H _ _ _ ⟨_, _, _, _, rfl, rfl, more _⟩
      simp only [Option.elim_some, fixed_map, mean_map, serve_map, left_values]
      refine mean_le _ fun u hu => ?_
      obtain ⟨b, _, l⟩ := u
      obtain rfl := fixed_leaves g (F.audit_keeps Γ _ c' a) _ hu
      exact H _ _ _ ⟨_, _, _, _, rfl, rfl, more _⟩
  · refine (mean_pure ..).trans_le (.trans ?_ (mean_pure ..).ge); exact H _ _ _ ⟨_, _, _, _, rfl, rfl, i⟩
  · exact p.elim
theorem tell_le (h0 : ∀ z, Γ.set Γ.start z = none) (B : (proving F N Γ').guessing.Player (Prop × List (Seat F N))) :
    fixed g (((keys F N).values.guessing.game fun w _ => pure (φ w.1)).run ((lister₂ F Γ T once y₀).run ((renamer₂ F Γ Γ' J rc).run B)) ()) True ≤
      fixed g (φ <$> (F.keyed.testedAny N).bare.run ((teller F N Γ' Γ J rc once y₀).run B) ()) True := by
  rw [← mean_ind_true, ← mean_ind_true, fixed_map, mean_map]
  refine ((congrArg (mean · _) ((congrArg (fixed g) (bind_map_left ..)).trans (fixed_seq ..))).trans (mean_bind ..)).trans_le
    (.trans (mean_mono _ fun (y : (Fin N → F.PK) × (Fin N → F.Key)) _ => ?_)
      ((congrArg (mean · _) ((congrArg (fixed g) (bind_map_left ..)).trans (fixed_seq ..))).trans (mean_bind ..)).ge)
  change mean (fixed g (((lister₂ F Γ T once y₀).run ((renamer₂ F Γ Γ' J rc).run B) y.1).serve (keys F N).values.guessing.host (y.1, y.2, []) >>=
    fun r => pure (φ r.1.1))) ind ≤ mean (fixed g (((teller F N Γ' Γ J rc once y₀).run B y.1).serve (owner F (N := N)) (y.1, y.2) >>= fun r => pure r.1)) _
  have e : fixed g (((lister₂ F Γ T once y₀).first y.1).serve (keys F N).values.guessing.host (y.1, y.2, [])) =
      .pure ((y.1, y.1, datas F g y.1, fun _ => none, Γ.start, []), y.1, y.2, []) := by
    simp only [lister₂, lister, serve_seq, left_values, bind_map_left, fixed_seq, fixed_reads, PMF.pure_bind]; rfl
  have e' : fixed g (((teller F N Γ' Γ J rc once y₀).first y.1).serve (owner F (N := N)) (y.1, y.2)) =
      .pure ((y.1, y.1, datas F g y.1, fun _ => none, Γ.start), y.1, y.2) := by
    refine (congrArg (fixed g) ((serve_seq ..).trans (congrArg (· >>= _) (left_owner F ..)))).trans ?_
    rw [bind_map_left, fixed_seq, fixed_reads, PMF.pure_bind]; rfl
  rw [Frame.run_nest, Frame.run_nest, LawfulMonad.bind_assoc, LawfulMonad.bind_assoc, fixed_seq, fixed_seq, e, e', PMF.pure_bind, PMF.pure_bind,
    LawfulMonad.bind_assoc, LawfulMonad.bind_assoc]
  refine le_of_eq_of_le (congrArg (fun p => mean (fixed g (p >>= _)) _) (Frame.run_nest ..)) ?_
  rw [LawfulMonad.bind_assoc, fixed_seq, mean_bind]
  refine le_of_eq_of_le ((congrArg (fun p => mean (fixed g p) _) (serve_map ..)).trans ((congrArg (mean · _) (fixed_map ..)).trans (mean_map ..)))
    ((through F Γ T g once y₀ (reads F N y.1) _ _ _ _ _ _ _ (χ := fun d => if d = datas F g y.1 then _ else ⊤) fun d a n => ?_).trans
      (by rw [F.patch_start Γ h0, fixed_reads, mean_pure, if_pos rfl]))
  split_ifs with hd
  swap; exact le_top
  subst hd
  rw [LawfulMonad.bind_assoc, fixed_seq, fixed_seq, mean_bind, mean_bind, Qrom.Normal.fixed_serve, Qrom.Normal.fixed_serve]
  refine Qrom.Normal.run_le (h := renaming' F Γ T g once y₀ Γ' J rc) (h' := telling' F Γ g once y₀ Γ' J rc) (Joined F Γ g y.1 y.2) (fun _ => False)
    (fun _ _ h => h.elim) (fun c s t j ψ ψ' H _ => tell_step F Γ T g once y₀ Γ' J rc _ _ c s t j ψ ψ' H) (fun _ _ h => h.elim)
    (fun w s t _ => le_of_le_of_eq (mean_le _ fun r hr => ind_mono ?_) (mean_pure w.1 fun a => ind (φ a)).symm) _ ⟨_, _, _, _, rfl, rfl, by simp⟩
  refine fixed_leaves g (P := (· → φ w.1)) ?_ r hr
  change Leaves _ (((lister₂ F Γ T once y₀).last w s.2.1).serve (keys F N).values.guessing.host s.2.2 >>= fun r => pure (φ r.1.1))
  exact Hop.leaves_bind (Nizk.leaves_served (A := fun r : Prop × List (Fin N × K) => r.1 = w.1) (Hop.leaves_map _ fun _ => rfl) _ _)
    fun r (e : r.1.1 = w.1) (h : φ r.1.1) => e ▸ h
end Vrf.Symmetric.Many
