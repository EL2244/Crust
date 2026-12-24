import Vrf.Symmetric.Many.Proof.OuterSteps
import Vrf.Symmetric.Proof.SimReal
/-! # The asker in the real world plays the owners -/
noncomputable section
namespace Vrf.Symmetric.Many
open Classical Vrf.Core Function Vrf.Math
open Common hiding right
open Nizk (World own Asker Ask)
open scoped ENNReal
variable {G Z W P K α : Type} {RG : G → Type} {V : Z → Type} (F : Frame RG V W K) {N : ℕ} {rel : F.St → W → Prop}
  (Γ : Nizk.System rel V P K) (g : (c : G ⊕ Z) → Two RG V c) (pk : Fin N → F.PK) (k : Fin N → F.Key)

def datas (i : Fin N) : F.D := F.data g (pk i)
abbrev st (e : Seat F N) : F.St := F.st g (pk e.1) (k e.1) e.2
abbrev wt (e : Seat F N) : W := F.wt g (pk e.1) (k e.1) e.2
theorem noDraw_reads : NoDraw (reads F N pk) := Hop.noDraw_each fun _ => F.plain.1 _
theorem fixed_reads : fixed g (reads F N pk) = .pure (datas F g pk) := by
  rw [Vole.fixed_eq_val g (noDraw_reads F pk), reads, Vole.val_each]; rfl
theorem value_eq (e : Seat F N) : fixed g (left (F.fn (k e.1) <$> F.point (pk e.1) e.2)) = .pure (v F g pk k e) := F.fixed_value g ..
theorem claim_eq (e : Seat F N) : fixed g (left (F.claim (pk e.1) (datas F g pk e.1) e.2 (v F g pk k e))) = .pure (st F g pk k e) :=
  F.fixed_claim g ..
theorem wt_eq (e : Seat F N) : fixed g (left (F.witness (st F g pk k e) (k e.1))) = .pure (wt F g pk k e) := F.fixed_wt g ..
theorem proofs_eq' (e) : proofs F Γ g pk k e = fixed g (own (Γ.prove (st F g pk k e) (wt F g pk k e))) := F.proofs_eq Γ g ..
/-- The requests that were served are honest. -/
def Served (L : List (F.St × W)) : Prop := ∀ y ∈ L, ∃ e, y = (st F g pk k e, wt F g pk k e)
variable {F Γ g pk k} {good : F.Key → Prop}
/-- Good keys that open distinct public keys. -/
structure Fine (F : Frame RG V W K) {rel : F.St → W → Prop} (Γ : Nizk.System rel V P K) (g : (c : G ⊕ Z) → Two RG V c) (pk : Fin N → F.PK)
    (k : Fin N → F.Key) : Prop where
  inj : Injective pk
  valid : ∀ e, rel (st F g pk k e) (wt F g pk k e) ∧ Γ.secret (wt F g pk k e) = F.offset (k e.1)
  same : ∀ s s', Γ.same s s' → s.pk = s'.pk ∧ s.x = s'.x
theorem mem_all {Q : Type} {R : Q → Type} {g : (x : Q) → R x} {n : ℕ} {f : Fin n → Prog Q R α} {u} (h : u ∈ (fixed g (each n f)).support) (i) :
    u i ∈ (fixed g (f i)).support := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    simp only [each_succ, fixed_seq, fixed_pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at h
    obtain ⟨a, ha, w, hw, rfl⟩ := h
    exact Fin.cases ha (fun j => ih hw j) i
theorem Fine.of (h : F.Honest Γ good) (same : ∀ s s', Γ.same s s' → s.pk = s'.pk ∧ s.x = s'.x)
    (y : ∀ i, (pk i, k i) ∈ (fixed g F.keygen).support) (hk : ¬ ((∃ i, ¬ good (k i)) ∨ ¬ Injective pk)) : Fine F Γ g pk k := by
  simp only [not_or, not_exists, not_not] at hk
  exact ⟨hk.2, fun e => (h g).2 (st F g pk k e) _ (hk.1 _) ((h g).1 _ (y e.1)) (F.v_eq g ..) rfl, same⟩
theorem Fine.admits (h : Fine F Γ g pk k) {L} (l : Served F g pk k L) (x) : Γ.Admits L (st F g pk k x) (wt F g pk k x) :=
  ⟨(h.valid x).1, fun _ y hy e => by
    obtain ⟨x', rfl⟩ := l y hy
    obtain rfl : x' = x := Prod.ext (h.inj (h.same _ _ e).1) (h.same _ _ e).2
    rfl⟩
theorem Served.cons {L} (l : Served F g pk k L) (x) : Served F g pk k ((st F g pk k x, wt F g pk k x) :: L) :=
  List.forall_mem_cons.2 ⟨⟨x, rfl⟩, l⟩
variable (F Γ g pk k)
variable (good) (once : Prop) (B : (proving F N Γ).guessing.Player (List (Seat F N)))
theorem real_run (h : Fine F Γ g pk k) (o : once → ∀ g s w, ∃ π, fixed g (Γ.prove s w) = .pure π) {β : Type}
    (p : Prog _ (Two (Two RG V) (proving F N Γ).guessing.Reply) α) (φ : α → (proving F N Γ).guessing.State → PMF β) :
    (fixed g (p.serve (proving F N Γ).guessing.host (pk, k, []))).bind (fun r => φ r.1 r.2) =
    (fixed g (p.serve (Law.nest (asker F N Γ good once).host Γ.realHost) (((datas F g pk, fun _ => none), pk, k, []), []))).bind
      fun r => φ r.1 r.2.1.2 := by
  refine Qrom.Normal.run_eq (fun s t => ∃ l m L, s = (pk, k, l) ∧ t = (((datas F g pk, m), pk, k, l), L) ∧ Served F g pk k L ∧
    ∀ x r, m x = some r → once → (proofs F Γ g pk k x).map (v F g pk k x, ·) = .pure r) ?_ ?_ _ ⟨_, _, _, rfl, rfl, by simp [Served], by simp⟩
  swap
  · rintro a _ _ ⟨l, m, L, rfl, rfl, -⟩; rfl
  rintro c _ _ ⟨l, m, L, rfl, rfl, s, i⟩ ψ ψ' H
  rcases c with c | x | (x | y) | p
  · simp only [Law.nest, asker, serve_map, Frame.up_real, System.host, fixed_map, fixed_call, PMF.pure_map, PMF.pure_bind]
    exact H _ _ _ ⟨_, _, _, rfl, rfl, s, i⟩
  · simp only [Law.nest, asker, serve_map, Frame.up_real, System.host, fixed_map, fixed_pure, PMF.pure_map, PMF.pure_bind]
    exact H _ _ _ ⟨_, _, _, rfl, rfl, s, i⟩
  · refine (congrArg (PMF.bind · ψ) ((fixed_map ..).trans (congrArg _ (fixed_act F Γ g pk k x)))).trans ?_
    have more (r) (e : once → (proofs F Γ g pk k x).map (v F g pk k x, ·) = .pure r) : ∀ x' r', update m x (some r) x' = some r' → once →
        (proofs F Γ g pk k x').map (v F g pk k x', ·) = .pure r' := fun x' r' => by
      by_cases q : x' = x
      · subst q; rw [update_self]; rintro ⟨⟩; exact e
      · rw [update_of_ne q]; exact i x' r'
    simp only [Law.nest, asker, serve_seq, fixed_map, fixed_seq, PMF.bind_map, PMF.bind_bind, serve_pure, fixed_pure, PMF.pure_bind, comp_def]
    cases e : (m x).filter fun _ => once with
    | some r =>
      obtain ⟨e, o'⟩ := Option.filter_eq_some_iff.1 e
      have := congrArg (PMF.bind · fun r => ψ (r, pk, k, ⟨.act (.inl x), r⟩ :: l)) (i x r e (by simpa using o'))
      simp only [PMF.bind_map, PMF.pure_bind, comp_def] at this
      exact this.trans ((H _ _ _ ⟨_, _, _, rfl, rfl, s, more r fun o => i x r e o⟩).trans (by simp only [Option.elim_some, serve_pure, fixed_pure, PMF.pure_bind]))
    | none =>
      simp only [Option.elim_none, serve_seq, Frame.up_real, bind_map_left, fixed_seq, value_eq, PMF.pure_bind, claim_eq, wt_eq,
        serve_map, serve_call, Nizk.System.realHost, if_pos (h.admits s x), fixed_map, PMF.bind_map, comp_def, ← proofs_eq']
      refine bind_congr_support _ fun π hπ => H _ _ _ ⟨_, _, _, rfl, rfl, s.cons x, more _ fun o' => ?_⟩
      obtain ⟨π', n⟩ := o o' (fun z => g (.inr z)) (st F g pk k x) (wt F g pk k x)
      rw [proofs_eq', show fixed g (own _) = _ from (fixed_right ..).trans n] at hπ ⊢
      rw [PMF.pure_map, (PMF.mem_support_pure_iff ..).1 hπ]
  · simp only [Law.nest, asker, serve_map, Frame.up_real, System.host, fixed_map, fixed_pure, PMF.pure_map, PMF.pure_bind]
    exact H _ _ _ ⟨_, _, _, rfl, rfl, s, i⟩
  · exact p.elim
/-- The keys stay. -/
theorem asker_key (c s) : Leaves (fun r => r.2.2.1 = s.2.1 ∧ r.2.2.2.1 = s.2.2.1) ((asker F N Γ good once).host c s) := by
  rcases c with c | x | (x | y) | p
  exacts [by cases c <;> exact fun _ => ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, Hop.leaves_bind (Hop.leaves_true _) fun _ _ => ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, p.elim]
theorem early_le (h : F.Honest Γ good) (same : ∀ s s', Γ.same s s' → s.pk = s'.pk ∧ s.x = s'.x)
    (o : once → ∀ g s w, ∃ π, fixed g (Γ.prove s w) = .pure π) :
    fixed g (((proving F N Γ).guessing.game (shown F N Γ)).run B ()) True ≤ fixed g (Γ.real ((asker F N Γ good once).run B ())) True := by
  have e : Γ.real ((asker F N Γ good once).run B ()) = (keys F N).keygen >>= fun y => reads F N y.1 >>= fun d =>
      (B y.1).serve (Law.nest (asker F N Γ good once).host Γ.realHost) (((d, fun _ => none), y.1, y.2, []), []) >>= fun r =>
        (· ∨ ∃ i, ¬ good (r.2.1.2.2.1 i)) <$> shown F N Γ r.1 r.2.1.2 := by
    rw [Nizk.System.real, Frame.run_nest]
    simp only [asker, serve_seq, Frame.up_real, bind_map_left, serve_pure, LawfulMonad.bind_assoc, pure_bind, serve_map, Functor.map_map,
      _root_.map_bind]
  rw [e, ← mean_ind_true, ← mean_ind_true]
  simp only [Quantum.Code.run, System.game, fixed_seq, fixed_map, mean_bind, mean_map, fixed_reads, mean_pure]
  refine mean_mono _ fun y hy => ?_
  obtain ⟨y, e, hz⟩ : ∃ u : (Fin N → F.PK) × (Fin N → F.Key), y = (fun i => (u.1 i, u.2 i)) ∧ ∀ i, (u.1 i, u.2 i) ∈ (fixed g F.keygen).support :=
    ⟨(_, _), rfl, mem_all hy⟩
  subst e
  by_cases hk' : (∃ i, ¬ good (y.2 i)) ∨ ¬ Injective y.1
  swap
  · have := congrArg (mean · ind) (real_run F Γ g y.1 y.2 good once (.of h same hz hk') o (B y.1) fun w s => fixed g (shown F N Γ w s))
    simp only [mean_bind] at this
    exact this.trans_le (mean_mono _ fun _ _ => mean_mono _ fun _ _ => ind_mono .inl)
  refine (mean_le_one fun _ => mean_le_one ind_le_one).trans (one_le_mean fun r hr => ?_)
  erw [Law.serve_serve, fixed_map] at hr
  obtain ⟨r', hr', rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  obtain ⟨a, b⟩ := fixed_leaves g (Nizk.leaves_served (Nizk.leaves_serve (Inv := fun s => s.2.1 = y.1 ∧ s.2.2.1 = y.2)
    (fun c s e => Nizk.leaves_mono (asker_key F Γ good once c s) fun _ e' => ⟨e'.1.trans e.1, e'.2.trans e.2⟩) (B y.1) ⟨rfl, rfl⟩) _ _) r' hr'
  refine ((congrArg (mean · _) (fixed_shown F Γ g ..)).trans (mean_pure ..)).ge.trans' (ind_pos ?_).ge
  exact hk'.elim (fun c => .inr (b ▸ c)) fun c => .inl (.inr (a ▸ c))
end Vrf.Symmetric.Many
