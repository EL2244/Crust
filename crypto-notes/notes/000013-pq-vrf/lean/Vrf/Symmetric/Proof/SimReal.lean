import Vrf.Symmetric.Proof.SimHosts
import Vrf.Vole.Proof.Val
/-! # The asker in the real world plays the owner -/
noncomputable section
namespace Vrf.Symmetric.Frame
open Classical Vrf.Core Function Vrf.Math
open Common hiding right
open Nizk (World own Asker Ask Trier Try)
open scoped ENNReal
variable {G Z W P K α : Type} {RG : G → Type} {V : Z → Type} (F : Frame RG V W K) {rel : F.St → W → Prop}
  (Γ : Nizk.System rel V P K) (g : (c : G ⊕ Z) → Two RG V c) (pk : F.PK) (k : F.Key)

theorem run_nest {I J Q Q' Q'' β γ τ : Type} {R : Q → Type} {R' : Q' → Type} {R'' : Q'' → Type} (c : Quantum.Code I R β J R' γ)
    (B : I → Prog Q R β) (j : J) (H : (x : Q') → τ → Prog Q'' R'' (R' x × τ)) (u : τ) : (c.run B j).serve H u = (c.first j).serve H u >>= fun y =>
      (B y.1.1).serve (Law.nest c.host H) (y.1.2, y.2) >>= fun r => (c.last r.1 r.2.1).serve H r.2.2 := by
  simp only [Quantum.Code.run, serve_seq, Law.serve_serve, bind_map_left]
/-- What is read for pk, and the honest statement and witness at x. -/
def data : F.D := Vole.val g (F.read pk)
def st (x : F.In) : F.St := ⟨pk, x, F.v g pk k x, F.data g pk, Vole.val (fun c => g (.inl c)) (F.point pk x),
  Vole.val (fun c => g (.inl c)) (F.extra pk x (F.v g pk k x))⟩
def wt (x : F.In) : W := Vole.val (fun c => g (.inl c)) (F.witness (F.st g pk k x) k)
theorem fixed_read : fixed g (F.read pk) = .pure (F.data g pk) := Vole.fixed_eq_val g (F.plain.1 pk)
theorem fixed_claim (x) : fixed g (left (F.claim pk (F.data g pk) x (F.v g pk k x))) = .pure (F.st g pk k x) := by
  simp only [claim, fixed_left, fixed_seq, Vole.fixed_eq_val _ (F.plain.2.1 pk x), Vole.fixed_eq_val _ (F.plain.2.2.1 pk x _),
    PMF.pure_bind, fixed_pure]; rfl
theorem fixed_wt (x) : fixed g (left (F.witness (F.st g pk k x) k)) = .pure (F.wt g pk k x) := by
  rw [fixed_left, Vole.fixed_eq_val _ (F.plain.2.2.2 _ k)]; rfl
theorem proofs_eq (x) : F.proofs Γ g pk k x = fixed g (own (Γ.prove (F.st g pk k x) (F.wt g pk k x))) := by
  have : fixed g (F.stmt pk x (F.v g pk k x)) = .pure (F.st g pk k x) := by
    simp only [stmt, fixed_seq, fixed_read, PMF.pure_bind, fixed_left, Vole.fixed_eq_val _ (F.plain.2.1 pk x),
      Vole.fixed_eq_val _ (F.plain.2.2.1 pk x _), fixed_pure]; rfl
  rw [proofs, fixed_seq, this, PMF.pure_bind, fixed_seq, fixed_wt, PMF.pure_bind]
theorem v_eq (x) : F.v g pk k x = F.fn k (F.st g pk k x).h := by
  have := F.fixed_value g pk k x
  rw [fixed_left, fixed_map, Vole.fixed_eq_val _ (F.plain.2.1 pk x), PMF.pure_map] at this
  exact (Qrom.Normal.pure_inj this).symm
/-- The requests that were served are honest. -/
def Served (L : List (F.St × W)) : Prop := ∀ y ∈ L, y = (F.st g pk k y.1.x, F.wt g pk k y.1.x)
variable {F Γ g pk k} {good : F.Key → Prop}
/-- A good key that opens pk. -/
structure Fine (F : Frame RG V W K) {rel : F.St → W → Prop} (Γ : Nizk.System rel V P K) (g : (c : G ⊕ Z) → Two RG V c) (pk : F.PK)
    (k : F.Key) : Prop where
  valid : ∀ x, rel (F.st g pk k x) (F.wt g pk k x) ∧ Γ.secret (F.wt g pk k x) = F.offset k
  same : ∀ s s', Γ.same s s' → s.x = s'.x
theorem Fine.of (h : F.Honest Γ good) (same : ∀ s s', Γ.same s s' → s.x = s'.x) (y : (pk, k) ∈ (fixed g F.keygen).support) (hk : good k) :
    Fine F Γ g pk k := ⟨fun x => (h g).2 (F.st g pk k x) k hk ((h g).1 _ y) (F.v_eq g pk k x) rfl, same⟩
theorem Fine.admits (h : Fine F Γ g pk k) {L} (l : F.Served g pk k L) (x) : Γ.Admits L (F.st g pk k x) (F.wt g pk k x) :=
  ⟨(h.valid x).1, fun _ y hy e => by rw [l y hy, h.same _ _ e]; rfl⟩
theorem Served.cons {L} (l : F.Served g pk k L) (x) : F.Served g pk k ((F.st g pk k x, F.wt g pk k x) :: L) :=
  List.forall_mem_cons.2 ⟨rfl, l⟩
variable (F Γ g pk k)
variable (good) (once : Prop) (B : (F.proving Γ).guessing.Player (List F.In))
theorem real_run (h : Fine F Γ g pk k) (o : once → ∀ g s w, ∃ π, fixed g (Γ.prove s w) = .pure π) {β : Type}
    (p : Prog _ (Two (Two RG V) (F.proving Γ).guessing.Reply) α) (φ : α → (F.proving Γ).guessing.State → PMF β) :
    (fixed g (p.serve (F.proving Γ).guessing.host (pk, k, []))).bind (fun r => φ r.1 r.2) =
    (fixed g (p.serve (Law.nest (F.asker Γ good once).host Γ.realHost) (((F.data g pk, fun _ => none), pk, k, []), []))).bind
      fun r => φ r.1 r.2.1.2 := by
  refine Qrom.Normal.run_eq (fun s t => ∃ l m L, s = (pk, k, l) ∧ t = (((F.data g pk, m), pk, k, l), L) ∧ F.Served g pk k L ∧
    ∀ x r, m x = some r → once → (F.proofs Γ g pk k x).map (F.v g pk k x, ·) = .pure r) ?_ ?_ _ ⟨_, _, _, rfl, rfl, by simp [Served], by simp⟩
  swap
  · rintro a _ _ ⟨l, m, L, rfl, rfl, -⟩; rfl
  rintro c _ _ ⟨l, m, L, rfl, rfl, s, i⟩ ψ ψ' H
  rcases c with c | x | (x | y) | p
  · simp only [Law.nest, asker, serve_map, up_real, System.host, fixed_map, fixed_call, PMF.pure_map, PMF.pure_bind]
    exact H _ _ _ ⟨_, _, _, rfl, rfl, s, i⟩
  · simp only [Law.nest, asker, serve_map, up_real, System.host, fixed_map, fixed_pure, PMF.pure_map, PMF.pure_bind]
    exact H _ _ _ ⟨_, _, _, rfl, rfl, s, i⟩
  · refine (congrArg (PMF.bind · ψ) ((fixed_map ..).trans (congrArg _ (F.fixed_act Γ g pk k x)))).trans ?_
    have more (r) (e : once → (F.proofs Γ g pk k x).map (F.v g pk k x, ·) = .pure r) : ∀ x' r', update m x (some r) x' = some r' → once →
        (F.proofs Γ g pk k x').map (F.v g pk k x', ·) = .pure r' := fun x' r' => by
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
      simp only [Option.elim_none, serve_seq, up_real, bind_map_left, fixed_seq, fixed_value, PMF.pure_bind, fixed_claim, fixed_wt,
        serve_map, serve_call, Nizk.System.realHost, if_pos (h.admits s x), fixed_map, PMF.bind_map, comp_def, ← proofs_eq]
      refine bind_congr_support _ fun π hπ => H _ _ _ ⟨_, _, _, rfl, rfl, s.cons x, more _ fun o' => ?_⟩
      obtain ⟨π', n⟩ := o o' (fun z => g (.inr z)) (F.st g pk k x) (F.wt g pk k x)
      rw [proofs_eq, show fixed g (own _) = _ from (fixed_right ..).trans n] at hπ ⊢
      rw [PMF.pure_map, (PMF.mem_support_pure_iff ..).1 hπ]
  · simp only [Law.nest, asker, serve_map, up_real, System.host, fixed_map, fixed_pure, PMF.pure_map, PMF.pure_bind]
    exact H _ _ _ ⟨_, _, _, rfl, rfl, s, i⟩
  · exact p.elim
/-- The key stays. -/
theorem asker_key (c s) : Leaves (fun r => r.2.2.2.1 = s.2.2.1) ((F.asker Γ good once).host c s) := by
  rcases c with c | x | (x | y) | p
  exacts [by cases c <;> exact fun _ => rfl, rfl, Hop.leaves_bind (Hop.leaves_true _) fun _ _ => rfl, rfl, p.elim]
theorem early_le (h : F.Honest Γ good) (same : ∀ s s', Γ.same s s' → s.x = s'.x) (o : once → ∀ g s w, ∃ π, fixed g (Γ.prove s w) = .pure π) :
    fixed g (((F.proving Γ).guessing.game (F.shown Γ)).run B ()) True ≤ fixed g (Γ.real ((F.asker Γ good once).run B ())) True := by
  have e : Γ.real ((F.asker Γ good once).run B ()) = F.keygen >>= fun y => F.read y.1 >>= fun d =>
      (B y.1).serve (Law.nest (F.asker Γ good once).host Γ.realHost) (((d, fun _ => none), y.1, y.2, []), []) >>= fun r =>
        (· ∨ ¬ good r.2.1.2.2.1) <$> F.shown Γ r.1 r.2.1.2 := by
    rw [Nizk.System.real, run_nest]
    simp only [asker, serve_seq, up_real, bind_map_left, serve_pure, LawfulMonad.bind_assoc, pure_bind, serve_map, Functor.map_map,
      _root_.map_bind]
  rw [e, ← mean_ind_true, ← mean_ind_true]
  simp only [Quantum.Code.run, System.game, fixed_seq, fixed_map, mean_bind, mean_map, fixed_read, mean_pure]
  refine mean_mono _ fun y hy => ?_
  by_cases hk : good y.2
  · have := congrArg (mean · ind) (F.real_run Γ g y.1 y.2 good once (.of h same hy hk) o (B y.1) fun w s => fixed g (F.shown Γ w s))
    simp only [mean_bind] at this
    exact this.trans_le (mean_mono _ fun _ _ => mean_mono _ fun _ _ => ind_mono .inl)
  refine (mean_le_one fun _ => mean_le_one ind_le_one).trans (one_le_mean fun r hr => one_le_mean fun _ _ => (ind_pos (.inr ?_)).ge)
  erw [Law.serve_serve, fixed_map] at hr
  obtain ⟨r', hr', rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  have := fixed_leaves g (Nizk.leaves_served (Nizk.leaves_serve (Inv := fun s => s.2.2.1 = y.2)
    (fun c s e => Nizk.leaves_mono (F.asker_key Γ good once c s) fun _ e' => e'.trans e) (B y.1) rfl) _ _) r' hr'
  exact this ▸ hk
end Vrf.Symmetric.Frame
