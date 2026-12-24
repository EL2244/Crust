import Vrf.Nizk.Statement.Parts
import Vrf.Nizk.Proof.Along
import Vrf.Nizk.Proof.Twin
/-! # Systems side by side: lawfulness, completeness, soundness and extraction -/
noncomputable section
namespace Vrf.Nizk
open Classical Common Function
variable {I G α β σ : Type} {RG : G → Type} {S W Z P K : I → Type} {V : (i : I) → Z i → Type} {rel : (i : I) → S i → W i → Prop}
  (Γ : (i : I) → System (rel i) (V i) (P i) (K i)) {q n m : ℕ}
@[simp] theorem pick_self {A : I → Type} (i : I) (a : A i) : pick i ⟨i, a⟩ = some a := dif_pos rfl
theorem pick_ne {A : I → Type} {i j : I} (h : j ≠ i) (a : A j) : pick i ⟨j, a⟩ = none := dif_neg h
theorem pick_eq {A : I → Type} {i : I} {x : Σ j, A j} {a : A i} : pick i x = some a ↔ x = ⟨i, a⟩ := by
  obtain ⟨j, b⟩ := x
  by_cases h : j = i
  · subst h; simp
  · simp [pick_ne h, h]
theorem log_self (i : I) (z v) (L : Log (All V)) : (part V i).log (⟨⟨i, z⟩, v⟩ :: L) = ⟨z, v⟩ :: (part V i).log L :=
  (part V i).log_e z v L
theorem log_ne {i j : I} (h : j ≠ i) (z v) (L : Log (All V)) : (part V i).log (⟨⟨j, z⟩, v⟩ :: L) = (part V i).log L :=
  (part V i).log_rest (other h z) v L
theorem mute_same {G S W Z P K : Type} {RG : G → Type} {V : Z → Type} {X : Trier RG V S W P K α}
    (h : X.Quiet) : X.Same (mute X) := by
  induction X with
  | ret a => exact .refl _
  | draw l k ih => exact .sample_right l fun b hb => ih b (h b hb)
  | ask c k ih =>
    have e : muteHost (RG := RG) (V := V) (W := W) (K := K) c = call c := by
      cases c with
      | guesses => exact absurd h.1 (by simp)
      | _ => rfl
    show (call c >>= k).Same (muteHost c >>= _)
    rw [e]; exact .right _ fun r => ih r (Law.calls_mono (h.2 r) (Nat.sub_le ..))
theorem mute_blind {G S W Z P K : Type} {RG : G → Type} {V : Z → Type} (X : Trier RG V S W P K α) : mute (blind X) = blind X :=
  (via_via ..).trans (congrArg X.via (funext fun c => by cases c <;> rfl))

namespace System
theorem Lawful.pi {t np nv ns} (l : ∀ i, (Γ i).Lawful t np nv ns) : (System.pi Γ).Lawful t np nv ns where
  refl s := ⟨s.2, pick_self .., (l _).refl _⟩
  start z := (l _).start _
  plain s π := by
    show NoDraw (Option.elim _ _ _)
    cases pick s.1 π
    · trivial
    · exact Into.noDraw_up _ ((l _).plain _ _)
  guesses u x := (List.length_map ..).trans_le ((l _).guesses _ _)
  prove s w := by
    show Law.Calls _ (Option.elim _ _ _) _
    cases pick s.1 w
    · trivial
    · exact Law.calls_map.2 (Into.calls_up _ ((l _).prove _ _))
  verify s π := by
    show Law.Calls _ (Option.elim _ _ _) _
    cases pick s.1 π
    · trivial
    · exact Into.calls_up _ ((l _).verify _ _)
  simulate s u := Law.calls_map.2 (Into.calls_up _ ((l _).simulate _ _))
theorem pi_prove (i : I) (s : S i) (w : W i) :
    (System.pi Γ).prove ⟨i, s⟩ ⟨i, w⟩ = Option.map (Sigma.mk i) <$> (part V i).up ((Γ i).prove s w) := by simp [pi]
theorem pi_verify (i : I) (s : S i) (π : P i) : (System.pi Γ).verify ⟨i, s⟩ ⟨i, π⟩ = (part V i).up ((Γ i).verify s π) := by simp [pi]
theorem pi_fresh (L : List (Σ i, S i)) (i : I) (s : S i) : (System.pi Γ).Fresh L ⟨i, s⟩ ↔ (Γ i).Fresh (L.filterMap (pick i)) s := by
  simp only [Fresh, pi, List.mem_filterMap, not_exists, not_and, forall_exists_index, and_imp]
  exact ⟨fun h y x a b => h x a y b, fun h x a y b => h y x a b⟩
theorem pi_true (i : I) (s : S i) : (∃ w : Σ j, W j, ∃ w' ∈ pick i w, rel i s w') ↔ ∃ w, rel i s w :=
  ⟨fun ⟨_, w, h⟩ => ⟨w, h.2⟩, fun ⟨w, h⟩ => ⟨⟨i, w⟩, w, pick_self .., h⟩⟩
variable [Fintype I] {ν : (i : I) → (z : Z i) → PMF (V i z)}
theorem Complete.pi [∀ i, Nonempty (S i × W i)] {ε : I → ℕ → ℝ} (h : ∀ i, (Γ i).Complete (ν i) (ε i)) :
    (System.pi Γ).Complete (fun z => ν z.1 z.2) fun q => ∑ i, ε i q := fun G RG E B q c => by
  let f (i) (x : (Σ i, S i) × Σ i, W i) : S i × W i := ((pick i x.1).bind fun s => (pick i x.2).map (s, ·)).getD (Classical.arbitrary _)
  refine le_trans ?_ (Finset.sum_le_sum fun i _ =>
    (h i).along (part V i) (ν' := fun z => ν z.1 z.2) (fun _ => PMF.map_id _) G RG E (f i <$> B) q (Law.calls_map.2 c))
  simp only [incomplete, bind_map_left]
  refine pr_bind_le_sum _ B fun ⟨⟨i, s⟩, w⟩ => ⟨i, ?_⟩
  cases e : pick i w with
  | none => exact below_of_not (Hop.leaves_bind (Hop.leaves_true _) fun _ _ ⟨⟨_, a, _⟩, _⟩ => by simp [e] at a) _
  | some w' =>
    obtain rfl := pick_eq.1 e
    have : ((System.pi Γ).prove ⟨i, s⟩ ⟨i, w'⟩ >>= fun π => π.elim (pure false) ((System.pi Γ).verify ⟨i, s⟩)) =
        ((Γ i).along (part V i)).prove s w' >>= fun π => π.elim (pure false) (((Γ i).along (part V i)).verify s) := by
      rw [pi_prove, bind_map_left]; exact bind_congr fun π => by cases π; exacts [rfl, pi_verify ..]
    simp only [this, f, pick_self, Option.bind_some, Option.map_some, Option.getD_some]
    exact .right _ fun _ => .pure (And.imp_left fun ⟨_, a, b⟩ => Option.some.inj a ▸ b)
theorem pi_sound (E : Env G RG) (B : World RG (All V) ((Σ i, S i) × Σ i, P i)) (f : (i : I) → (Σ i, S i) × (Σ i, P i) → S i × P i)
    (hf : ∀ i s π, f i (⟨i, s⟩, ⟨i, π⟩) = (s, π)) : (System.pi Γ).sound (rom E fun z => ν z.1 z.2) B ≤
      ∑ i, (Γ i).sound (Parts.env E ν i) ((part V i).world (f i <$> B)) := by
  refine le_trans ?_ (Finset.sum_le_sum fun i _ =>
    ((part V i).sound_eq (Γ i) E (ν' := fun z => ν z.1 z.2) (fun _ => PMF.map_id _) (f i <$> B)).le)
  simp only [sound, bind_map_left]
  refine pr_bind_le_sum _ B fun ⟨⟨i, s⟩, π⟩ => ⟨i, ?_⟩
  cases e : pick i π with
  | none =>
    have : (System.pi Γ).verify ⟨i, s⟩ π = pure false := by simp [System.pi, e]
    rw [this]; refine below_of_not ?_ _; exact fun h => Bool.noConfusion h.1
  | some π' =>
    obtain rfl := pick_eq.1 e
    simp only [pi_verify, hf, pi_true]
    exact .refl _
theorem Sound.pi [∀ i, Nonempty (S i × P i)] {ε : I → ℕ → ℝ} (h : ∀ i, (Γ i).Sound (ν i) (ε i)) :
    (System.pi Γ).Sound (fun z => ν z.1 z.2) fun q => ∑ i, ε i q := fun G RG E B q c =>
  (pi_sound Γ E B (fun i x => (Parts.pair i x).getD (Classical.arbitrary _)) fun _ _ _ => by simp [Parts.pair]).trans
    (Finset.sum_le_sum fun i _ => h i _ _ _ _ q ((part V i).world_calls (Law.calls_map.2 c)))
end System

/-! ## The simulated world, part by part -/
section
variable {S W Z P K : Type} {V : Z → Type} {rel : S → W → Prop} (Γ : System rel V P K) (watch : Bool)
def System.simStep (s : S) (t : Γ.State) : Prog Z V (Option P × Γ.State) :=
  (fun r => (r.1.1, { t with sim := r.1.2, simulated := s :: t.simulated, log := r.2 })) <$> record (Γ.simulate s t.sim) t.log
def System.after (s : S) (π : P) (t : Γ.State) (r : Bool × Γ.State) : (Bool × Option W) × Γ.State :=
  let w := if watch then Γ.extract r.2.log s π else none
  let new := r.1 = true ∧ Γ.Fresh t.simulated s
  ((r.1, w), { r.2 with lied := t.lied ∨ new ∧ ¬ ∃ w, rel s w, failed := t.failed ∨ new ∧ ¬ ∃ w' ∈ w, rel s w' })
def System.checkStep (s : S) (π : P) (t : Γ.State) : Prog Z V ((Bool × Option W) × Γ.State) :=
  Γ.after watch s π t <$> (Γ.verify s π).serve (Γ.query watch) t
theorem System.ideal_simulate (s : S) (t) : Γ.idealHost (RG := RG) watch (.simulate s) t = own (Γ.simStep s t) := (own_map ..).symm
theorem System.ideal_check (s : S) (π : P) (t) : Γ.idealHost (RG := RG) watch (.check s π) t = own (Γ.checkStep watch s π t) :=
  (own_map ..).symm
/-- A program on the other calls alone, under a host that passes them on. -/
theorem serve_left {Q : Type} {R : Q → Type} {c : (g : G) → Prog Q R (RG g)}
    {h : (x : Q) → σ → World RG V (R x × σ)} (hc : ∀ g s, (c g).serve h s = (·, s) <$> call (R := Two RG V) (Sum.inl g))
    (p : Prog G RG α) (s : σ) : (p.via c).serve h s = (·, s) <$> p.via fun g => call (R := Two RG V) (Sum.inl g) := by
  rw [serve_via, ← serve_still]; exact congrArg (p.serve · s) (funext fun g => funext (hc g))
end
theorem away_via {Q : Type} {R : Q → Type} {i j : I} (h : j ≠ i) (p : Prog (Z j) (V j) α)
    (g : (x : G ⊕ (part V i).Rest) → Prog Q R (Parts.Out RG V i x)) : (away h p).via g = p.via fun z => g (.inr (other h z)) :=
  (via_via (R := V j) (fun z => call (R := Parts.Out RG V i) (Sum.inr (other h z))) g p).trans
    (congrArg p.via (funext fun z => via_call g (.inr (other h z))))
theorem away_down {i j : I} (h : j ≠ i) (p : Prog (Z j) (V j) α) :
    ((away (RG := RG) h p).via fun g => call (R := Two _ (V i)) (Sum.inl g)).via (part V i).down = own ((part V j).up p) := by
  rw [via_via, own, Into.up, via_via]; exact via_via _ _ p

namespace Parts
open Vrf.Nizk.System
variable (watch : Bool)
def host : (c : Try G (Σ i, Z i) (Σ i, S i) (Σ i, P i)) → ((j : I) → (Γ j).State) →
    World RG (All V) (c.Reply RG (All V) (Σ i, W i) (Σ i, K i) × ((j : I) → (Γ j).State))
  | .other g, τ => (·, τ) <$> call (Sum.inl g)
  | .hash ⟨j, z⟩, τ => (fun r => (r.1, update τ j r.2)) <$> own ((part V j).up ((Γ j).query watch z (τ j)))
  | .simulate ⟨j, s⟩, τ => (fun r => (r.1.map (Sigma.mk j), update τ j r.2)) <$> own ((part V j).up ((Γ j).simStep s (τ j)))
  | .check ⟨j, s⟩ π, τ => (pick j π).elim (pure ((false, none), τ)) fun π =>
      (fun r => ((r.1.1, r.1.2.map (Sigma.mk j)), update τ j r.2)) <$> own ((part V j).up ((Γ j).checkStep watch s π (τ j)))
  | .guesses, τ => pure ([], τ)
def Rel (T : (System.pi Γ).State) (τ : (j : I) → (Γ j).State) : Prop :=
  (∀ j, (τ j).sim = T.sim j ∧ (τ j).simulated = T.simulated.filterMap (pick j) ∧ (τ j).log = (part V j).log T.log) ∧
  (T.lied → ∃ j, (τ j).lied) ∧ (T.failed → ∃ j, (τ j).failed)
variable {Γ}
theorem Rel.update {T T' : (System.pi Γ).State} {τ} (h : Rel Γ T τ) {j} {t : (Γ j).State}
    (a : t.sim = T'.sim j ∧ t.simulated = T'.simulated.filterMap (pick j) ∧ t.log = (part V j).log T'.log)
    (b : ∀ k, j ≠ k → T'.sim k = T.sim k ∧ T'.simulated.filterMap (pick k) = T.simulated.filterMap (pick k) ∧
      (part V k).log T'.log = (part V k).log T.log)
    (c : T'.lied → T.lied ∨ t.lied) (c' : (τ j).lied → t.lied) (d : T'.failed → T.failed ∨ t.failed) (d' : (τ j).failed → t.failed) :
    Rel Γ T' (update τ j t) := by
  refine ⟨fun k => ?_, fun l => ?_, fun l => ?_⟩
  · by_cases e : j = k
    · subst e; rwa [update_self]
    · rw [update_of_ne (Ne.symm e), (b k e).1, (b k e).2.1, (b k e).2.2]; exact h.1 k
  · rcases c l with l | l
    · obtain ⟨k, l⟩ := h.2.1 l
      by_cases e : k = j
      · subst e; exact ⟨k, by rw [update_self]; exact c' l⟩
      · exact ⟨k, by rwa [update_of_ne e]⟩
    · exact ⟨j, by rwa [update_self]⟩
  · rcases d l with l | l
    · obtain ⟨k, l⟩ := h.2.2 l
      by_cases e : k = j
      · subst e; exact ⟨k, by rw [update_self]; exact d' l⟩
      · exact ⟨k, by rwa [update_of_ne e]⟩
    · exact ⟨j, by rwa [update_self]⟩
theorem query_twin {j} (z : Z j) {T : (System.pi Γ).State} {τ} (h : Rel Γ T τ) :
    Twin (fun r r' => r.1 = r'.1 ∧ Rel Γ r.2 (update τ j r'.2)) ((System.pi Γ).query watch ⟨j, z⟩ T)
      ((part V j).up ((Γ j).query watch z (τ j))) := by
  have hj := h.1 j
  have e : (System.pi Γ).set T.sim ⟨j, z⟩ = (Γ j).set (τ j).sim z := by rw [hj.1]; rfl
  unfold query
  rw [e]
  cases (Γ j).set (τ j).sim z with
  | some v => cases watch <;> exact .ret ⟨rfl, h.update hj (fun _ _ => ⟨rfl, rfl, rfl⟩) .inl id .inl id⟩
  | none =>
    cases watch
    · exact .ask _ fun v => .ret ⟨rfl, h.update hj (fun _ _ => ⟨rfl, rfl, rfl⟩) .inl id .inl id⟩
    · exact .ask _ fun v => .ret ⟨rfl, h.update ⟨hj.1, hj.2.1, (congrArg _ hj.2.2).trans (log_self ..).symm⟩
        (fun _ e => ⟨rfl, rfl, log_ne e ..⟩) .inl id .inl id⟩
theorem host_twin (c) (T : (System.pi Γ).State) (τ) (h : Rel Γ T τ) : Twin (fun r r' => r.1 = r'.1 ∧ Rel Γ r.2 r'.2)
    ((muteHost c).serve ((System.pi Γ).idealHost (RG := RG) watch) T) (host Γ watch c τ) := by
  rcases c with g | ⟨j, z⟩ | ⟨j, s⟩ | ⟨⟨j, s⟩, π⟩ | _
  · exact .ask _ fun _ => .ret ⟨rfl, h⟩
  · simp only [muteHost, serve_call, idealHost, host]
    simpa [own] using ((query_twin watch z h).via fun z => call (R := Two RG (All V)) (Sum.inr z)).map (f := id) fun _ _ a => a
  · have hj := h.1 j
    simp only [muteHost, serve_call, ideal_simulate, host, ← own_map]
    refine Twin.via ?_ _
    have e' : record ((System.pi Γ).simulate ⟨j, s⟩ T.sim) T.log = (fun r => ((r.1.1.map (Sigma.mk j), Function.update T.sim j r.1.2), r.2)) <$>
        ((Γ j).simulate s (T.sim j)).serve (fun z (L : Log (All V)) => (fun v => (v, ⟨⟨j, z⟩, v⟩ :: L)) <$> call (R := All V) ⟨j, z⟩) T.log :=
      (serve_map ..).trans (congrArg _ (serve_via ..))
    simp only [simStep, e']
    simp only [record, Into.up, via_map, via_serve, Functor.map_map, hj.1]
    refine Eq.mpr (congrArg (Twin _ · _) (Functor.map_map ..)) ?_
    refine (Twin.serve (Rel := fun L L' => L' = (part V j).log L ∧ ∀ k, j ≠ k → (part V k).log L = (part V k).log T.log)
      (fun z L L' a => ?_) _ ⟨hj.2.2, fun _ _ => rfl⟩).map fun r r' a => ?_
    · exact .ask _ fun v => .ret ⟨rfl, (congrArg _ a.1).trans (log_self ..).symm, fun k e => (log_ne e ..).trans (a.2 k e)⟩
    refine ⟨by rw [a.1], h.update ⟨a.1 ▸ (update_self j r.1.2 T.sim).symm, by simp [hj.2.1], a.2.1⟩
      (fun k e => ⟨update_of_ne (Ne.symm e) .., by simp [pick_ne e], a.2.2 k e⟩) .inl id .inl id⟩
  · simp only [muteHost, serve_call, ideal_check, host]
    cases e : pick j π with
    | none =>
      have : (System.pi Γ).verify ⟨j, s⟩ π = pure false := by simp [System.pi, e]
      rw [checkStep, this]
      exact .ret ⟨by simp [after, System.pi, e], h.1, by simpa [after] using h.2.1, by simpa [after] using h.2.2⟩
    | some π' =>
      obtain rfl := pick_eq.1 e
      simp only [Option.elim, ← own_map]
      refine Twin.via ?_ _
      have := (Twin.serve (Rel := fun T' t => Rel Γ T' (update τ j t))
        (h := fun z T => (System.pi Γ).query watch ⟨j, z⟩ T) (h' := fun z t => (part V j).up ((Γ j).query watch z t))
        (fun z T' t a => by simpa using query_twin watch z a) ((Γ j).verify s π') (s := T) (t := τ j) (by simpa using h))
      have k : Leaves (fun r => (Γ j).Kept watch (τ j) r.2)
          (((Γ j).verify s π').serve (fun z t => (part V j).up ((Γ j).query watch z t)) (τ j)) :=
        via_serve .. ▸ leaves_via ((Γ j).queries_kept watch _ _) _
      have k' : ((part V j).up ((Γ j).verify s π')).serve ((System.pi Γ).query watch) T =
          ((Γ j).verify s π').serve (fun z T => (System.pi Γ).query watch ⟨j, z⟩ T) T := by
        rw [Into.up, serve_via]; exact congrArg (Prog.serve · _ T) (funext fun z => funext fun T =>
          (serve_map ..).trans ((congrArg _ (serve_call ..)).trans (id_map _)))
      have k'' := k' ▸ (System.pi Γ).queries_kept watch ((part V j).up ((Γ j).verify s π')) T
      simp only [checkStep, pi_verify, k']
      simp only [Into.up, via_map, via_serve, Functor.map_map]
      refine (this.leaves k'' k).map fun r r' ⟨⟨a, b⟩, c, d⟩ => ?_
      have bj := b.1 j
      rw [update_self] at bj
      have x : (if watch then (System.pi Γ).extract r.2.log ⟨j, s⟩ ⟨j, π'⟩ else none) =
          (if watch then (Γ j).extract r'.2.log s π' else none).map (Sigma.mk j) := by cases watch <;> simp [System.pi, bj.2.2]
      have f : (System.pi Γ).Fresh T.simulated ⟨j, s⟩ ↔ (Γ j).Fresh (τ j).simulated s := by rw [pi_fresh, (h.1 j).2.1]
      refine ⟨by simp only [after, x, a], ?_⟩
      have := Rel.update (T' := ((System.pi Γ).after watch ⟨j, s⟩ ⟨j, π'⟩ T r).2) (j := j) (t := ((Γ j).after watch s π' (τ j) r').2) b bj
        (fun _ _ => ⟨rfl, rfl, rfl⟩) (fun l => l.imp (c.2.2.1 ▸ id) fun l => .inr ⟨⟨a ▸ l.1.1, f.1 l.1.2⟩, mt (pi_true j s).2 l.2⟩)
        (fun l => .inl (by rwa [update_self, d.2.2.1] at l)) (fun l => l.imp (c.2.2.2.1 ▸ id) fun l => .inr ⟨⟨a ▸ l.1.1, f.1 l.1.2⟩,
          fun ⟨w, m, y⟩ => l.2 ⟨⟨j, w⟩, by rw [x, Option.mem_def.1 m]; rfl, w, pick_self .., y⟩⟩)
        fun l => .inl (by rwa [update_self, d.2.2.2.1] at l)
      rwa [update_idem] at this
  · exact .ret ⟨rfl, h⟩
variable (Γ)
theorem step_self (i : I) (c τ) : step (RG := RG) Γ watch i i c τ = (·, τ) <$> call c := dif_pos rfl
theorem step_ne {i j : I} (h : j ≠ i) {c τ p} (e : (Γ j).idealHost watch c (τ j) = own p) : step (RG := RG) Γ watch i j c τ =
    (fun r => (r.1, update τ j r.2)) <$> (away h p).via fun g => call (Try.other g) := by
  rw [step, dif_neg h, e, own, via_via, away_via]; rfl
theorem step_hash {i j : I} (h : j ≠ i) (z τ) : step (RG := RG) Γ watch i j (.hash z) τ = (fun r => (r.1, update τ j r.2)) <$>
    (away h ((Γ j).query watch z (τ j))).via fun g => call (Try.other g) := step_ne Γ watch h rfl
theorem step_simulate {i j : I} (h : j ≠ i) (s τ) : step (RG := RG) Γ watch i j (.simulate s) τ = (fun r => (r.1, update τ j r.2)) <$>
    (away h ((Γ j).simStep s (τ j))).via fun g => call (Try.other g) := step_ne Γ watch h (ideal_simulate ..)
theorem step_check {i j : I} (h : j ≠ i) (s π τ) : step (RG := RG) Γ watch i j (.check s π) τ = (fun r => (r.1, update τ j r.2)) <$>
    (away h ((Γ j).checkStep watch s π (τ j))).via fun g => call (Try.other g) := step_ne Γ watch h (ideal_check ..)
theorem others_fits {G S W Z P K : Type} {RG : G → Type} {V : Z → Type} (p : Prog G RG α) :
    Trier.Fits (p.via fun g => call (Try.other g) : Trier RG V S W P K α) 0 0 0 :=
  ⟨calls_via_zero (fun g => (Trier.Fits.other g).1) p, calls_via_zero (fun g => (Trier.Fits.other g).2.1) p,
    calls_via_zero (fun g => (Trier.Fits.other g).2.2) p⟩
theorem relay_fits (i : I) {X : Trier RG (All V) (Σ i, S i) (Σ i, W i) (Σ i, P i) (Σ i, K i) α} (h : X.Fits q n m) (τ) :
    Trier.Fits (X.serve (relay Γ watch i) τ) q n m := h.serve (fun c τ => by
  rcases c with g | ⟨j, z⟩ | ⟨j, s⟩ | ⟨⟨j, s⟩, π⟩ | _ <;> simp only [relay]
  · exact (Trier.Fits.other _).map _
  · by_cases e : j = i
    · subst e; rw [step_self]; exact (Trier.Fits.hash _).map _
    · rw [step_hash Γ watch e]; exact ((others_fits _).map _).mono zero_le zero_le zero_le
  · by_cases e : j = i
    · subst e; rw [step_self]; exact ((Trier.Fits.simulate _).map _).map _
    · rw [step_simulate Γ watch e]; exact (((others_fits _).map _).map _).mono zero_le zero_le zero_le
  · cases pick j π
    · exact .pure _
    · simp only [Option.elim]; by_cases e : j = i
      · subst e; rw [step_self]; exact ((Trier.Fits.check _ _).map _).map _
      · rw [step_check Γ watch e]; exact (((others_fits _).map _).map _).mono zero_le zero_le zero_le
  · exact .pure _) τ
theorem relay_eq (i : I) (X : Trier RG (All V) (Σ i, S i) (Σ i, W i) (Σ i, P i) (Σ i, K i) α) :
    (fun r => r.2 i) <$> X.serve (host Γ watch) (fun j => (Γ j).first) =
      (Prod.snd <$> (Γ i).ideal watch (X.serve (relay Γ watch i) fun j => (Γ j).first)).via (part V i).down := by
  have := serve_abs (fun u : ((j : I) → (Γ j).State) × (Γ i).State => update u.1 i u.2) (h' := host (RG := RG) Γ watch)
    (h := fun c u => ((fun r => (r.1.1, r.1.2, r.2)) <$> (relay Γ watch i c u.1).serve ((Γ i).idealHost watch) u.2).via (part V i).down)
    (fun c ⟨τ, t⟩ => ?_) X (fun j => (Γ j).first, (Γ i).first)
  · rw [update_eq_self] at this
    rw [← this, ideal_eq, serve_serve_pair, ← via_serve]; simp
  have left {β : Type} {j} (h : j ≠ i) (p : Prog (Z j) (V j) β) : (((away (RG := RG) h p).via fun g => call (Try.other g)).serve
      ((Γ i).idealHost watch) t).via (part V i).down = (·, t) <$> own ((part V j).up p) := by
    rw [serve_left (fun g s => serve_call _ _ _), via_map, away_down]
  rcases c with g | ⟨j, z⟩ | ⟨j, s⟩ | ⟨⟨j, s⟩, π⟩ | _ <;> simp only [relay, host]
  · rfl
  · by_cases h : j = i
    · subst h; simp [step_self, idealHost, Into.own_down]
    · simp [step_hash Γ watch h, left h, update_of_ne h, update_comm h]
  · by_cases h : j = i
    · subst h; simp [step_self, ideal_simulate, Into.own_down]
    · simp [step_simulate Γ watch h, left h, update_of_ne h, update_comm h]
  · cases pick j π
    · rfl
    · simp only [Option.elim]; by_cases h : j = i
      · subst h; simp [step_self, ideal_check, Into.own_down]
      · simp [step_check Γ watch h, left h, update_of_ne h, update_comm h]
  · rfl
variable [Fintype I] (E : Env G RG) (ν : (i : I) → (z : Z i) → PMF (V i z))
theorem le_sum (X : Trier RG (All V) (Σ i, S i) (Σ i, W i) (Σ i, P i) (Σ i, K i) α) {A : (System.pi Γ).State → Prop}
    {B : (j : I) → (Γ j).State → Prop} (h : ∀ T τ, Rel Γ T τ → A T → ∃ j, B j (τ j)) :
    (rom E fun z : Σ i, Z i => ν z.1 z.2).Pr ((fun r => A r.2) <$> (System.pi Γ).ideal watch (mute X)) ≤ ∑ i, (rom (rom E fun y : (part V i).Rest =>
      ν y.1.1 y.1.2) (ν i)).Pr ((fun r => B i r.2) <$> (Γ i).ideal watch (X.serve (relay Γ watch i) fun j => (Γ j).first)) := by
  rw [ideal_eq, mute, serve_via]
  have a := (Twin.serve (Rel := Rel Γ) (host_twin (RG := RG) watch) X (s := (System.pi Γ).first) (t := fun j => (Γ j).first)
    ⟨fun _ => ⟨rfl, rfl, rfl⟩, False.elim, False.elim⟩).pr (rom E fun z : Σ i, Z i => ν z.1 z.2) (A := fun r => A r.2)
    (B := fun r => ∃ j, B j (r.2 j)) fun r r' a => h _ _ a.2
  refine a.trans ((pr_exists_le _ _ fun j (r : α × ((j : I) → (Γ j).State)) => B j (r.2 j)).trans
    (Finset.sum_le_sum fun i _ => le_of_eq ?_))
  have := congrArg (B i <$> ·) (relay_eq Γ watch i X)
  simp only [Functor.map_map, ← via_map] at this
  exact (congrArg _ this).trans ((part V i).pr_down E (ν' := fun z => ν z.1 z.2) (fun _ => PMF.map_id _) _)
end Parts
namespace System
variable [Fintype I] {ν : (i : I) → (z : Z i) → PMF (V i z)} {ε : I → ℕ → ℕ → ℕ → ℝ}
theorem pi_simSound (E : Env G RG) (X : Trier RG (All V) (Σ i, S i) (Σ i, W i) (Σ i, P i) (Σ i, K i) α) :
    (System.pi Γ).simSound (rom E fun z => ν z.1 z.2) X ≤ ∑ i, (Γ i).simSound (Parts.env E ν i) (Parts.trier Γ false i X) := by
  have : blind (mute X) = blind X := (via_via ..).trans (congrArg X.via (funext fun c => by cases c <;> rfl))
  rw [simSound, ← ideal_false_blind, ← this, ideal_false_blind]
  exact Parts.le_sum Γ false E ν _ (B := fun _ => State.lied) fun _ _ a => a.2.1
theorem pi_simExt (E : Env G RG) {X : Trier RG (All V) (Σ i, S i) (Σ i, W i) (Σ i, P i) (Σ i, K i) α} (g : X.Quiet) :
    (System.pi Γ).simExt (rom E fun z => ν z.1 z.2) X ≤ ∑ i, (Γ i).simExt (Parts.env E ν i) (Parts.trier Γ true i X) :=
  ((((mute_same g).serve _ _).map _).pr _).trans_le (Parts.le_sum Γ true E ν _ (B := fun _ => State.failed) fun _ _ a => a.2.2)
theorem SimSound.pi (h : ∀ i, (Γ i).SimSound (ν i) (ε i)) : (System.pi Γ).SimSound (fun z => ν z.1 z.2) fun q n m => ∑ i, ε i q n m :=
  fun _ _ _ E X q n m f => (pi_simSound Γ E X).trans (Finset.sum_le_sum fun i _ => h i _ _ _ _ _ q n m (Parts.relay_fits Γ false i f _))
/-- Extraction, for adversaries that do not read the guesses. -/
theorem Extracts.pi_mute (h : ∀ i, (Γ i).Extracts (ν i) (ε i)) (E : Env G RG)
    {X : Trier RG (All V) (Σ i, S i) (Σ i, W i) (Σ i, P i) (Σ i, K i) α} (f : X.Fits q n m) :
    (System.pi Γ).simExt (rom E fun z => ν z.1 z.2) (mute X) ≤ ∑ i, ε i q n m :=
  (Parts.le_sum Γ true E ν _ (B := fun _ => State.failed) fun _ _ a => a.2.2).trans
    (Finset.sum_le_sum fun i _ => h i _ _ _ _ _ q n m (Parts.relay_fits Γ true i f _))
theorem Extracts.pi (h : ∀ i, (Γ i).Extracts (ν i) (ε i)) (E : Env G RG)
    {X : Trier RG (All V) (Σ i, S i) (Σ i, W i) (Σ i, P i) (Σ i, K i) α} (f : X.Fits q n m)
    (g : X.Quiet) : (System.pi Γ).simExt (rom E fun z => ν z.1 z.2) X ≤ ∑ i, ε i q n m :=
  ((((mute_same g).serve _ _).map _).pr _).trans_le (Extracts.pi_mute Γ h E f)
end System
end Vrf.Nizk
