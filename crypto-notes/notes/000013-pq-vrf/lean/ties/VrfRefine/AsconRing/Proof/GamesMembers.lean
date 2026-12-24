import VrfRefine.AsconRing.Proof.GamesAny
import Common.Tools.Product
import Vrf.Core.Main
/-! # The games on honest members, at fixed tables -/
noncomputable section
namespace VrfRefine.AsconRing
open Classical Common Vrf.Core Function
open Vrf.Math hiding val
open Vrf.Vole (val fixed_eq_val)
variable {P Q C α β σ τ : Type} {R : Q → Type} {O : P → Type} {RC : C → Type} {t : (y : P) → O y} {g : (z : Q) → R z}
theorem law_inv {h : (x : Q) → σ → PMF (R x × σ)} {h' : (x : Q) → τ → PMF (R x × τ)} (f : σ → τ) {I : σ → Prop}
    (keep : ∀ x s, I s → ∀ r ∈ (h x s).support, I r.2) (e : ∀ x s, I s → (h x s).map (fun r => (r.1, f r.2)) = h' x (f s))
    (p : Prog Q R α) {s : σ} (hs : I s) : (lawWith h p s).map (fun r => (r.1, f r.2)) = lawWith h' p (f s) := by
  induction p generalizing s with
  | ret a => exact PMF.pure_map ..
  | draw q k ih => exact (PMF.map_bind ..).trans (congrArg q.bind (funext fun b => ih b hs))
  | ask x k ih =>
    simp only [lawWith, PMF.map_bind, ← e x s hs, PMF.bind_map]
    exact ext_mean fun φ => by simp only [mean_bind]; exact mean_congr _ fun r hr => by rw [ih r.1 (keep x s hs r hr)]; rfl
theorem mean_le_of_maps {γ : Type} {p : PMF α} {q : PMF β} {φ : α → γ} {ψ : β → γ} (e : p.map φ = q.map ψ) {F F'}
    (h : ∀ a b, φ a = ψ b → F a ≤ F' b) : mean p F ≤ mean q F' :=
  calc _ ≤ mean (p.map φ) fun u => ⨆ (a) (_ : φ a = u), F a := by
        rw [mean_map]; exact mean_mono _ fun a _ => le_iSup₂ (f := fun b (_ : φ b = φ a) => F b) a rfl
    _ ≤ _ := by rw [e, mean_map]; exact mean_mono _ fun b _ => iSup₂_le fun a => h a b
theorem each_map {n : ℕ} (q : PMF α) (k : α → β) : (each n fun _ => q.map k) = (each n fun _ => q).map fun v i => k (v i) := by
  simp only [← Subgaussian.pi_eq_each]; exact Subgaussian.pi_map (fun _ => q) fun _ => k
theorem mem_each {n : ℕ} {q : Fin n → PMF α} {v : Fin n → α} (h : v ∈ (each n q).support) (i : Fin n) : v i ∈ (q i).support := by
  rw [PMF.mem_support_iff, each_apply] at h
  exact Finset.prod_ne_zero_iff.1 h i (Finset.mem_univ i)
theorem fixed_serve (k : (x : P) → σ → Prog Q R (O x × σ)) (p : Prog P O α) (s : σ) :
    fixed g (p.serve k s) = lawWith (fun x s => fixed g (k x s)) p s := by
  induction p generalizing s with
  | ret a => rfl
  | draw q f ih => exact congrArg q.bind (funext fun b => ih b s)
  | ask x f ih => exact (fixed_seq ..).trans (congrArg _ (funext fun r => ih r.1 r.2))
theorem serve_left (S : System Q R) (p : Prog Q R α) (s) : (left p).serve S.host s = (·, s) <$> p := by
  rw [left, serve_via]
  exact (congrArg (p.serve · s) (by funext x s; exact serve_call _ _ s)).trans ((serve_still call p s).trans (by rw [via_self]))
/-- Oracle calls through the routines k, and other calls as they are. -/
def lift (k : (y : P) → Prog Q R (O y)) : (c : P ⊕ C) → Prog (Q ⊕ C) (Two R RC) (Two O RC c)
  | .inl y => left (k y) | .inr c => call (R := Two R RC) (.inr c)
theorem via_lift (p : Prog (Q ⊕ C) (Two R RC) α) : p.via (lift call) = p := by
  refine Eq.trans (congrArg (Prog.via · p) (funext fun c => ?_)) (via_self p)
  cases c
  exacts [via_call .., rfl]
namespace Wire
variable {M : Ring Q R} (w : Wire M) {n : ℕ} (b : Bool)
theorem relay_run (f : α → β) (A : w.Player R n α) (k) : (w.relay n b f).run A k = f <$> (A (invFun w.pk ∘ k)).via (w.pass n b) := by
  show (A _).serve (fun c s => (·, s) <$> w.pass n b c) () >>= _ = _
  rw [serve_still]; exact bind_map_left ..
theorem left_pass (p : Prog Q R α) : (left p).via (w.pass n b) = left p := by
  rw [left, via_via]; exact congrArg (Prog.via · p) (funext fun z => via_call ..)
def act : RingAct w.PK w.In w.Msg M.Aux n → M.Act n
  | .prove i l x m a => .prove i (l.map w.pk) (w.inp x) (w.msg m) a | .corrupt i => .corrupt i
def entry : ((a : _) × w.Reply n a) → (a : (M.system n b).Ask) × (M.system n b).Reply a
  | ⟨.output e, r⟩ => ⟨.output (e.1, w.inp e.2), r⟩
  | ⟨.act (.prove i l x m a), r⟩ => ⟨.act (.prove i (l.map w.pk) (w.inp x) (w.msg m) a), r.map fun r => (r.1.map w.read, r.2)⟩
  | ⟨.act (.corrupt i), r⟩ => ⟨.act (.corrupt i), r.map w.sk⟩
  | ⟨.peek p, _⟩ => p.elim
variable {w} {c : w.Code}
def state (s : ((c.ring O).system n b).State) : (M.system n b).State := (w.pk ∘ s.1, w.sk ∘ s.2.1, s.2.2.map (w.entry b))
def Good (s : ((c.ring O).system n b).State) : Prop := ∀ i, (s.1 i, s.2.1 i) ∈ c.keygen.support
theorem acts_state (s : ((c.ring O).system n b).State) :
    System.acts (state b s).2.2 = (System.acts s.2.2).map (Prod.map w.act id) := by
  simp only [state, System.acts, List.filterMap_map, List.map_filterMap]
  congr 1; funext ⟨a, r⟩
  rcases a with e | (⟨i, l, x, m, a⟩ | i) | p
  · rfl
  · rcases r with _ | ⟨_ | _, _⟩ <;> rfl
  · cases r <;> rfl
  · exact p.elim
theorem keeps_good (x s) (hs : Good b s) : ∀ r ∈ (fixed t (((c.ring O).system n b).host x s)).support, Good b r.2 := by
  refine fixed_leaves t ?_
  rcases x with y | e | (⟨i, l, x, m, a⟩ | i) | p
  · exact fun _ => hs
  · exact hs
  · show Leaves _ (_ <$> ite _ _ _)
    split
    exacts [fun _ => hs, hs]
  · exact hs
  · exact p.elim
variable (hw : w.Exact) (h : w.Fits c g) {k : (y : P) → Prog Q R (O y)} (hk : ∀ y, fixed g (k y) = .pure (t y))
include hw
theorem mem_map {a : w.PK} {l : List w.PK} : w.pk a ∈ l.map w.pk ↔ a ∈ l := List.mem_map_of_injective hw.pk.1
theorem act_inj : Injective (w.act (n := n)) := by
  rintro (⟨i, l, x, m, a⟩ | i) (⟨i', l', x', m', a'⟩ | i') e <;> simp only [act, RingAct.prove.injEq, reduceCtorEq, RingAct.corrupt.injEq] at e ⊢
  · exact ⟨e.1, List.map_injective_iff.2 hw.pk.1 e.2.1, hw.inp e.2.2.1, hw.msg e.2.2.2.1, e.2.2.2.2⟩
  · exact e
theorem mem_acts {s : ((c.ring O).system n b).State} {a} :
    (w.act a, true) ∈ System.acts (state b s).2.2 ↔ (a, true) ∈ System.acts s.2.2 := by
  rw [acts_state]; exact List.mem_map_of_injective (f := Prod.map w.act id) (a := (a, true)) ((act_inj hw).prodMap injective_id)
include h hk
theorem step (x s) (hs : Good b s) : (fixed t (((c.ring O).system n b).host x s)).map (fun r => (r.1, state b r.2)) =
    fixed g (((lift k x).via (w.pass n b)).serve (M.system n b).host (state b s)) := by
  rcases x with y | e | (⟨i, l, x, m, a⟩ | i) | p
  · erw [left_pass, serve_left, fixed_map g, hk, PMF.pure_map]; exact (PMF.pure_map (fun x => (x, state b s)) (t y)).symm
  · simp only [lift, via_call, pass, serve_call, System.host, fixed_map]
    erw [fixed_eq_val g (hw.eval ..), ← h.eval]; simp only [fixed_pure, PMF.pure_map]; rfl
  · simp only [lift, via_call, pass, serve_seq, serve_call, System.host, fixed_map, fixed_seq, PMF.bind_map, PMF.map_comp]
    by_cases e : s.1 i ∈ l
    · erw [if_pos e, if_pos ((mem_map hw).2 e)]
      simp only [fixed_map, fixed_sample, PMF.bind_map, PMF.map_comp]
      have := congrArg (PMF.map fun u : (Option w.Proof × M.Leak) × Option M.Proof × M.Leak =>
        ((some u.1 : Option _), (((state b s).1, (state b s).2.1, ⟨.act (w.act (.prove i l x m a)), some u.2⟩ :: (state b s).2.2) : (M.system n b).State)))
        (h.prove _ (hs i) l e x m a)
      simp only [PMF.map_comp] at this
      refine Eq.trans this (congrArg _ (funext fun ⟨π, z⟩ => ?_))
      rcases π with _ | π
      · rfl
      · simp only [comp, serve_map, serve_left, fixed_map, fixed_eq_val g (hw.write ..), PMF.pure_map]; rfl
    · erw [if_neg e, if_neg (mt (mem_map hw).1 e)]
      simp only [fixed_pure, PMF.pure_map, PMF.pure_bind]; rfl
  · simp only [lift, via_call, pass, serve_map, serve_call, System.host, fixed_map]
    cases b
    · erw [PMF.pure_map, PMF.pure_map, PMF.pure_map, PMF.pure_map]; rfl
    · erw [PMF.pure_map, PMF.pure_map, PMF.pure_map, PMF.pure_map]
      simp only [if_true, Option.map_some, state, comp, leftInverse_invFun hw.sk.1 _]; rfl
  · exact p.elim
/-- Both games judge one run. -/
theorem chance_eq (A : w.Player O n α) (f : α → β) : ∃ μ : PMF (α × ((c.ring O).system n b).State), (∀ r ∈ μ.support, Good b r.2) ∧
    (∀ win, ((c.ring O).system n b).chance (.fixed t) win A = (mean μ fun r => fixed t (win r.1 r.2) True).toReal) ∧
    ∀ win, (M.system n b).chance (.fixed g) win ((w.relay n b f).run fun pk => (A pk).via (lift k)) =
      (mean μ fun r => fixed g (win (f r.1) (state b r.2)) True).toReal := by
  let s₀ (v : Fin n → w.PK × w.SK) : ((c.ring O).system n b).State := (fun i => (v i).1, fun i => (v i).2, [])
  have good : ∀ v ∈ (each n fun _ => c.keygen).support, Good b (s₀ v) := fun v hv i => mem_each hv i
  refine ⟨(each n fun _ => c.keygen).bind fun v => lawWith (fun x s => fixed t (((c.ring O).system n b).host x s)) (A (s₀ v).1) (s₀ v),
    fun r hr => ?_, fun win => ?_, fun win => ?_⟩
  · obtain ⟨v, hv, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
    exact lawWith_inv (keeps_good b) _ (good v hv) r hr
  · simp only [System.chance, System.game, Quantum.Code.run, fixed_pr, fixed_seq, fixed_map, fixed_each, fixed_sample, fixed_serve,
      ← mean_ind_true, mean_bind, mean_map]
    rfl
  · simp only [System.chance, System.game, Quantum.Code.run.eq_1 (c := ⟨_, _, (M.system n b).host, _⟩), fixed_pr, fixed_seq, fixed_map,
      fixed_each, ← h.keygen, each_map, ← mean_ind_true, mean_bind, mean_map, relay_run, serve_map, via_via, serve_via,
      fixed_serve]
    refine congrArg _ (mean_congr _ fun v hv => ?_)
    have := law_inv (h' := fun x s => fixed g (((lift k x).via (w.pass n b)).serve (M.system n b).host s)) (state b) (keeps_good (t := t) b)
      (step b hw h hk) (A (s₀ v).1) (good v hv)
    simp only [serve_via, fixed_serve] at this
    rw [← mean_map _ (fun r : α × _ => (r.1, state b r.2)) fun r => mean (fixed g (win (f r.1) r.2)) ind, this]
    congr 3; funext i; exact leftInverse_invFun hw.pk.1 _
variable (A : w.Player O n α) (f : α → β)
theorem chance_le {win win'} (e : ∀ a s, Good b s → fixed t (win a s) True ≤ fixed g (win' (f a) (state b s)) True) :
    ((c.ring O).system n b).chance (.fixed t) win A ≤
      (M.system n b).chance (.fixed g) win' ((w.relay n b f).run fun pk => (A pk).via (lift k)) := by
  obtain ⟨μ, good, e₁, e₂⟩ := chance_eq b hw h hk A f
  rw [e₁, e₂]
  exact ENNReal.toReal_mono (mean_ne_top _ fun _ => PMF.coe_le_one _ _) (mean_mono _ fun r hr => e _ _ (good r hr))
theorem real_eq (A : w.Player O n Prop) : ((c.ring O).system n b).real (.fixed t) A =
    (M.system n b).real (.fixed g) ((w.relay n b id).run fun pk => (A pk).via (lift k)) := by
  obtain ⟨μ, -, e₁, e₂⟩ := chance_eq b hw h hk A id
  rw [Proof.realIsChance, Proof.realIsChance, e₁, e₂]; rfl
theorem gaps_le (A : w.Player O n (w.Request n)) : ((c.ring O).system n b).chance (.fixed t) (c.ring O).gaps A ≤
    (M.system n b).chance (.fixed g) M.gaps ((w.relay n b w.request).run fun pk => (A pk).via (lift k)) := by
  refine chance_le b hw h hk A _ fun ⟨i, l, x, m, a⟩ s hs => ?_
  simp only [Ring.gaps, request, fixed_seq, fixed_pure, fixed_sample, PMF.pure_bind, fixed_eq_val g (hw.eval ..), ← mean_ind_true, mean_bind, mean_pure]
  by_cases e : s.1 i ∈ l
  · refine mean_le_of_maps (h.prove _ (hs i) l e x m a) fun ⟨p, z⟩ ⟨p', z'⟩ u => ?_
    simp only [Prod.mk.injEq] at u
    obtain ⟨⟨u, -⟩, rfl, -⟩ := u
    rcases p with _ | π
    · simp only [Option.map, Option.elim, fixed_pure, mean_pure]
      exact ind_mono fun j => ⟨(mem_map hw).2 e, h.eval .. ▸ j.2⟩
    · simp only [Option.map, Option.elim, fixed_pure, mean_pure, fixed_eq_val g (hw.verify ..), ← h.verify _ _ _ _ (Option.some.inj u).symm]
      exact ind_mono fun j => ⟨(mem_map hw).2 e, h.eval .. ▸ j.2⟩
  · exact (mean_le _ fun _ _ => mean_le _ fun _ _ => (ind_neg fun u => e u.1).le).trans zero_le
theorem forges_le (A : w.Player O n w.Claim) : ((c.ring O).system n b).chance (.fixed t) (c.ring O).forges A ≤
    (M.system n b).chance (.fixed g) M.forges ((w.relay n b w.claim).run fun pk => (A pk).via (lift k)) := by
  refine chance_le b hw h hk A _ fun d s _ => ?_
  simp only [Ring.forges, fixed_seq, fixed_check hw, PMF.pure_bind, fixed_pure]
  erw [fixed_code, PMF.pure_bind]
  refine pure_le fun ⟨v, u, z⟩ => ⟨code_eq h v ▸ v, fun _ j => ?_, fun i a j => z i a ((mem_acts b hw).1 j)⟩
  obtain ⟨p, j', rfl⟩ := List.mem_map.1 j
  exact ⟨(u p j').1.imp fun _ e => congrArg w.pk e, fun i e y => (u p j').2 i (hw.pk.1 e) ((mem_acts b hw (a := .corrupt i)).1 y)⟩
theorem frames_le (A : w.Player O n (Fin n × w.In × w.Claim)) : ((c.ring O).system n b).chance (.fixed t) (c.ring O).frames A ≤
    (M.system n b).chance (.fixed g) M.frames ((w.relay n b w.frame).run fun pk => (A pk).via (lift k)) := by
  refine chance_le b hw h hk A _ fun ⟨i, x, d⟩ s _ => ?_
  simp only [Ring.frames, frame, fixed_seq, fixed_check hw, PMF.pure_bind, fixed_pure, fixed_eq_val g (hw.eval ..)]
  erw [fixed_code, PMF.pure_bind]
  exact pure_le fun ⟨v, u, y, z⟩ => ⟨code_eq h v ▸ v, (code_eq h v).symm.trans (u.trans (h.eval ..)),
    fun j => y ((mem_acts b hw (a := .corrupt i)).1 j), fun e a j => z (hw.inp e) a ((mem_acts b hw).1 j)⟩
end Wire
end VrfRefine.AsconRing
