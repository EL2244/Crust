import Vrf.Transparency.Statement.Correct
import Vrf.Transparency.Proof.Twin
import Vrf.Math.Tables
/-! # Runs of a front on the answers of the real back -/
noncomputable section
namespace Vrf.Transparency
open Classical Common Vrf.Nizk Vrf.Core Vrf.Math Function
section
variable {Q Q' α β σ : Type} {R : Q → Type} {R' : Q' → Type} {must : Q → Log R → Prop} {ok : (x : Q) → R x → Prop}
variable (must ok) in
/-- On answers that are `ok`, each call meets `must` and the run ends with `Post`. -/
def Along (Post : α → Log R → Prop) : Prog Q R α → Log R → Prop
  | .ret a, l => Post a l
  | .draw _ k, l => ∀ c, Along Post (k c) l
  | .ask x k, l => must x l ∧ ∀ r, ok x r → Along Post (k r) (⟨x, r⟩ :: l)
namespace Along
variable {Post Post' : α → Log R → Prop} {Post₂ : β → Log R → Prop} {p : Prog Q R α} {l : Log R}
theorem bind {f : α → Prog Q R β} (h : Along must ok Post p l) (h' : ∀ a l, Post a l → Along must ok Post₂ (f a) l) :
    Along must ok Post₂ (p >>= f) l := by
  induction p generalizing l with
  | ret a => exact h' a l h
  | draw d k ih => exact fun c => ih c (h c)
  | ask x k ih => exact ⟨h.1, fun c o => ih c (h.2 c o)⟩
theorem map {f : α → β} (h : Along must ok (fun a => Post₂ (f a)) p l) : Along must ok Post₂ (f <$> p) l := h.bind fun _ _ r => r
theorem mono (h : Along must ok Post p l) (i : ∀ a l, Post a l → Post' a l) : Along must ok Post' p l := by
  simpa using h.bind (f := pure) (Post₂ := Post') i
theorem mapM {f : α → Prog Q R β} {D : α → β → Log R → Prop} (up : ∀ a b l l', D a b l → l ⊆ l' → D a b l') (xs : List α)
    (step : ∀ a ∈ xs, ∀ l', l ⊆ l' → Along must ok (fun b l'' => l' ⊆ l'' ∧ D a b l'') (f a) l') :
    Along must ok (fun bs l' => l ⊆ l' ∧ List.Forall₂ (D · · l') xs bs) (xs.mapM f) l := by
  induction xs generalizing l with
  | nil => exact ⟨.refl _, .nil⟩
  | cons a xs ih =>
    rw [List.mapM_cons]
    refine (step a (by simp) l (.refl _)).bind fun b l₁ e => (ih fun a ha l' s => step a (by simp [ha]) l' (List.Subset.trans e.1 s)).bind fun bs l₂ e' => ?_
    exact ⟨List.Subset.trans e.1 e'.1, .cons (up _ _ _ _ e.2 e'.1) e'.2⟩
/-- A loop whose results are known. -/
theorem mapM_eq {f : α → Prog Q R β} (v : α → β) (xs : List α)
    (step : ∀ a ∈ xs, ∀ l', l ⊆ l' → Along must ok (fun b l'' => l' ⊆ l'' ∧ b = v a) (f a) l') :
    Along must ok (fun bs l' => l ⊆ l' ∧ bs = xs.map v) (xs.mapM f) l :=
  (mapM (D := fun a b _ => b = v a) (fun _ _ _ _ e _ => e) xs step).mono fun bs _ e => ⟨e.1, by
    rw [← List.forall₂_eq_eq_eq, List.forall₂_map_right_iff]; exact e.2.flip⟩
theorem each_eq : ∀ {n : ℕ} {f : Fin n → Prog Q R β} (v : Fin n → β) {l : Log R},
    (∀ a l', l ⊆ l' → Along must ok (fun b l'' => l' ⊆ l'' ∧ b = v a) (f a) l') → Along must ok (fun bs l' => l ⊆ l' ∧ bs = v) (each n f) l
  | 0, _, _, _, _ => ⟨.refl _, Subsingleton.elim ..⟩
  | n + 1, f, v, l, h => by
    rw [each_succ]
    exact (h 0 l (.refl _)).bind fun _ _ e => .map ((each_eq (fun i => v i.succ) fun i l' s => h i.succ l' (List.Subset.trans e.1 s)).mono
      fun _ _ e' => ⟨List.Subset.trans e.1 e'.1, by rw [e.2, e'.2]; exact Fin.cons_self_tail v⟩)
/-- A host under a program whose calls are logged. -/
theorem serve {h : (x : Q') → σ → Prog Q R (R' x × σ)} {J : Log R' → σ → Log R → Prop}
    (step : ∀ x m s l, J m s l → Along must ok (fun r => J (⟨x, r.1⟩ :: m) r.2) (h x s) l) (A : Prog Q' R' α) {m s l} (j : J m s l) :
    Along must ok (fun r => J r.1.2 r.2) ((record A m).serve h s) l := by
  induction A generalizing m s l with
  | ret a => exact j
  | draw d k ih => exact fun c => ih c j
  | ask x k ih => exact (step x m s l j).bind fun r _ e => ih r.1 e
end Along
end

variable {G X U Y Key Pub Z P K S α : Type} {R : G → Type} {V : Z → Type} {N : ℕ}
  (L : Labelling R U Y Key Pub) (rel : S → Key × Key → Prop) (g : (q : (G ⊕ X) ⊕ Z) → Hashes R X U V q) (k : Fin N → Key × Pub)
def Begun (j : Fin N) (l : Backlog R X U Y Key Pub V P S N) : Prop := ∃ f p, ⟨.pub j f, p⟩ ∈ l
theorem Begun.up {j : Fin N} {l l' : Backlog R X U Y Key Pub V P S N} (h : Begun j l) (s : l ⊆ l') : Begun j l' :=
  let ⟨f, p, i⟩ := h; ⟨f, p, s i⟩
def must : Back ((G ⊕ X) ⊕ Z) X S N → Backlog R X U Y Key Pub V P S N → Prop
  | .label j .., l | .key j, l => Begun j l
  | .prove σ j j' _, l => Begun j l ∧ Begun j' l ∧ rel σ ((k j).1, (k j').1)
  | _, _ => True
def Made (j : ℕ) (x : Key × Pub) : Prop := x ∈ (fixed (fun x => g (.inl (.inl x))) (L.keygen j)).support
def answers : (q : Back ((G ⊕ X) ⊕ Z) X S N) → q.Reply (Hashes R X U V) Y Key Pub P → Prop
  | .pass c, r => r = g c
  | .pub j _, p => p = (k j).2 ∧ Made L g j (k j)
  | .label j _ x, y => y = L.label (k j).1 (k j).2 (g (.inl (.inr x)))
  | _, _ => True
variable {rel} (Γ : System rel V P K)
theorem real_along {Post : α → Backlog R X U Y Key Pub V P S N → Prop} (F : Front R X U Y Key Pub V P S N α) :
    ∀ l (s : Fin N → Option (Key × Pub)), (∀ k, (∀ j, ∀ x ∈ s j, k j = x) → Along (must rel k) (answers L g k) Post F l) →
    (∀ j, Begun j l → (s j).isSome) → (∀ j, ∀ x ∈ s j, Made L g j x) → Proven Γ (fun x => g (.inr x)) (Backlog.proofs l) →
    ∀ r ∈ (fixed g ((record F l).serve (L.realBack Γ) s)).support, Proven Γ (fun x => g (.inr x)) (Backlog.proofs r.1.2) ∧ Post r.1.1 r.1.2 := by
  have ex (s : Fin N → Option (Key × Pub)) : ∃ k : Fin N → Key × Pub, ∀ j, ∀ x ∈ s j, k j = x :=
    ⟨fun j => (s j).getD (fixed (fun x => g (.inl (.inl x))) (L.keygen 0)).support_nonempty.some, fun j x e => by simp [Option.mem_def.1 e]⟩
  induction F with
  | ret a => intro l s h _ _ p r hr; cases (PMF.mem_support_pure_iff ..).1 hr; exact ⟨p, let ⟨k, e⟩ := ex s; h k e⟩
  | draw d f ih =>
    intro l s h b m p r hr
    obtain ⟨c, -, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
    exact ih c l s (fun k e => h k e c) b m p r hr
  | ask x f ih =>
    intro l s h b m p r hr
    rw [show (record (.ask x f) l).serve (L.realBack Γ) s = L.realBack Γ x s >>= fun r =>
      (record (f r.1) (⟨x, r.1⟩ :: l)).serve (L.realBack Γ) r.2 from rfl, fixed_seq, PMF.mem_support_bind_iff] at hr
    obtain ⟨⟨y, s'⟩, hy, hr⟩ := hr
    obtain ⟨k₀, e₀⟩ := ex s
    have mu := (h k₀ e₀).1
    have same (n : ∀ j f, x ≠ .pub j f) j (i : Begun j (⟨x, y⟩ :: l)) : (s j).isSome := by
      obtain ⟨f, q, i⟩ := i
      exact (List.mem_cons.1 i).elim (fun e => (n j f (congrArg (·.1) e).symm).elim) fun i => b j ⟨f, q, i⟩
    cases x with
    | pass c =>
      obtain ⟨rfl, rfl⟩ : y = g c ∧ s' = s := by simpa [Labelling.realBack, PMF.pure_map] using hy
      exact ih _ _ _ (fun k e => (h k e).2 _ rfl) (same nofun) m p r hr
    | key j =>
      obtain ⟨rfl, rfl⟩ : y = _ ∧ s' = s := by simpa [Labelling.realBack] using hy
      exact ih _ _ _ (fun k e => (h k e).2 _ trivial) (same nofun) m p r hr
    | label j f x =>
      obtain ⟨κ, e⟩ := Option.isSome_iff_exists.1 (b j mu)
      obtain ⟨rfl, rfl⟩ : y = L.label κ.1 κ.2 (g (.inl (.inr x))) ∧ s' = s := by simpa [Labelling.realBack, e, Labelling.key] using hy
      exact ih _ _ _ (fun k e' => (h k e').2 _ (by rw [answers, e' j κ e])) (same nofun) m p r hr
    | prove σ j j' f =>
      obtain ⟨κ, e⟩ := Option.isSome_iff_exists.1 (b j mu.1)
      obtain ⟨κ', e'⟩ := Option.isSome_iff_exists.1 (b j' mu.2.1)
      simp only [Labelling.realBack, e, e', fixed_map, PMF.mem_support_map_iff, Prod.mk.injEq] at hy
      obtain ⟨π, hπ, rfl, rfl⟩ := hy
      refine ih _ _ _ (fun k e => (h k e).2 _ trivial) (same nofun) m (List.forall_mem_cons.2 ⟨⟨(κ.1, κ'.1), ?_, ?_⟩, p⟩) r hr
      · rw [← e₀ j κ e, ← e₀ j' κ' e']; exact mu.2.2
      · rwa [own, fixed_via g _ (fun x => g (.inr x)) fun _ => rfl] at hπ
    | pub j f =>
      simp only [Labelling.realBack, fixed_map, PMF.mem_support_map_iff, Prod.mk.injEq, fixed_left] at hy
      obtain ⟨κ, hκ, rfl, rfl⟩ := hy
      have old : ∀ x ∈ s j, κ = x := fun x e => by simpa [Labelling.key, Option.mem_def.1 e] using hκ
      have new : Made L g j κ := by
        rcases e : s j with _ | x
        · rwa [e] at hκ
        · exact old x e ▸ m j x e
      refine ih _ (⟨.pub j _, κ.2⟩ :: l) (update s j (some κ)) (fun k e => ?_) (fun i b' => ?_) (fun i x e => ?_) p r hr
      · have := e j κ (update_self ..)
        refine (h k fun i x e' => ?_).2 _ ⟨by rw [this], this ▸ new⟩
        by_cases d : i = j
        · subst d; rw [this, old x e']
        · exact e i x (by rwa [update_of_ne d])
      · by_cases d : i = j
        · simp [d]
        · obtain ⟨f, q, b'⟩ := b'
          rw [update_of_ne d]
          exact (List.mem_cons.1 b').elim (fun e => (d (by cases e; rfl)).elim) fun b' => b i ⟨f, q, b'⟩
      · by_cases d : i = j
        · subst d; cases (update_self ..).symm.trans e; exact new
        · exact m i x (by rwa [update_of_ne d] at e)
theorem real_ends {Post : α → Backlog R X U Y Key Pub V P S N → Prop} {F : Front R X U Y Key Pub V P S N α}
    (h : ∀ k, Along (must rel k) (answers L g k) Post F []) : ∀ r ∈ (fixed g (L.real Γ (record F []))).support,
    Proven Γ (fun x => g (.inr x)) (Backlog.proofs r.2) ∧ Post r.1 r.2 := fun r hr => by
  rw [Labelling.real, fixed_map, PMF.mem_support_map_iff] at hr
  obtain ⟨r, hr, rfl⟩ := hr
  exact real_along L g Γ F [] _ (fun k _ => h k) (fun _ ⟨_, _, i⟩ => nomatch i) (fun _ _ e => by cases e) nofun r hr
/-- A run on fixed answers that the real back can give is a run on the real back. -/
theorem real_reach {Post : α → Backlog R X U Y Key Pub V P S N → Prop} (an : (q : Back ((G ⊕ X) ⊕ Z) X S N) → q.Reply (Hashes R X U V) Y Key Pub P)
    (ok : ∀ q, answers L g k q (an q)) (ky : ∀ j, an (.key j) = some (k j).1)
    (pf : ∀ σ j j' f, an (.prove σ j j' f) ∈ (fixed (fun x => g (.inr x)) (Γ.prove σ ((k j).1, (k j').1))).support)
    (F : Front R X U Y Key Pub V P S N α) : ∀ l (s : Fin N → Option (Key × Pub)), Along (must rel k) (answers L g k) Post F l →
    (∀ j, Begun j l → s j = some (k j)) → (∀ j, ∀ x ∈ s j, x = k j) → ∀ r ∈ (fixed an (record F l)).support,
    r ∈ (fixed g (Prod.fst <$> (record F l).serve (L.realBack Γ) s)).support := by
  induction F with
  | ret a => exact fun l s _ _ _ r hr => hr
  | draw d f ih =>
    intro l s h b m r hr
    obtain ⟨c, hc, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
    exact (PMF.mem_support_bind_iff ..).2 ⟨c, hc, ih c l s (h c) b m r hr⟩
  | ask x f ih =>
    intro l s h b m r hr
    rw [show (record (.ask x f) l).serve (L.realBack Γ) s = L.realBack Γ x s >>= fun r =>
      (record (f r.1) (⟨x, r.1⟩ :: l)).serve (L.realBack Γ) r.2 from rfl, _root_.map_bind, fixed_seq, PMF.mem_support_bind_iff]
    have same (n : ∀ j f, x ≠ .pub j f) j (i : Begun j (⟨x, an x⟩ :: l)) : s j = some (k j) := by
      obtain ⟨f, q, i⟩ := i
      exact (List.mem_cons.1 i).elim (fun e => (n j f (congrArg (·.1) e).symm).elim) fun i => b j ⟨f, q, i⟩
    have o := ok x
    cases x with
    | pub j u =>
      refine ⟨(an _, update s j (some (k j))), ?_, ih _ _ _ (h.2 _ o) (fun i b' => ?_) (fun i x e => ?_) r hr⟩
      · simp only [Labelling.realBack, fixed_map, PMF.mem_support_map_iff, fixed_left]
        refine ⟨k j, ?_, by rw [o.1]⟩
        rcases e : s j with _ | x
        exacts [o.2, by simp [Labelling.key, m j x e]]
      · by_cases d : i = j
        · simp [d]
        · obtain ⟨f, q, b'⟩ := b'
          exact (update_of_ne d ..).trans ((List.mem_cons.1 b').elim (fun e => (d (by cases e; rfl)).elim) fun b' => b i ⟨f, q, b'⟩)
      · by_cases d : i = j
        · subst d; exact (Option.some.inj ((update_self i _ s).symm.trans e)).symm
        · exact m i x ((update_of_ne d ..).symm.trans e)
    | prove σ j j' u =>
      refine ⟨(an _, s), ?_, ih _ _ _ (h.2 _ o) (same nofun) m r hr⟩
      simp only [Labelling.realBack, b j h.1.1, b j' h.1.2.1, fixed_map, PMF.mem_support_map_iff]
      exact ⟨_, by rw [own, fixed_via g _ (fun x => g (.inr x)) fun _ => rfl]; exact pf _ _ _ _, rfl⟩
    | pass c => exact ⟨(an _, s), by simpa [Labelling.realBack, PMF.pure_map, answers] using o, ih _ _ _ (h.2 _ o) (same nofun) m r hr⟩
    | key j => exact ⟨(an _, s), by simp [Labelling.realBack, b j h.1, ky], ih _ _ _ (h.2 _ o) (same nofun) m r hr⟩
    | label j u x => exact ⟨(an _, s), by simpa [Labelling.realBack, b j h.1, Labelling.key, answers] using o, ih _ _ _ (h.2 _ o) (same nofun) m r hr⟩
omit L g Γ k in
theorem onTables : OnTables := by
  intro G X U Z α R V νG νX ν p a ha
  let E := world (.random νG) νX ν
  let law : (q : (G ⊕ X) ⊕ Z) → PMF (Hashes R X U V q) := fun | .inl (.inl x) => νG x | .inl (.inr x) => νX x | .inr x => ν x
  let T (s : E.σ) : (q : (G ⊕ X) ⊕ Z) → Option (Hashes R X U V q) := fun | .inl (.inl x) => s.1.1 x | .inl (.inr x) => s.1.2 x | .inr x => s.2 x
  have one {Q} {A : Q → Type} (μ : (q : Q) → PMF (A q)) x t : ∀ r ∈ ((Env.random μ).answer x t).support,
      r.2 = update t x (some r.1) ∧ (t x = some r.1 ∨ t x = none ∧ r.1 ∈ (μ x).support) := fun r hr => by
    simp only [Env.random] at hr; split at hr <;> rename_i e
    · cases (PMF.mem_support_pure_iff ..).1 hr; exact ⟨by rw [← e]; exact (update_eq_self ..).symm, .inl e⟩
    · obtain ⟨v, hv, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr; exact ⟨rfl, .inr ⟨e, hv⟩⟩
  have step x s : ∀ r ∈ (E.answer x s).support, T r.2 = update (T s) x (some r.1) ∧ (T s x = some r.1 ∨ T s x = none ∧ r.1 ∈ (law x).support) := by
    intro r hr
    rcases x with (x | x) | x <;> replace hr := (PMF.mem_support_map_iff ..).1 hr <;> obtain ⟨r, hr, rfl⟩ := hr
    case' inl.inl | inl.inr => replace hr := (PMF.mem_support_map_iff ..).1 hr; obtain ⟨r, hr, rfl⟩ := hr
    all_goals
      obtain ⟨e, o⟩ := (by first | exact one (A := fun _ => U) νX x _ r hr | exact one _ x _ r hr : r.2 = update _ x (some r.1) ∧ _)
      refine ⟨eq_update_iff.2 ⟨(congrFun e x).trans (update_self ..), fun y n => ?_⟩, o⟩
      rcases y with (y | y) | y <;> first | rfl | exact (congrFun e y).trans (update_of_ne (fun d => n (by rw [d])) ..)
  have key s : (∀ x, ∀ v ∈ T s x, v ∈ (law x).support) → ∀ r ∈ (lawWith E.answer p s).support, ∃ g, (∀ x, g x ∈ (law x).support) ∧
      (∀ x, ∀ v ∈ T s x, g x = v) ∧ r.1 ∈ (fixed g p).support := by
    clear ha
    induction p generalizing s with
    | ret a =>
      intro h r hr
      refine ⟨fun x => (T s x).getD (law x).support_nonempty.some, fun x => ?_, fun x v e => by simp [Option.mem_def.1 e],
        by cases (PMF.mem_support_pure_iff ..).1 hr; simp [fixed]⟩
      rcases e : T s x with _ | v
      exacts [by simpa [e] using (law x).support_nonempty.some_mem, by simpa [e] using h x v e]
    | draw d f ih =>
      intro h r hr
      obtain ⟨c, hc, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
      exact (ih c s h r hr).imp fun g e => ⟨e.1, e.2.1, (PMF.mem_support_bind_iff ..).2 ⟨c, hc, e.2.2⟩⟩
    | ask x f ih =>
      intro h r hr
      obtain ⟨u, hu, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
      obtain ⟨e, o⟩ := step x s u hu
      obtain ⟨g, a, b, c⟩ := ih u.1 u.2 (fun y v i => by
        rw [e] at i; by_cases d : y = x
        · subst d; cases (update_self ..).symm.trans i; exact o.elim (h _ _) (·.2)
        · exact h y v (by rwa [update_of_ne d] at i)) r hr
      have gx : g x = u.1 := b x _ (e ▸ update_self ..)
      refine ⟨g, a, fun y v i => ?_, by rwa [← gx] at c⟩
      by_cases d : y = x
      · subst d; exact o.elim (fun o => gx.trans (Option.some.inj (o.symm.trans i))) fun o => nomatch o.1.symm.trans i
      · exact b y v (by rwa [e, update_of_ne d])
  obtain ⟨s, hs, ha⟩ := (PMF.mem_support_bind_iff ..).1 ha
  obtain ⟨r, hr, rfl⟩ := (PMF.mem_support_map_iff ..).1 ha
  obtain rfl : s = ((fun _ => none, fun _ => none), fun _ => none) := by
    simp [world, rom, Core.beside, Env.random, PMF.pure_map] at hs; exact hs
  obtain ⟨g, a, -, c⟩ := key _ (by rintro ((_ | _) | _) <;> nofun) r hr
  exact ⟨g, fun x => a (.inl (.inr x)), c⟩
/-- The statement has a proof in the log, if all proofs were made. -/
theorem mem_made {l : Backlog R X U Y Key Pub V P S N} (all : ∀ x ∈ l.proofs, x.2 ≠ none) {σ j j' f π} (i : ⟨.prove σ j j' f, π⟩ ∈ l) :
    σ ∈ statements l.proofs :=
  have : (σ, π) ∈ l.proofs := List.mem_filterMap.2 ⟨_, i, rfl⟩
  List.mem_map.2 ⟨_, List.mem_filter.2 ⟨this, Option.isSome_iff_ne_none.2 (all _ this)⟩, rfl⟩
end Vrf.Transparency
