import Vrf.Transparency.Quantum.Proof.Lifts
import Vrf.Math.Tables
/-! # Second keys of honest public keys, the bound from hiding, and tests answered by checks -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Vrf.Transparency.Post
open Classical Common Vrf.Nizk Vrf.Core Vrf.Qrom Function Labelling
open scoped ENNReal
section General
variable {Q Q' α κ σ τ : Type} {A : Q → Type} {A' : Q' → Type} {host : (x : Q) → σ → Prog Q' A' (A x × σ)} {gen : Prog Q' A' κ}
  {key : σ → Option κ} {bad : κ → Prop}
/-- The host makes a value once, by `gen`, and keeps it. -/
def Once (host : (x : Q) → σ → Prog Q' A' (A x × σ)) (gen : Prog Q' A' κ) (key : σ → Option κ) : Prop := ∀ c s,
  Leaves (fun r => key r.2 = key s) (host c s) ∨ key s = none ∧ ∃ f, host c s = gen >>= f ∧ ∀ k, Leaves (fun r => key r.2 = some k) (f k)
theorem Once.le (o : Once host gen key) (W : Env Q' A') {ε : ℝ≥0∞} (hg : ∀ e, mean (lawWith W.answer gen e) (fun r => ind (bad r.1)) ≤ ε)
    (p : Prog Q A α) {s} (hs : key s = none) : W.law ((fun r => ∃ k ∈ key r.2, bad k) <$> p.serve host s) True ≤ ε := by
  rw [Env.law_true]
  refine mean_le _ fun e _ => ?_
  rw [mean_lawWith_map, mean_lawWith_serve]
  let Ψ (u : σ × W.σ) : ℝ≥0∞ := (key u.1).elim ε fun k => ind (bad k)
  refine (mean_mono _ fun r _ => ?_).trans ((mean_lawWith_le_potential (Ψ := Ψ) (fun c u => ?_) p _).trans (by simp [Ψ, hs]))
  · simp only [Ψ]; cases key r.2.1 <;> simp
  rw [Common.under, mean_map]
  rcases o c u.1 with h | ⟨h, f, e, hf⟩
  · exact mean_le _ fun r hr => by simp only [Ψ, lawWith_leaves h _ r hr, le_refl]
  · rw [e, mean_lawWith_seq]
    refine (mean_mono _ fun r _ => mean_le _ fun r' hr => ?_).trans ((hg u.2).trans (by simp [Ψ, h]))
    simp [Ψ, lawWith_leaves (hf r.1) _ r' hr]
theorem Once.steady (o : Once host gen key) {W : Env Q' A'} (hW : Math.Steady W) (p : Prog Q A α) {s} (hs : key s = none) :
    W.Pr ((fun r => ∃ k ∈ key r.2, bad k) <$> p.serve host s) ≤ W.Pr (bad <$> gen) := hW.pr_le fun g => by
  rw [← Env.law_fixed, ← Env.law_fixed]
  refine o.le _ (fun e => le_of_eq ?_) p hs
  simp only [Env.law_true, mean_lawWith_map]; exact (mean_pure (α := Unit) () fun s => mean (lawWith (Env.fixed g).answer gen s) fun r => ind (bad r.1)).symm
theorem Once.stay (o : Once host gen key) (bad : κ → Prop) (x s) (d : ∃ k ∈ key s, bad k) : Leaves (fun r => ∃ k ∈ key r.2, bad k) (host x s) := by
  rcases o x s with h | ⟨h, -⟩
  · exact leaves_mono h fun r e => e ▸ d
  · simp [h] at d
/-- Two hosts that agree until the first is dead. -/
theorem until_dead {host' : (x : Q) → τ → Prog Q' A' (A x × τ)} {Inv : σ → τ → Prop} {Dead : σ → Prop}
    (step : ∀ x s t, Inv s t → Twin (fun r r' => r.1 = r'.1 ∧ Inv r.2 r'.2) (host x s) (host' x t) ∨ Leaves (fun r => Dead r.2) (host x s))
    (stay : ∀ x s, Dead s → Leaves (fun r => Dead r.2) (host x s)) (p : Prog Q A Prop) {s t} (i : Inv s t) (W : Env Q' A') :
    |W.Pr (Prod.fst <$> p.serve host s) - W.Pr (Prod.fst <$> p.serve host' t)| ≤ W.Pr ((fun r => Dead r.2) <$> p.serve host s) := by
  have one (f : Prop → Prop) : W.Pr ((fun r => f r.1) <$> p.serve host s) ≤
      W.Pr ((fun r => f r.1) <$> p.serve host' t) + W.Pr ((fun r => Dead r.2) <$> p.serve host s) := by
    have a := (Order.Keeps.below (A := fun r => f r.1 ∧ ¬ Dead r.2) (B := fun r => f r.1) (Inv := fun _ => Inv) (Dead := fun _ => Dead)
      (fun x _ s t _ => step x s t) (fun x _ s _ => stay x s) (fun _ _ _ _ _ _ h => h.1) (fun _ _ _ _ d h => h.2 d) (Order.keeps_free p) i).pr W
    have b := W.pr_le_add_of_imp (p.serve host s) (A := fun r => f r.1) (B := fun r => f r.1 ∧ ¬ Dead r.2) (C := fun r => Dead r.2)
      fun r _ h => or_iff_not_imp_right.2 fun d => ⟨h, d⟩
    linarith
  have a := one id
  have b := one Not
  rw [← Functor.map_map Prod.fst Not, ← Functor.map_map Prod.fst Not, Env.pr_not, Env.pr_not] at b
  simp only [id] at a
  rw [abs_le]; constructor <;> linarith
end General
variable {G X U Y Key Pub Z P K S α : Type} {R : G → Type} {V : Z → Type} {N : ℕ} (L : Labelling R U Y Key Pub)

/-- Statements name public keys that the back has given out. -/
def named (pubs : S → List Pub) : Order (Back.Reply (X := X) (N := N) (S := S) (Hashes R X U V) Y Key Pub P) (List Pub) :=
  ⟨fun | .prove s .., m => pubs s ⊆ m | _, _ => True, fun | .pub .., m, p => p :: m | _, m, _ => m⟩
theorem named_grows {pubs : S → List Pub} (c : Back ((G ⊕ X) ⊕ Z) X S N) (m r) :
    m ⊆ (named (R := R) (U := U) (V := V) (Y := Y) (Key := Key) (P := P) pubs).next c m r := by
  cases c <;> first | exact fun _ => id | exact List.subset_cons_self ..
theorem run_named [NeZero N] (cut b) (A : Attacker R X U Y Key Pub V P N) : (named Says.pubs).Keeps (fun _ _ => True) (run cut b A) [] := by
  refine ⟨trivial, fun p => Order.Keeps.map ((Order.Keeps.serve (J := fun (t : Books X Y Pub N) (m : List Pub) => t.pub ∈ m) (fun c t m i => ?_) A
    List.mem_cons_self).mono fun _ _ _ => trivial)⟩
  have loop {β γ} {f : β → Front R X U Y Key Pub V P (Says U Y Pub) N γ} {m} (h : ∀ x, (named Says.pubs).Keeps (fun _ m' => m' = m) (f x) m) (l : List β) :
      (named Says.pubs).Keeps (fun _ m' => m' = m) (l.mapM f) m := by
    induction l with
    | nil => rfl
    | cons a l ih => rw [List.mapM_cons]; exact (h a).bind fun _ _ e => by subst e; exact ih.bind fun _ _ e => Order.Keeps.pure e
  cases c <;> simp only [front] <;> (try split) <;> (try exact i)
  case lookup.isFalse =>
    refine .bind (loop (m := m) (fun _ => ?_) _) fun _ _ e => e ▸ ⟨by simpa [named, Says.pubs] using i, fun _ => i⟩
    exact ⟨trivial, fun _ => ⟨trivial, fun _ => rfl⟩⟩
  case rotate.isTrue =>
    refine .bind (Post := fun p m' => m' = p :: m) (.call trivial fun _ => rfl) fun p _ e => e ▸ ?_
    refine .bind (loop (m := p :: m) (fun _ => ?_) _) fun _ _ e => e ▸ .bind (loop (m := p :: m) (fun _ => ?_) _) fun _ _ e => e ▸ List.mem_cons_self
    exacts [⟨trivial, fun _ => rfl⟩, ⟨by simp [named, Says.pubs, i], fun _ => rfl⟩]
  all_goals exact ⟨trivial, fun _ => i⟩
/-- On steady oracles, the real game names a public key with two keys only if key generation gives one. -/
theorem doubles_namer {rel : S → Key × Key → Prop} (Γ : System rel V P K) {pubs : S → List Pub} (keep) {F : Front R X U Y Key Pub V P S N α} {Po}
    (hF : (named pubs).Keeps Po F []) {W : Env _ (Hashes R X U V)} (hW : Math.Steady W) :
    doubles L.opens W (namer L Γ pubs keep F) ≤ ∑ j : Fin N, lonely L W j := by
  have a : (named pubs).Keeps (fun r m => r.2.flatMap pubs ⊆ m) (noting F) [] := by
    rw [noting_eq]
    suffices ∀ m (l : List S), (named pubs).Keeps Po F m → l.flatMap pubs ⊆ m → (named pubs).Keeps (fun r m => r.2.flatMap pubs ⊆ m) (F.serve note l) m from
      this _ _ hF (by simp)
    clear hF
    induction F with
    | ret a => exact fun _ _ _ => id
    | draw _ _ ih => exact fun m l h i c => ih c m l (h c) i
    | ask x k ih =>
      intro m l h i
      cases x <;> refine ⟨h.1, fun r => ih r _ _ (h.2 r) ?_⟩ <;> first | exact i | exact List.subset_cons_of_subset _ i | skip
      exact List.append_subset.2 ⟨h.1, i⟩
  have b : (named pubs).Keeps (fun r m => r.2.flatMap pubs ⊆ m) (stored keep (noting F)) [] := by
    cases keep; exact a
    rw [stored_true]
    refine Order.Keeps.map (keeps_layer (fun c w m ok => ?_) a [])
    cases c <;> simp only [store]
    case prove => cases w.find? _; exacts [.map (.call ok fun _ => rfl), rfl]
    all_goals exact .map (.call ok fun _ => rfl)
  have once (j : Fin N) : Once (L.realBack (X := X) (N := N) Γ) (left (left (L.keygen j))) (· j) := fun c s => by
    cases c <;> simp only [realBack]
    case pub i _ =>
      by_cases e : j = i
      · subst e; cases e : s j
        · exact .inr ⟨rfl, _, rfl, fun _ => update_self ..⟩
        · exact .inl (update_self ..)
      · exact .inl (Hop.leaves_map _ fun _ => update_of_ne e ..)
    case label => exact .inl (Hop.leaves_bind (Hop.leaves_true _) fun _ _ _ => rfl)
    case key => exact .inl rfl
    case prove => split; exacts [.inl (Hop.leaves_map _ fun _ => rfl), .inl rfl]
    exact .inl (Hop.leaves_map _ fun _ => rfl)
  have c := b.leaves (h := L.realBack Γ) (Inv := fun m s => ∀ p ∈ m, ∃ j, ∃ k ∈ s j, k.2 = p) (s := fun _ => none) (fun c m s _ i => ?_) nofun
  · rw [doubles, namer, real, Functor.map_map, Functor.map_map]
    refine (pr_mono_leaves W (B := fun r => ∃ j ∈ (Finset.univ : Finset (Fin N)), ∃ k ∈ r.2 j, Double L.opens k.2) (leaves_mono c ?_)).trans ?_
    · rintro r ⟨m, s, i⟩ ⟨p, hp, d⟩
      obtain ⟨j, k, e, rfl⟩ := i p (s hp)
      exact ⟨j, by simp, k, e, d⟩
    refine le_trans ?_ (Finset.sum_le_sum fun j _ => (once j).steady hW (stored keep (noting F)) (s := fun _ => none) rfl)
    simp only [Env.Pr, Env.law_map, ← mean_ind_true, mean_map]
    rw [← ENNReal.toReal_sum fun _ _ => mean_ind_ne_top _ _]
    exact ENNReal.toReal_mono (ENNReal.sum_ne_top.2 fun _ _ => mean_ind_ne_top _ _) (mean_ind_exists_le _ _ _)
  cases c <;> simp only [realBack]
  case pub j _ _ =>
    refine leaves_map_iff.2 (leaves_mono (A := fun k => ∀ k' ∈ s j, k = k') ?_ fun k e p hp => ?_)
    · cases s j
      · exact leaves_mono (Hop.leaves_true _) fun _ _ => nofun
      · exact fun _ e => Option.some.inj e
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨j, k, update_self .., rfl⟩
    obtain ⟨j', k', e', rfl⟩ := i p hp
    by_cases n : j' = j
    · subst n; exact ⟨j', k, update_self .., by rw [e k' e']⟩
    · exact ⟨j', k', (update_of_ne n ..).trans e', rfl⟩
  case label => exact Hop.leaves_bind (Hop.leaves_true _) fun _ _ _ => i
  case key => exact i
  case prove => split; exacts [Hop.leaves_map _ fun _ => i, i]
  exact Hop.leaves_map _ fun _ => i

theorem privacyBound : PrivacyBound := by
  intro G X U Y Key Pub Z P K R V _ _ _ _ _ _ N _ L Γ T keep cut E νX E₀ ε q d h n A W F hcut hid hE hW hA hn
  refine (privacy G X U Y Key Pub Z P K R V N L Γ T keep cut E νX E₀ A hcut).trans (add_le_add_left ?_ _)
  have one b : max (gap Γ T W (only L.rel) (kept keep (asker L Says.pubs (Prod.fst <$> run cut b A))))
      (gap Γ T W (only L.rel) (kept keep (asker L Says.pubs ((¬ ·.1) <$> run cut b A)))) +
      doubles L.opens W (namer L Γ Says.pubs keep (run cut b A)) ≤ ε q d h n + ∑ j : Fin N, lonely L W j := by
    have c := run_counted cut b hA (i := 0) (l := 0) (D := 0) (fun _ => le_rfl) nofun
    have g (f : Prop × Option (Fin N) → Prop) := hid _ _ _ (only L.rel) (asker L Says.pubs (f <$> run cut b A)) q d h n (hE.beside νX)
      (fun s w e => by
        rw [only] at e; split at e
        · cases e; exact (Exists.choose_spec ‹∃! _, _›).1
        · cases e) (asker_lifts L _ (Counted.map (by simpa using c) f) (Law.calls_map.2 (hn b)))
    exact add_le_add (max_le (g _) (g _)) (doubles_namer L Γ keep (run_named cut b A) hW)
  rw [Fintype.sum_bool]; linarith [one false, one true]

def openHost : (c : Tell ((G ⊕ X) ⊕ Z) X ⊕ Key) → Option Pub →
    Teller R X U Y Pub V (Two (Tell.Reply (Hashes R X U V) Y Pub) (fun _ => Bool) c × Option Pub)
  | .inl (.pass c), s => (·, s) <$> call (Tell.pass c)
  | .inl .pub, _ => (fun p => (p, some p)) <$> call Tell.pub
  | .inl (.label x), _ => do let p : Pub ← call Tell.pub; (·, some p) <$> call (Tell.label x)
  | .inr k, s => pure (s.any (L.opens · k), s)
theorem opened_eq (D : Prober _ (Hashes R X U V) X Y Key Pub Prop) : opened L D = Prod.fst <$> D.serve (openHost L) none := by
  unfold opened; congr 2; funext c s; rcases c with (_ | _ | _) | _ <;> rfl
theorem opened_holds : Opened := by
  intro G X U Y Key Pub Z R V _ _ _ _ _ L D
  have : ∀ c : Tell ((G ⊕ X) ⊕ Z) X ⊕ Key, Nonempty (Two (Tell.Reply (Hashes R X U V) Y Pub) (fun _ => Bool) c) := by
    rintro ((_ | _ | _) | _) <;> infer_instance
  rw [opened_eq]
  refine ⟨fun W j ε hW hs => ?_, fun o j q d h c => Counted.map (counted_serve (n := 0) c ?_ _ (own_zero ?_)) _,
    fun m c => Law.calls_map.2 (calls_serve_le ?_ c _)⟩
  · have o₁ : Once (realGen (X := X) (V := V) L j) (left (left (L.keygen j))) id := by
      rintro ((c | _ | x) | k) (_ | s)
      all_goals first | exact .inl rfl | exact .inl (Hop.leaves_map _ fun _ => rfl) | exact .inr ⟨rfl, _, rfl, fun _ => rfl⟩ |
        exact .inr ⟨rfl, _, rfl, fun _ _ => rfl⟩ | exact .inl fun _ => rfl
    have o₂ : Once (idealGen (X := X) (V := V) L j) (left (left (L.fake j))) Prod.fst := by
      rintro ((c | _ | x) | k) ⟨_ | s, T⟩
      all_goals first | exact .inl rfl | exact .inl (Hop.leaves_map _ fun _ => rfl) | exact .inr ⟨rfl, _, rfl, fun _ => rfl⟩ |
        exact .inr ⟨rfl, _, rfl, fun _ => Hop.leaves_map _ fun _ => rfl⟩
    have a := until_dead (host := realGen L j) (host' := fun x (u : Option Pub × Option (Key × Pub)) =>
      (fun r => (r.1.1, r.1.2, r.2)) <$> (openHost L x u.1).serve (L.realGen j) u.2)
      (Inv := fun s u => u = (s.map (·.2), s) ∧ ∀ k ∈ s, L.opens k.2 k.1) (Dead := fun s => ∃ k ∈ s, Double L.opens k.2) ?_
      (o₁.stay _) D (s := none) (t := (none, none)) ⟨rfl, nofun⟩ W
    have b := until_dead (host := idealGen L j) (host' := fun x (u : Option Pub × Option Pub × List (X × Y)) =>
      (fun r => (r.1.1, r.1.2, r.2)) <$> (openHost L x u.1).serve (L.idealGen j) u.2)
      (Inv := fun s u => u = (s.1, s)) (Dead := fun s => ∃ p ∈ s.1, ∃ k, L.opens p k) ?_
      (o₂.stay _) D (s := (none, [])) (t := (none, none, [])) rfl W
    · have a' := a.trans (o₁.steady hW D rfl)
      have ε0 : 0 ≤ ε := by
        obtain ⟨e, -⟩ := W.start.support_nonempty
        exact le_trans ENNReal.toReal_nonneg (hs _ (fun c => W.answer (.inl (.inl c))) e 0)
      have b' := b.trans (W.pr_le_ofReal ε0 (o₂.le W (fun e => ?_) D rfl))
      · rw [fresh, fresh_eq, serve_map, serve_map, serve_serve_pair, serve_serve_pair]
        simp only [Functor.map_map]
        have t : ∀ x y u v δ : ℝ, |x - u| ≤ δ → |y - v| ≤ ε → |x - y| ≤ |u - v| + δ + ε := fun x y u v δ h h' => by
          rw [abs_le] at *; constructor <;> linarith [h.1, h.2, h'.1, h'.2, le_abs_self (u - v), neg_abs_le (u - v)]
        exact t _ _ _ _ _ a' b'
      · rw [left, left, lawWith_via, lawWith_via, ← ENNReal.ofReal_toReal (mean_ind_ne_top _ _), mean_ind]
        exact ENNReal.ofReal_le_ofReal (hs _ _ _ j)
    · rintro ((c | _ | x) | k) s _ rfl <;> simp only [openHost, idealGen, Labelling.idealGen, serve_map, serve_seq, serve_call, serve_pure,
        Functor.map_map, bind_map_left, _root_.map_bind, keyless_some, left_pure, pure_bind, map_pure]
      · exact .inl (.maps _ fun _ => ⟨rfl, rfl⟩)
      · exact .inl (.maps _ fun _ => ⟨rfl, rfl⟩)
      · exact .inl (.binds _ fun _ => .maps _ fun _ => ⟨rfl, rfl⟩)
      · refine or_iff_not_imp_right.2 fun n => .pure ⟨?_, rfl⟩
        cases e : s.1; rfl
        exact (decide_eq_false fun o => n ⟨_, e, k, o⟩).symm
    · have hk (s : Option (Key × Pub)) (i : ∀ k ∈ s, L.opens k.2 k.1) :
          Leaves (fun k => L.opens k.2 k.1) (left (left (L.key j s)) : World (Pubs R X U) V _) := by
        cases s
        · exact leaves_left (leaves_left (leaves_mono (L.honest j) fun _ => And.left))
        · exact i _ rfl
      rintro ((c | _ | x) | k) s _ ⟨rfl, i⟩ <;> simp only [openHost, realGen, Labelling.realGen, serve_map, serve_seq, serve_call, serve_pure,
        Functor.map_map, bind_map_left, _root_.map_bind, key_some, left_pure, pure_bind, map_pure]
      · exact .inl (.maps _ fun _ => ⟨rfl, rfl, i⟩)
      · exact .inl (((Twin.refl _).leaves (hk s i) (hk s i)).mono fun _ _ e => e.1 ▸ ⟨rfl, rfl, by simpa using e.2.1⟩).map
      · exact .inl (((Twin.refl _).leaves (hk s i) (hk s i)).bind fun _ _ e => e.1 ▸ .binds _ fun _ => .pure ⟨rfl, rfl, by simpa using e.2.1⟩)
      · refine or_iff_not_imp_right.2 fun n => .pure ⟨?_, rfl, i⟩
        cases s with
        | none => rfl
        | some s => exact decide_eq_decide.2 ⟨fun e => e ▸ i s rfl, fun o => by_contra fun e => n ⟨s, rfl, _, _, e, i s rfl, o⟩⟩
  · rintro ((c | _ | x) | k) s hx <;> try cases hx
    exacts [⟨_, reads_call rfl id, rfl⟩, ⟨pure _, trivial, rfl⟩]
  · rintro ((c | _ | x) | k) s hx <;> try exact (hx rfl).elim
    exacts [Law.calls_map.2 (z_call rfl), z_bind (z_call rfl) fun _ => Law.calls_map.2 (z_call rfl)]
  · rintro ((c | _ | x) | k) s
    exacts [Law.calls_map.2 (z_call rfl), Law.calls_map.2 (z_call rfl), z_bind (z_call rfl) fun _ => Law.calls_map.2 (Hop.calls_one _), trivial]
end Vrf.Transparency.Post
