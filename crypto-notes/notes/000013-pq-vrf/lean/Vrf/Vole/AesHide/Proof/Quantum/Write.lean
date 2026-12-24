import Vrf.Vole.AesHide.Proof.Quantum.Costs
import Vrf.Vole.AesHide.Proof.Shape
/-! # A digest at a point of a new table may be drawn ahead and written there -/
noncomputable section
namespace Vrf.Vole.Cipher
open Classical Common Nizk Gadget Shape Finset Function Moves
open scoped ENNReal
attribute [local irreducible] List.finRange

section First
variable {Z α : Type} {V : Z → Type} (mk : Z → Prop) (g : (z : Z) → V z)
/-- The first marked call. -/
def firstAt : Prog Z V α → Option Z
  | .ret _ => none
  | .draw p k => firstAt (k p.support_nonempty.some)
  | .ask z k => if mk z then some z else firstAt (k (g z))
variable {mk g}
theorem firstAt_congr {g' : (z : Z) → V z} (h : ∀ z, ¬ mk z → g z = g' z) (p : Prog Z V α) : firstAt mk g p = firstAt mk g' p := by
  induction p with
  | ret a => rfl
  | draw l k ih => exact ih _
  | ask z k ih => unfold firstAt; split; rfl; next n => rw [h z n, ih]
theorem firstAt_some {p : Prog Z V α} {z} (h : firstAt mk g p = some z) : mk z ∧ ∃ e ∈ trace g p, e.1 = z := by
  induction p with
  | ret a => cases h
  | draw l k ih => exact ih _ h
  | ask x k ih =>
    unfold firstAt at h; split at h
    · next m => cases h; exact ⟨m, ⟨_, g _⟩, by simp [trace], rfl⟩
    · exact (ih _ h).imp_right fun ⟨e, a, b⟩ => ⟨e, List.mem_append_left _ a, b⟩
theorem firstAt_none {p : Prog Z V α} (h : firstAt mk g p = none) : ∀ e ∈ trace g p, ¬ mk e.1 := by
  induction p with
  | ret a => exact fun _ h => nomatch h
  | draw l k ih => exact ih _ h
  | ask x k ih =>
    unfold firstAt at h; split at h
    · cases h
    · next m => exact fun e he => (List.mem_append.1 he).elim (ih _ h e) fun he => by cases List.mem_singleton.1 he; exact m
end First

variable {P : Params} {α : Type} {t : Fin 5} {y : Fin 5 → Option Dg}
def getD (u : Ω P) : Pt P → Dg
  | .salt s => u.1 (.salt s) | .coins a b => u.1 (.coins a b) | .first a b c d e => u.1 (.first a b c d e)
  | .second a b c => u.1 (.second a b c) | .third a b c => u.1 (.third a b c) | _ => 0
def setD (z : Pt P) (v : Dg) (u : Ω P) : Ω P := patch (· = .inl z) (cover (fun _ => some v) u) u
theorem setD_ne {z z' : Pt P} (h : z' ≠ z) (v) (u : Ω P) : (setD z v u).1 z' = u.1 z' := by simp [setD, patch, h]
theorem setD_snd (z : Pt P) (v) (u : Ω P) : (setD z v u).2 = u.2 := by simp [setD, patch]
theorem setD_self (z : Pt P) (v) (u : Ω P) : (setD z v u).1 z = (cover (fun _ => some v) u).1 z := by simp [setD, patch]
theorem getD_setD {z : Pt P} (h : linkOf (.inl z) = some t) (v) (u : Ω P) : getD (setD z v u) z = v := by
  cases z <;> first | cases h; done | exact setD_self ..
theorem setD_back (z : Pt P) (v) (u : Ω P) : setD z (getD u z) (setD z v u) = u := by
  refine Prod.ext (funext fun z' => ?_) ((setD_snd ..).trans (setD_snd ..))
  by_cases e : z' = z
  · subst e; rw [setD_self]; cases z' <;> first | rfl | exact setD_self ..
  · rw [setD_ne e, setD_ne e]
theorem patch_setD {S : Place P → Prop} {z : Pt P} (h : S (.inl z)) (k : linkOf (.inl z) = some t) (v) (B u : Ω P) :
    patch S (setD z v B) u = setD z v (patch S B u) := by
  refine Prod.ext (funext fun z' => ?_) (by simp only [patch, setD_snd])
  by_cases e : z' = z
  · subst e; rw [setD_self]; simp only [patch, if_pos h, setD_self]; cases z' <;> first | cases k; done | rfl
  · rw [setD_ne e]; simp only [patch, setD_ne e]
theorem cover_off {u u' : Ω P} (o) (h2 : u.2 = u'.2) {z : Z P} (k : linkOf z ≠ some t) (h : ∀ x, z = .inl x → u.1 x = u'.1 x) :
    tab (cover y u) z = tab (cover (update y t o) u') z := by
  rcases z with z | z | z
  · have := h z rfl
    cases z <;> simp only [tab, cover, this] <;> rw [update_of_ne fun e => k (congrArg some e)]
  · simp only [tab, cover, h2]
  · simp only [tab, cover, h2]
theorem cover_on (hy : y t = none) {z : Pt P} (k : linkOf (.inl z) = some t) (v) (u : Ω P) :
    tab (cover y (setD z v u)) (.inl z) = tab (cover (update y t (some v)) u) (.inl z) := by
  cases z <;> cases k <;> simp only [tab, cover, hy, update_self, setD_self, Option.getD]
theorem runW_eq {y y' : Fin 5 → Option Dg} {p : Prog (Z P) (V P) α} {u u' : Ω P} (h2 : u.2 = u'.2)
    (h : ∀ e ∈ trace (tab (cover y' u')) p, tab (cover y u) e.1 = tab (cover y' u') e.1)
    (off : ∀ z, (∀ e ∈ trace (tab (cover y' u')) p, e.1 ≠ .inl z) → u.1 z = u'.1 z) : runW y p u = runW y' p u' := by
  obtain ⟨a, b⟩ := trace_congr _ p h
  refine Prod.ext a (Prod.ext (funext fun z => ?_) h2)
  simp only [runW, stamp, b]
  split
  · next m => obtain ⟨e, m, c⟩ := m; have := h e m; rw [c] at this; exact this
  · next m => exact off z fun e a c => m ⟨e, a, c⟩

variable [Fintype (Pt P)]
theorem write (hy : y t = none) (p : Prog (Z P) (V P) α) (S : Place P → Prop) (u : Ω P)
    (H : ∀ v B, let D := trace (tab (cover (update y t (some v)) (patch S B u))) p
      ∀ e ∈ D, linkOf e.1 = some t → (∀ e' ∈ D, linkOf e'.1 = some t → e'.1 = e.1) ∧ ∀ z, e.1 = .inl z → S (.inl z))
    (f : α × Ω P → ℝ≥0∞) : (mean (unif (Ω P)) fun B => f (runW y p (patch S B u))) =
      mean (unif (Ω P)) fun B => mean (unif Dg) fun v => f (runW (update y t (some v)) p (patch S B u)) := by
  let sp (B : Ω P) := firstAt (linkOf · = some t) (tab (cover y (patch S B u))) p
  have sp' (v B) : sp B = firstAt (linkOf · = some t) (tab (cover (update y t (some v)) (patch S B u))) p :=
    firstAt_congr (fun z k => cover_off _ rfl k fun _ _ => rfl) p
  let s (x : Ω P × Dg) : Ω P × Dg := match sp x.1 with | some (.inl z) => (setD z x.2 x.1, getD x.1 z) | _ => x
  have inv : Involutive s := by
    rintro ⟨B, v⟩
    rcases e : sp B with _ | z | z
    · simp only [s, e]
    · have k := (firstAt_some e).1
      have : sp (setD z v B) = sp B := (sp' v _).trans ((firstAt_congr (fun x n => ?_) p).trans (sp' v B).symm)
      · simp only [s, e, this, setD_back, getD_setD k]
      · have := cover_off (y := update y t (some v)) (u := patch S (setD z v B) u) (u' := patch S B u) (some v)
          (by simp only [patch, setD_snd]) n fun x' c => by simp only [patch]; rw [setD_ne fun d => n (by rw [c, d]; exact k)]
        rwa [update_idem] at this
    · simp only [s, e]
  rw [← mean_const (unif Dg) (mean _ _), mean_comm]
  refine (mean_invol s inv fun x => f (runW y p (patch S x.1 u))).symm.trans (mean_congr _ fun B _ => mean_congr _ fun v _ => congrArg f ?_)
  rcases e : sp B with _ | z | z
  · simp only [s, e]
    exact runW_eq rfl (fun x m => cover_off _ rfl (firstAt_none ((sp' v B).symm.trans e) x m) fun _ _ => rfl) fun _ _ => rfl
  · obtain ⟨k, x, m, c⟩ := firstAt_some ((sp' v B).symm.trans e)
    obtain ⟨one, ins⟩ := H v B x m (c ▸ k)
    simp only [s, e]
    rw [patch_setD (ins z c) k]
    refine runW_eq (setD_snd ..) (fun x' m' => ?_) fun z' n => setD_ne (fun d => n x m (c.trans (congrArg _ d.symm))) ..
    by_cases k' : linkOf x'.1 = some t
    · rw [(one x' m' k').trans c]; exact cover_on hy k ..
    · exact cover_off _ (setD_snd ..) k' fun z' c' => setD_ne (fun d => k' (by rw [c', d]; exact k)) ..
  · cases (firstAt_some e).1

omit [Fintype (Pt P)]
theorem trace_talk (g : (z : Z P) → V P z) (s σ f m u v) (h₁ : Dg) (e : val g ((chain P).first s σ f ()) = h₁) : ∃ α β a' a0,
    let h₂ : Dg := g (.inl (.second h₁ α β))
    trace g ((chain P).talk s σ f () m u v) = ⟨.inl (.third h₂ a' a0), g _⟩ :: (trace g ((chain P).chi h₂) ++
      ⟨.inl (.second h₁ α β), g _⟩ :: (trace g ((chain P).one h₁) ++ trace g ((chain P).first s σ f ()))) := by
  subst e
  simp only [Chain.talk, trace_bind, trace_pure, List.nil_append, trace_second, trace_third, trace_rounds, List.append_assoc]
  exact ⟨_, _, _, _, rfl⟩
/-- The calls of the prover that return digests. -/
theorem mem_prove (g : (z : Z P) → V P z) (s : P.St) (w) : ∃ δ d y a b α β a' a0,
    let σ : Dg := g (.inl (.salt s)); let z₁ := Pt.first σ d y a b; let z₂ := Pt.second (g (.inl z₁)) α β
    ∀ e ∈ trace g ((ops P).prove (say s) w), linkOf e.1 = none ∨ e.1 = .inl (.salt s) ∨ e.1 = .inl (.coins σ δ) ∨ e.1 = .inl z₁ ∨
      e.1 = .inl z₂ ∨ e.1 = .inl (.third (g (.inl z₂)) a' a0) := by
  have ha : ∀ z : Z P, linkOf z = none → ((linkOf z).isSome).toNat ≤ 0 := fun z h => by simp [h]
  have free {β : Type} {p : Prog (Z P) (V P) β} {k e} (h : Cost (fun z => (linkOf z).isSome) p (k * 0)) (m : e ∈ trace g p) :
      linkOf e.1 = none := by simpa using unmarked_trace g h.2.law e m
  let k := val g ((ops P).coins s (g (.inl (.salt s))) w)
  let c := val g ((ops P).commit w (g (.inl (.salt s))) k)
  obtain ⟨d, y, a, b, A, e1, e2, e3⟩ := trace_first g s (g (.inl (.salt s))) c.1 ()
  obtain ⟨α, β, a', a0, e4⟩ := trace_talk g s (g (.inl (.salt s))) c.1 ((say s).2.2 c.2.1) c.2.2.1 c.2.2.2 _ e2
  rw [e1] at e4
  refine ⟨P.S.cut w, d, y, a, b, α, β, a', a0, fun e m => ?_⟩
  rw [Ops.prove_eq] at m
  simp only [Ops.draft, trace_bind, trace_map, trace_pure, List.mem_append, List.nil_append] at m
  rcases m with (((m | m | m) | m) | m) | m
  · exact .inl (free (Own.search ha ..) m)
  · replace m := e4 ▸ (show e ∈ trace g ((chain P).talk s (g (.inl (.salt s))) c.1 () ((say s).2.2 c.2.1) c.2.2.1 c.2.2.2) from m)
    simp only [List.mem_cons, List.mem_append] at m
    rcases m with rfl | m | rfl | m | rfl | m
    · simp
    · exact .inl (free (Own.chi ha _) m)
    · simp
    · exact .inl (free (Own.one ha _) m)
    · simp
    · obtain ⟨x, h⟩ := e3 e m; exact .inl (h ▸ rfl)
  · exact .inl (free (Own.commit ha ..) m)
  · replace m : e ∈ trace g (hash (.coins (g (.inl (.salt s))) (P.S.cut w)) >>= spent) := m
    rw [trace_bind, trace_hash, List.mem_append, List.mem_singleton] at m
    exact m.elim (fun m => .inl (free (Own.spent ha _) m)) fun m => by simp [m]
  · exact .inr (.inl (congrArg Sigma.fst (List.mem_singleton.1 m)))
  · cases m
end Vrf.Vole.Cipher
