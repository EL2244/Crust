import TowerZeroKnowledge.LeafHiding
/-! Aborted runs. trace = all words up to the end OR the abort. Every prefix whose coins can still be completed to good coins has the simulator's law; so has the trace cut at the first dead end. -/
open Finset Classical Polynomial
set_option linter.unusedSectionVars false
namespace TowerProofs
open PT
variable {F K Sd Q Msg Cell S α β : Type}
def trace (S : List (List K) → Cell) : PT K Cell α → List (List K) → List (List K)
  | .ret _, h => h
  | .abort, h => h
  | .send m k, h => trace S k (h ++ [m])
  | .coin k, h => trace S (k (S h)) h
theorem trace_pre (S) (p : PT K Cell α) : ∀ h, h <+: trace S p h := by
  induction p with
  | ret a => exact fun _ => List.prefix_rfl
  | abort => exact fun _ => List.prefix_rfl
  | send m k ih => exact fun h => (List.prefix_append _ _).trans (ih _)
  | coin k ih => exact fun h => ih _ h
theorem trace_play (S) (p : PT K Cell α) : ∀ h o, play S p h = some o → trace S p h = o.1 := by
  induction p with
  | ret a => intro h o e; cases e; rfl
  | abort => intro h o e; cases e
  | send m k ih => exact fun h o e => ih _ o e
  | coin k ih => exact fun h o e => ih _ _ o e
theorem trace_view {S} {p : PT K Cell α} {v} (e : view S p = some v) : trace S p [] = v := by
  obtain ⟨o, a, b⟩ := Option.map_eq_some_iff.mp e; rw [trace_play _ _ _ _ a, b]
theorem pre_congr {S S' : List (List K) → Cell} {v} (s : ∀ h, h <+: v → h.length < v.length → S h = S' h) (p : PT K Cell α) : ∀ h, v <+: trace S p h → v <+: trace S' p h := by
  induction p with
  | ret a => exact fun _ e => e
  | abort => exact fun _ e => e
  | send m k ih => exact fun _ e => ih _ e
  | coin k ih =>
    intro h e
    by_cases l : h.length < v.length
    · rw [trace, ← s h (List.prefix_of_prefix_length_le (trace_pre S _ h) e l.le) l]; exact ih _ _ e
    · exact (List.prefix_of_prefix_length_le e (trace_pre S _ h) (by omega)).trans (trace_pre S' _ h)
theorem eq_congr {S S' : List (List K) → Cell} {v} (s : ∀ h, h <+: v → S h = S' h) (p : PT K Cell α) : ∀ h, trace S p h = v → trace S' p h = v := by
  induction p with
  | ret a => exact fun _ e => e
  | abort => exact fun _ e => e
  | send m k ih => exact fun _ e => ih _ e
  | coin k ih => intro h e; rw [trace, ← s h (e ▸ trace_pre S (.coin k) h)]; exact ih _ _ e
section cut
variable (G : (ℕ → Cell) → Prop) (S : List (List K) → Cell)
/-- the first n coins on w can be completed to good coins -/
def Live (w : List (List K)) (n : ℕ) : Prop := ∃ cs, G cs ∧ ∀ i < n, cs i = S (w.take i)
noncomputable def cutT (w : List (List K)) : List (List K) := w.take (Nat.findGreatest (Live G S w) w.length)
variable {G S}
theorem cut_all {w} (e : Live G S w w.length) : cutT G S w = w := by rw [cutT, Nat.findGreatest_eq e, List.take_length]
theorem ext_pre {v w} (p : v <+: w) {n} (l : n ≤ v.length + 1) : Live G S w n ↔ Live G S v n := by
  obtain ⟨u, rfl⟩ := p
  exact exists_congr fun cs => and_congr_right fun _ => forall₂_congr fun i a => by rw [List.take_append_of_le_length (by omega)]
theorem cut_iff {v w} : cutT G S w = v ↔ v <+: w ∧ (v ≠ [] → Live G S v v.length) ∧ (Live G S v (v.length + 1) → w = v) := by
  have mono : ∀ {n m}, n ≤ m → Live G S w m → Live G S w n := fun l ⟨cs, a, b⟩ => ⟨cs, a, fun i y => b i (by omega)⟩
  have k : v <+: w → (Nat.findGreatest (Live G S w) w.length = v.length ↔ (v ≠ [] → Live G S v v.length) ∧ (Live G S v (v.length + 1) → w = v)) := fun p => by
    rw [Nat.findGreatest_eq_iff, and_iff_right p.length_le, ← ext_pre p le_rfl, ext_pre p (Nat.le_succ _), ne_eq, List.length_eq_zero_iff]
    exact and_congr_right fun _ => ⟨fun a b => (p.eq_of_length_le (by by_contra c; exact a (Nat.lt_succ_self _) (by omega) b)).symm, fun a n b c d => by rw [a (mono b d)] at c; omega⟩
  refine ⟨fun e => ⟨e ▸ List.take_prefix _ _, (k (e ▸ List.take_prefix _ _)).mp ?_⟩, fun ⟨p, a⟩ => by rw [cutT, (k p).mpr a, ← List.prefix_iff_eq_take.mp p]⟩
  rw [← e, cutT, List.length_take, min_eq_left (Nat.findGreatest_le _)]
variable {Ω Θ : Type} [Fintype Ω] [Fintype Θ] [Nonempty Ω] [Nonempty Θ] {p : Ω → PT K Cell α} {q : Θ → PT K Cell β}
  (fxd : ∀ cs, G cs → ∀ φ : List (List K) → Prop, (pr fun ω => φ (trace (fx cs) (p ω) [])) = pr fun τ => φ (trace (fx cs) (q τ) []))
include fxd
theorem pre_law {v} (e : Live G S v v.length) : (pr fun ω => v <+: trace S (p ω) []) = pr fun τ => v <+: trace S (q τ) [] := by
  obtain ⟨cs, g, a⟩ := e
  have s : ∀ h, h <+: v → h.length < v.length → S h = fx cs h := fun h y l => by rw [fx, a _ l, ← List.prefix_iff_eq_take.mp y]
  have k : ∀ {γ} (r : PT K Cell γ), v <+: trace S r [] ↔ v <+: trace (fx cs) r [] := fun r => ⟨pre_congr s r _, pre_congr (fun h y l => (s h y l).symm) r _⟩
  simp only [k]; exact fxd cs g _
theorem cut_law (v) (n : v ≠ []) : (pr fun ω => cutT G S (trace S (p ω) []) = v) = pr fun τ => cutT G S (trace S (q τ) []) = v := by
  simp only [cut_iff]
  by_cases e : Live G S v v.length
  swap; · exact (pr_false fun _ y => e (y.2.1 n)).trans (pr_false fun _ y => e (y.2.1 n)).symm
  by_cases x : Live G S v (v.length + 1)
  swap; · simpa only [e, x, implies_true, false_imp_iff, and_true] using pre_law fxd e
  simp only [e, x, implies_true, true_and, true_imp_iff, show ∀ w, v <+: w ∧ w = v ↔ w = v from fun w => and_iff_right_of_imp fun y => y ▸ List.prefix_rfl]
  obtain ⟨cs, g, a⟩ := x
  have s : ∀ h, h <+: v → S h = fx cs h := fun h y => by rw [fx, a _ (Nat.lt_succ_of_le y.length_le), ← List.prefix_iff_eq_take.mp y]
  have k : ∀ {γ} (r : PT K Cell γ), trace S r [] = v ↔ trace (fx cs) r [] = v := fun r => ⟨eq_congr s r _, eq_congr (fun h y => (s h y).symm) r _⟩
  simp only [k]; exact fxd cs g (· = v)
omit fxd in
/-- the released view is read off the cut trace -/
theorem cut_view {r : PT K Cell α} (sy : ∀ cs, G cs → view (fx cs) r ≠ none) {v} (e : cutT G S (trace S r []) = v) (g : G fun n => S (v.take n)) : view S r = some v := by
  obtain ⟨w, a⟩ := Option.ne_none_iff_exists'.mp (sy _ g)
  have := eq_congr (S' := fx fun n => S (v.take n)) (fun h y => by rw [fx, ← List.prefix_iff_eq_take.mp y]) r _ ((cut_iff.mp e).2.2 ⟨_, g, fun _ _ => rfl⟩)
  rw [view_fx, a, ← trace_view a, this]
end cut
variable [Field F] [Field K] [Algebra F K] [Fintype K] [Fintype F] [CharP K 2] [Fintype Sd] [Fintype Q]
namespace SP
variable {P : SP F K Sd Q Msg Cell S} {N : NL F K Cell} {o : K} {px : ℕ → K} {J1 : Finset (ℕ × ℕ)} {J2 : Finset ℕ} {enc : List K → Msg} {dK : Msg → ℕ → K} {tl : P.Tl}
instance : Nonempty (N.Om P.w (Fin P.K1 → P.kk)) := ⟨0, 0⟩
instance : Nonempty (N.Th P.w P.t × (Fin P.K1 → P.kk)) := ⟨((((((((), 0), 0), 0), 0), 0), 0), 0), 0⟩
variable [Fintype Cell] {ε : ℝ} (hP : P.OK ε) (kd : N.kd = 16 * P.H) (h : N.OK ε) (ho : o ≠ 0 ∧ o ≠ 1) (hd : ∀ m, dK (enc m) = (m.getD · 0)) {mk} (z : N.HZ P.w P.t mk J1 J2)
  (ok : P.TlOK tl) {st : Fin P.n → Fin P.t} (ps : ∀ q j, st (P.ps q j) = j) (W U) (R : ∀ ω : N.Om P.w (Fin P.K1 → P.kk), N.Rel (N.bits P.w (N.tab mk W ω)) px)
include hP kd h ho hd z ok ps R
theorem fixed (cs) (g : P.Good N o px J1 J2 tl cs) (φ : List (List K) → Prop) :
    (pr fun ω : N.Om P.w (Fin P.K1 → P.kk) => φ (trace (fx cs) (P.prover N o px J1 J2 tl (N.tab mk W ω) (U + ex0 ω.2)) [])) = pr fun τ => φ (trace (fx cs) (P.simul N px enc dK tl st τ) []) := by
  obtain ⟨s, m, x, q, n, e1, e2, lr, g1, g2, x0, hM, k⟩ := runs h.ni.2.1 ok g
  have u := (NL.uni (W := W) (Ω := Fin P.K1 → P.kk) z h hP.mon (hP.pt.comp (Function.LeftInverse.injective (ps q))) hM lr g1 g2 x0).add (fun ω (c : Fin P.K1) => P.gF N s (N.tab mk W ω) (U + ex0 ω.2) c) fun d => ⟨(0, d), fun ω => by
    rw [show N.tab mk W (ω + (0, d)) = N.tab mk W ω from funext₂ fun i c => by simp [NL.tab]]
    exact ⟨rfl, funext fun c => by simp [gF, ex0]; ring⟩⟩
  rw [← u.pr]
  refine congrArg pr (funext fun ω => congrArg φ ?_)
  obtain ⟨X, v', l, t, p⟩ := k (N.tab mk W ω) fun j => P.pt (P.ps q j)
  obtain ⟨w, a⟩ := Option.ne_none_iff_exists'.mp (mt (sync h.ni.2.1 ok cs (N.tab mk W ω) (U + ex0 ω.2) 0 0) g)
  exact (trace_view a).trans (trace_view ((same hP kd h ho hd z (ps q) _ e1 e2 g2 x0 l t p (R ω)).symm.trans a)).symm
/-- Prefix theorem -/
theorem prefix_law (S v) (e : Live (P.Good N o px J1 J2 tl) S v v.length) : (pr fun ω : N.Om P.w (Fin P.K1 → P.kk) => v <+: trace S (P.prover N o px J1 J2 tl (N.tab mk W ω) (U + ex0 ω.2)) []) =
    pr fun τ => v <+: trace S (P.simul N px enc dK tl st τ) [] := pre_law (fixed hP kd h ho hd z ok ps W U R) e
/-- with no liveness hypothesis on v (only v ≠ []): the trace, released or aborted, cut where no good completion is left -/
theorem trace_law (S v) (n : v ≠ []) : (pr fun ω : N.Om P.w (Fin P.K1 → P.kk) => cutT (P.Good N o px J1 J2 tl) S (trace S (P.prover N o px J1 J2 tl (N.tab mk W ω) (U + ex0 ω.2)) []) = v) =
    pr fun τ => cutT (P.Good N o px J1 J2 tl) S (trace S (P.simul N px enc dK tl st τ) []) = v := cut_law (fixed hP kd h ho hd z ok ps W U R) v n
end SP
#print axioms SP.prefix_law
#print axioms SP.trace_law
end TowerProofs
