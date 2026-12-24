import TowerZeroKnowledge.AbortedRuns
import TowerZeroKnowledge.TreeSaltLevels
import TowerZeroKnowledge.LeafPrivateCalls
/-! The word (e2, e1, e3) after a live prefix has mass at most |K|^-3 given all earlier words, for any table. -/
open Finset Classical Polynomial
set_option linter.unusedSectionVars false
namespace TowerProofs
open PT CosetLeafHiding
theorem pre_iff {K : Type} {v Y : List (List K)} : v <+: Y ↔ v.map List.length <+: Y.map List.length ∧ v.flatten <+: Y.flatten := by
  have fl : ∀ {a b : List (List K)}, a <+: b → a.flatten <+: b.flatten := by rintro a _ ⟨u, rfl⟩; simp
  refine ⟨fun p => ⟨p.map _, fl p⟩, fun ⟨a, b⟩ => ?_⟩
  have e : v.map List.length = (Y.take v.length).map List.length := by rw [List.prefix_iff_eq_take.mp a, List.length_map, List.map_take]
  have l : v.flatten.length = (Y.take v.length).flatten.length := by rw [List.length_flatten, List.length_flatten, e]
  rw [List.eq_iff_flatten_eq.mpr ⟨(List.prefix_of_prefix_length_le b (fl (List.take_prefix _ _)) l.le).eq_of_length l, e⟩]; exact List.take_prefix _ _
theorem av_ind {X : Type} [Fintype X] [Nonempty X] (p : Prop) (f : X → ℝ) : (av fun x => ind p (f x)) = ind p (av f) := by unfold ind; split_ifs; exacts [rfl, av_const _]
theorem trace_bind {K Cell α β : Type} (S) (p : PT K Cell α) (f : α → PT K Cell β) : ∀ h o, play S p h = some o → trace S (p.bind f) h = trace S (f o.2) o.1 := by
  induction p with
  | ret a => intro h o e; cases e; rfl
  | abort => intro h o e; cases e
  | send m k ih => exact fun h o e => ih _ o e
  | coin k ih => exact fun h o e => ih _ _ o e
namespace SP
variable {F K Sd Q Msg Cell S : Type} [Field F] [Field K] [Algebra F K] [Fintype K] [Fintype F] [CharP K 2] [Fintype Sd] [Fintype Q]
  {P : SP F K Sd Q Msg Cell S} {N : NL F K Cell} {o : K} {px : ℕ → K} {J1 : Finset (ℕ × ℕ)} {J2 : Finset ℕ} {tl : P.Tl} [Fintype Cell] {ε : ℝ}
theorem e_mass (hP : P.OK ε) (h : N.OK ε) {mk} (z : N.HZ P.w P.t mk J1 J2) (ok : P.TlOK tl) (ps : ∀ q, Function.Injective (P.ps q)) (W U S v) (a b c : K)
    (lv : Live (P.Good N o px J1 J2 tl) S v (v.length + 1)) (l : v.flatten.length = P.K1 + (N.n1 + N.n2 + 16)) :
    (pr fun ω : N.Om P.w (Fin P.K1 → P.kk) => v ++ [[a, b, c]] <+: trace S (P.prover N o px J1 J2 tl (N.tab mk W ω) (U + ex0 ω.2)) []) ≤
      (Fintype.card K : ℝ)⁻¹ ^ 3 * pr fun ω : N.Om P.w (Fin P.K1 → P.kk) => v <+: trace S (P.prover N o px J1 J2 tl (N.tab mk W ω) (U + ex0 ω.2)) [] := by
  obtain ⟨cs, g, y⟩ := lv
  have s1 : ∀ u, u <+: v → S u = fx cs u := fun u p => by rw [fx, y _ (Nat.lt_succ_of_le p.length_le), ← List.prefix_iff_eq_take.mp p]
  obtain ⟨s, m, x, q, n, e1, -, lr, g1, g2, x0, hM, k⟩ := runs h.ni.2.1 ok g
  have u := (NL.uni (W := W) (Ω := Fin P.K1 → P.kk) z h hP.mon (hP.pt.comp (ps q)) hM lr g1 g2 x0).add (fun ω (c : Fin P.K1) => P.gF N s (N.tab mk W ω) (U + ex0 ω.2) c) fun d => ⟨(0, d), fun ω => by
    rw [show N.tab mk W (ω + (0, d)) = N.tab mk W ω from funext₂ fun i c => by simp [NL.tab]]
    exact ⟨rfl, funext fun c => by simp [gF, ex0]; ring⟩⟩
  obtain ⟨X0, _, -, -, p0⟩ := k 0 (P.pt ∘ P.ps q)
  let ψ := fun (s : Fin 16 → K) (d : Fin (N.n1 + N.n2) → K) (g : Fin P.K1 → P.kk) => v.map List.length <+: 0 :: P.K1 :: X0.map List.length ∧
    v.flatten = vec P.K1 (fun c => ((ex0 g c : P.kk) : K)) ++ ((List.ofFn d).take N.n1 ++ (List.ofFn s ++ (List.ofFn d).drop N.n1))
  have key : ∀ f u, let τ := N.uF (w := P.w) P.B m x (P.pt ∘ P.ps q) (Mw N o px J1 cs) f; let t := trace S (P.prover N o px J1 J2 tl f u) []
      (v ++ [[a, b, c]] <+: t → τ.1.1.1.1.2 = a ∧ τ.1.1.1.2 = c ∧ τ.1.1.2 = b ∧ ψ τ.1.1.1.1.1.1.2 τ.1.1.1.1.1.2 fun c => P.gF N s f u c) ∧ (ψ τ.1.1.1.1.1.1.2 τ.1.1.1.1.1.2 (fun c => P.gF N s f u c) → v <+: t) := fun f u => by
    intro τ t
    obtain ⟨X, _, -, e, p⟩ := k f (P.pt ∘ P.ps q)
    have lx : X.map List.length = X0.map List.length := by
      rcases fsync (P := P) (o := o) (px := px) (J1 := J1) (J2 := J2) h.ni.2.1 f 0 cs _ _ rfl with w | ⟨_, _, _, _, w1, w2, _, w, _⟩
      · cases p.symm.trans w.1
      · cases List.append_cancel_left (congrArg (·.1) (Option.some.inj (p.symm.trans w1))); cases List.append_cancel_left (congrArg (·.1) (Option.some.inj (p0.symm.trans w2))); exact w.2
    have gg : (vec P.K1 fun c => ((ex0 (fun c : Fin P.K1 => P.gF N s f u c) c : P.kk) : K)) = vec P.K1 fun c => (P.gF N s f u c : K) := vec_congr fun c l => by rw [ex0, dif_pos l]
    replace p := fx_hist _ _ _ [[], vec P.K1 fun c => (P.gF N s f u c : K)] _ _ (by rfl) p
    have pt : [[], vec P.K1 fun c => (P.gF N s f u c : K)] ++ X <+: trace (fx cs) (P.prover N o px J1 J2 tl f u) [] := by
      simp only [prover, chal, trace, show fx cs ([] ++ [[]]) = cs 1 from rfl, e1]; erw [trace_bind _ _ _ _ _ p]; exact trace_pre _ _ _
    simp only [ψ, gg, ← lx]
    generalize hY : [[], vec P.K1 fun c => (P.gF N s f u c : K)] ++ X = Y at pt
    have y1 : Y.map List.length = 0 :: P.K1 :: X.map List.length := by simp [← hY]
    have y2 : Y.flatten = (vec P.K1 (fun c => (P.gF N s f u c : K)) ++ ((List.ofFn τ.1.1.1.1.1.2).take N.n1 ++ (List.ofFn τ.1.1.1.1.1.1.2 ++ (List.ofFn τ.1.1.1.1.1.2).drop N.n1))) ++ [τ.1.1.1.1.2, τ.1.1.2, τ.1.1.1.2] := by
      simp only [← hY, List.flatten_append, e, tape, List.flatten_cons, List.flatten_nil, List.nil_append, List.append_nil, List.append_assoc, τ]
    have y3 : Y.flatten.length = v.flatten.length + 3 := by rw [y2, l]; simp; omega
    rw [← y1]
    refine ⟨fun w => ?_, fun w => pre_congr (fun u p _ => (s1 u p).symm) _ _ ((pre_iff.mpr ⟨w.1, by rw [w.2, y2]; exact List.prefix_append _ _⟩).trans pt)⟩
    replace w := pre_congr (S' := fx cs) (fun u p l => s1 u (List.prefix_of_prefix_length_le p (List.prefix_append _ _) (by simp at l; omega))) _ _ w
    have r := (List.prefix_of_prefix_length_le (pre_iff.mp w).2 (pre_iff.mp pt).2 (by rw [y3]; simp)).eq_of_length (by rw [y3]; simp)
    rw [y2, List.flatten_append] at r
    obtain ⟨r1, r2⟩ := List.append_inj' r rfl
    simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.cons.injEq, and_true] at r2
    refine ⟨r2.1.symm, r2.2.2.symm, r2.2.1.symm, ((List.prefix_or_prefix_of_prefix ((List.prefix_append _ _).trans w) pt).resolve_right fun w => ?_).map _, r1⟩
    have := (pre_iff.mp w).2.length_le; omega
  refine (pr_mono fun ω => (key _ _).1).trans (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (pr_mono fun ω => (key _ _).2) (by positivity)))
  rw [u.pr fun τ => τ.1.1.1.1.1.2 = a ∧ τ.1.1.1.1.2 = c ∧ τ.1.1.1.2 = b ∧ ψ τ.1.1.1.1.1.1.1.2 τ.1.1.1.1.1.1.2 τ.2, u.pr fun τ => ψ τ.1.1.1.1.1.1.1.2 τ.1.1.1.1.1.1.2 τ.2]
  have i1 : ∀ {X : Type} [Fintype X] (p : X → Prop), pr p = av fun x => ind (p x) 1 := pr_av
  have i2 : ∀ p q : Prop, ∀ x, ind (p ∧ q) x = ind p (ind q x) := fun p q x => by unfold ind; by_cases p <;> simp [*]
  have i3 : ∀ p : Prop, ∀ x y, ind p (x * y) = x * ind p y := fun p x y => by unfold ind; split_ifs <;> simp
  clear_value ψ
  simp only [i1, i2, av_prod, av_ind, av_const, av_pt, i3, av_mul]; ring
end SP
#print axioms SP.e_mass
end TowerProofs
