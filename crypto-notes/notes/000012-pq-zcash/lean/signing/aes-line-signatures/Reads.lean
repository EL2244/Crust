import Verifier
/-! The verifiers read h only at the points that they list, and each point follows from the outputs before it. -/
open Finset BigOperators Sum
namespace AesLineSignature
open Line Line.Par OracleChains
set_option linter.unusedSectionVars false

section agree
variable {In Y : Type} {h h' : In → Y}
/-- two lists of points are equal up to and including the first point where h and h' differ -/
inductive Agree (h h' : In → Y) : List In → List In → Prop
  | nil : Agree h h' [] []
  | same {z l l'} : h z = h' z → Agree h h' l l' → Agree h h' (z :: l) (z :: l')
  | diff {z l l'} : h z ≠ h' z → Agree h h' (z :: l) (z :: l')
lemma Agree.append {a a' b b'} (q : Agree h h' a a') (r : (∀ z ∈ a, h z = h' z) → Agree h h' b b') :
    Agree h h' (a ++ b) (a' ++ b') := by
  induction q with
  | nil => exact r (by simp)
  | same e _ ih => exact .same e (ih fun k => r (by simpa [e] using k))
  | diff e => exact .diff e
lemma Agree.range (p p' : ℕ → In) (n) (q : ∀ k < n, (∀ i < k, h (p i) = h' (p i)) → p k = p' k) :
    Agree h h' ((List.range n).map p) ((List.range n).map p') := by
  induction n with
  | zero => exact .nil
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.map_append]
    refine (ih fun k hk => q k (by omega)).append fun e => ?_
    rw [List.map_singleton, List.map_singleton,
      ← q n (by omega) fun i hi => e _ (List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩)]
    by_cases c : h (p n) = h' (p n)
    exacts [.same c .nil, .diff c]
lemma Agree.find {a a'} (q : Agree h h' a a') (p : In → Bool) (e : ∀ z, p z = false → h z = h' z) :
    a.find? p = a'.find? p := by
  induction q with
  | nil => rfl
  | same _ _ ih => simp only [List.find?_cons, ih]
  | diff c => simp only [List.find?_cons, Bool.of_not_eq_false fun k => c (e _ k)]
end agree

variable {E Wd : Type} [Field E] [Field Wd] [Algebra B E] [CharP E 2] [CharP Wd 2] [Fintype E] [Fintype Wd]
  [DecidableEq Wd] {h h' : Point Wd → Out Wd}
lemma chain_congr {τ f st w} (n) (e : ∀ i < n, h (cpt τ f w (top st (chain h τ f st w i)) i) =
    h' (cpt τ f w (top st (chain h τ f st w i)) i)) : chain h τ f st w n = chain h' τ f st w n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [chain, chain, ← ih fun i hi => e i (by omega), e n (by omega)]
lemma chain_eq {τ f st w n} (e : ∀ z ∈ cpts h τ f st w n, h z = h' z) : chain h τ f st w n = chain h' τ f st w n :=
  chain_congr n fun i hi => e _ (List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩)
lemma cpts_agree (τ f st w n) : Agree h h' (cpts h τ f st w n) (cpts h' τ f st w n) :=
  .range _ _ n fun k _ e => by rw [chain_congr k e]
lemma pin_congr {f e x v s sib} (l) (q : ∀ i < l, h (adr f e x i, pin h f e x v s sib i) =
    h' (adr f e x i, pin h f e x v s sib i)) : pin h f e x v s sib l = pin h' f e x v s sib l := by
  induction l with
  | zero => rfl
  | succ l ih => funext j; simp only [pin, ← ih fun i hi => q i (by omega), q l (by omega)]
lemma mem_cpts {τ f st w n z} (m : z ∈ cpts h τ f st w n) : ∃ i < n, z.1.1 = (τ, 15, Fin.ofNat _ i) := by
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 m
  exact ⟨i, List.mem_range.1 hi, rfl⟩

namespace Env
variable (η : Env E Wd) (κ : Fin 10 → E) (ak : Out Wd) (m : Fin 4 → Wd) (σ : Sig Wd) (a : Hint E Wd)
lemma mem_paths {z} (q : z ∈ paths h σ) : ∃ e l, z.1 = adr σ.f e (σ.x e) l := by
  obtain ⟨e, -, q⟩ := List.mem_flatMap.1 q
  obtain ⟨l, -, rfl⟩ := List.mem_map.1 q
  exact ⟨e, l, rfl⟩
lemma paths_agree : Agree h h' (paths h σ) (paths h' σ) := by
  unfold paths
  induction List.finRange 15 with
  | nil => exact .nil
  | cons e l ih => exact (Agree.range _ _ 10 fun k _ q => by rw [pin_congr k q]).append fun _ => ih
lemma w1_eq (q : ∀ z ∈ paths h σ, h z = h' z) : w1 h m σ = w1 h' m σ := by
  have : ∀ e, rootOf h σ.f e (σ.x e) (σ.v e) (σ.salt e) (σ.sib e) =
      rootOf h' σ.f e (σ.x e) (σ.v e) (σ.salt e) (σ.sib e) := fun e => by
    have k := fun i (hi : i < 10) => q _ (List.mem_flatMap.2 ⟨e, List.mem_finRange e,
      List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩⟩)
    unfold rootOf
    rw [← pin_congr 9 fun i hi => k i (by omega), k 9 (by omega)]
  funext n; simp only [w1, this]
lemma ch1_eq (q : ∀ z ∈ paths h σ, h z = h' z) (q1 : ∀ z ∈ cpts h 1 σ.f ak (w1 h m σ) 7, h z = h' z) :
    ch1 h ak m σ = ch1 h' ak m σ := by rw [ch1, ch1, l1, l1, chain_eq q1, w1_eq m σ q]
lemma ch2_eq (e : ch1 h ak m σ = ch1 h' ak m σ) (q : ∀ z ∈ cpts h 2 0 (ch1 h ak m σ) (w2 σ) 1, h z = h' z) :
    ch2 h ak m σ = ch2 h' ak m σ := by
  rw [ch2, ch2, l2, l2, ← ch1, ← ch1, chain_eq q, e]
lemma w3_eq (e : ch1 h ak m σ = ch1 h' ak m σ) (e' : ch2 h ak m σ = ch2 h' ak m σ) (z) :
    η.w3 h ak m σ z = η.w3 h' ak m σ z := by funext n; simp only [w3, P, e, e']

variable (z : Out Wd → E)
lemma run_agree : Agree h h' (paths h σ ++ η.chains h ak m σ (z (ch2 h ak m σ)))
    (paths h' σ ++ η.chains h' ak m σ (z (ch2 h' ak m σ))) :=
  (paths_agree σ).append fun q => (Agree.append (by rw [← w1_eq m σ q]; exact cpts_agree ..) fun q1 => by
    rw [← ch1_eq ak m σ q q1]; exact cpts_agree ..).append fun k => by
      simp only [List.mem_append, or_imp, forall_and] at k
      have e := ch1_eq ak m σ q k.1
      rw [← η.w3_eq ak m σ e (ch2_eq ak m σ e k.2), ← ch2_eq ak m σ e k.2]
      exact cpts_agree ..
lemma run_eq (q : ∀ p ∈ paths h σ ++ η.chains h ak m σ (z (ch2 h ak m σ)), h p = h' p) :
    ch2 h ak m σ = ch2 h' ak m σ ∧ ∀ t, t = z (ch2 h ak m σ) → η.ch3 h ak m σ t = η.ch3 h' ak m σ t := by
  simp only [chains, List.mem_append, or_imp, forall_and] at q
  have e := ch1_eq ak m σ q.1 q.2.1.1
  have e' := ch2_eq ak m σ e q.2.1.2
  refine ⟨e', ?_⟩
  rintro _ rfl
  rw [ch3, ch3, l3, l3, chain_eq q.2.2, η.w3_eq ak m σ e e', e']

variable (h) in
/-- the points at which V calls h, in order -/
def reads : List (Point Wd) := paths h σ ++ η.chains h ak m σ (η.Zv h κ ak m σ)
variable (h) in
/-- the points at which V' calls h -/
def reads' : List (Point Wd) := paths h σ ++ η.chains' h κ ak m σ a
lemma reads_agree : Agree h h' (η.reads h κ ak m σ) (η.reads h' κ ak m σ) :=
  η.run_agree ak m σ fun c => Z (rel _ _ η.G' η.hG' κ : Rel η.S) (η.pr c.1 ^ 2 ^ 4) _ _ _
/-- **V depends on h only through the points that it lists** -/
theorem V_congr (q : ∀ p ∈ η.reads h κ ak m σ, h p = h' p) : η.V h κ ak m σ ↔ η.V h' κ ak m σ := by
  obtain ⟨e2, e3⟩ := η.run_eq ak m σ (fun c => Z (rel _ _ η.G' η.hG' κ : Rel η.S) (η.pr c.1 ^ 2 ^ 4) _ _ _) q
  have := e3 (η.Zv h κ ak m σ) rfl
  simp only [V, Run, this]
  simp only [Zv, ψ, e2]
/-- **and so does V'** -/
theorem V'_congr (q : ∀ p ∈ η.reads' h κ ak m σ a, h p = h' p) : η.V' h κ ak m σ a ↔ η.V' h' κ ak m σ a := by
  simp only [reads', chains', ← List.append_assoc, List.forall_mem_append (l₁ := _ ++ _)] at q
  obtain ⟨e2, e3⟩ := η.run_eq ak m σ (fun c => Z' η.be κ (η.pr c.1) _ _ _ _) q.1.1
  have e3 := e3 (η.Zh h κ ak m σ a) rfl
  have ez : η.Zh h κ ak m σ a = η.Zh h' κ ak m σ a := by simp only [Zh, ψ, e2]
  have e4 : η.ch4 h κ ak m σ a = η.ch4 h' κ ak m σ a := by rw [ch4, ch4, l4, l4, chain_eq q.1.2, e3, ez]
  have e5 : η.ch5 h κ ak m σ a = η.ch5 h' κ ak m σ a := by rw [ch5, ch5, l5, l5, chain_eq q.2, e4]
  simp only [V', Run, e3, e4, e5]
  simp only [ez, ψ, e2]
/-- the first chain call holds ak and the message, which Lemma 11 uses -/
theorem first_call (t) : ∃ p ∈ η.chains h ak m σ t, p.1 = ((1, 15, 0), σ.f) ∧
    ∀ j : Fin 4, p.2 (j.castAdd 8) = ow ak j ∧ p.2 ⟨4 + j, by omega⟩ = m j :=
  ⟨cpt 1 σ.f (w1 h m σ) ak 0, by simp [chains, cpts, List.range_succ, chain, top], rfl,
    fun j => by simp [cpt, w1, pad]⟩
#print axioms V_congr
#print axioms V'_congr
#print axioms first_call
end Env
end AesLineSignature
