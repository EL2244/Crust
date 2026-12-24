import NodePrograms.JohnsonLevelFolds
import PairwiseRankThreeLemma
/-! Johnson level, any front on its cells, folds, and a layer on the folded row. -/
open Polynomial Finset Classical Module
set_option linter.unusedSectionVars false
namespace SampledLists.TerminalLayers
open Pt PinProtocolCounts BuiltInstances
open UniformProbability (Pr Pr_mono Pr_false)
variable {K I Pn : Type} [Field K] [Fintype K] [Fintype I] [Fintype Pn]
local notation "q" => (Fintype.card K : ℚ)
lemma wt_kill : ∀ R s l (T : Grid l → K), s + l.length ≤ R → T ≠ 0 →
    Pr (fun η : Fin R → K => ∑ c, wt l (fun d u => ext η (d + s) ^ u) c * T c = 0) ≤ (l.sum : ℕ) / q
  | _, _, [], T, _, h => by rw [Pr_false fun _ e => h (funext fun _ => show T () = 0 by simpa [sum_nil, wt] using e)]; positivity
  | R + 1, s, a :: l, T, e, h => by
    have x : ∀ (z : K) (η : Fin R → K) d, ext (Fin.cons z η : Fin (R + 1) → K) (d + 1) = ext η d := fun z η d => by
      simp only [ext, Nat.add_lt_add_iff_right]; split <;> rfl
    rw [← Pr_equiv (Fin.consEquiv fun _ => K)]
    cases s with
    | succ s => exact (Pr_step (fun _ => False) _ (c := ((a :: l).sum : ℕ) / q) (by positivity) fun z _ => by
        simpa only [Fin.consEquiv, Equiv.coe_fn_mk, ← add_assoc, x] using wt_kill R s (a :: l) T (by omega) h).trans (by rw [Pr_false fun _ => id, zero_add])
    | zero =>
      obtain ⟨c, hc⟩ := Function.ne_iff.1 h
      have b : Pr (fun z : K => fld z T = 0) ≤ a / q := le_trans (Pr_mono fun z y => by simpa [fld] using congrFun y c.2)
        (Pr_pow (w := a + 1) (c := fun u => T (u, c.2)) fun y => hc (congrFun y c.1))
      refine (Pr_step (fun z : K => fld z T = 0) _ (c := (l.sum : ℕ) / q) (by positivity) fun z n => ?_).trans ((add_le_add b le_rfl).trans_eq (by simp [add_div]))
      refine (Pr_mono fun η y => ?_).trans (wt_kill R 0 l _ (by simpa using e) n)
      simp only [Fin.consEquiv, Equiv.coe_fn_mk, add_zero, sum_cons, wt, x, fld, smul_eq_mul, mul_sum] at y ⊢
      exact (sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by simp [ext, mul_left_comm, mul_assoc]).trans y
/-- the level's line: n columns, rows of k words, arities ar + 1; θ_j = (e_j.1 + 1) 2^-e_j.2 are hints -/
structure JS where
  (n k a0 d D L np qn kap tp tf tq : ℕ)
  ar : List ℕ
  e : List (ℕ × ℕ)
namespace JS
variable (j : JS)
def θ (i : ℕ) : ℚ := ((j.e.getD i 0).1 + 1) / 2 ^ (j.e.getD i 0).2
def eq : ℚ := ((j.a0 + j.ar.length * j.d - 1).descFactorial j.qn / j.qn.factorial : ℕ) / (j.n.descFactorial j.qn / j.qn.factorial : ℕ)
def fl : List ℕ → (ℕ → ℚ) → List (ℚ × ℕ)
  | [], _ => []
  | a :: l, θ => ((a * (j.n / j.d + 2) + j.D) / 2 ^ 128 + ∑ i ∈ range l.length, θ (i + 1), j.tf) :: fl l fun i => θ (i + 1)
def tab : List (ℚ × ℕ) := (∑ i ∈ range j.ar.length, j.θ i, j.tp) :: (j.eq + (1 / 2 ^ 128 + 1 / 2 ^ j.kap), j.tq) :: (0, 2 ^ 64) ::
  (1 / 2 ^ j.kap, 15 * 2 ^ (j.kap - 72)) :: j.fl j.ar j.θ
def ok : Prop := 0 < j.d ∧ j.ar ≠ [] ∧ (∀ a ∈ j.ar, a < j.D) ∧ (j.n : ℤ) * (j.a0 - (j.k - 1 : ℕ)) < (j.L + 1) * (j.a0 ^ 2 - j.n * (j.k - 1 : ℕ)) ∧
  (∀ i ∈ List.range j.ar.length, ((2 ^ 128 : ℚ) * j.L / (j.D - j.ar.getD i 0 : ℕ)) ^ (j.ar.getD i 0 + 2) * ((j.k + j.ar.sum : ℕ) / 2 ^ 128) ^ j.np / j.θ i ^ i ≤ j.θ i) ∧
  ∀ z ∈ j.tab, 0 ≤ z.1 ∧ z.1 * z.2 / 2 ^ 64 ≤ 1 / 2 ^ 132
instance : Decidable j.ok := by unfold ok; infer_instance
variable {Kp P U X : Type} [Algebra Z2 K] [Field Kp] [Fintype Kp] [Algebra Z2 Kp] [Fintype P] [Fintype U] [DecidableEq U]
  (Gn : K → I → K) (pt : Fin j.n → K) (B : FB Kp U) (wd : I → Fm K P U)
abbrev St (K I X : Type) := (X × Orc (Fin j.n) K j.ar) × (Fin j.np → K) × Prop × (Grid j.ar → K) × (I → K) × K × (Fin j.np → K)
/-- columns → pins; parts; front; folds -/
noncomputable def pre (fr : X → Pt (Out (Grid j.ar × I) K)) : Pt (j.St K I X) :=
  round (∑ i ∈ range j.ar.length, j.θ i) (X × Orc (Fin j.n) K j.ar) (Fin j.np → K × (Fin j.ar.length → K)) inferInstance fun m h =>
  round 0 (Fin j.np → ℕ → K) Unit inferInstance fun α _ => (fr m.1).bind fun s =>
  (folds (Fin j.n) j.D j.d j.ar j.θ (fun p => ext (h p).2) (fun _ => α) (fun c i => s.2.1 (c, i)) s.2.2).bind fun o => ret (m, fun p => (h p).1, s.1, o)
/-- after level 1's pin: positions, be, Tm; descent.  wd i = word i of G in level 1's bits -/
noncomputable def mid (s : j.St K I X) : Pt (Out P Kp) :=
  round (j.eq + (1 / q + 1 / Fintype.card Kp)) Unit (powersetCard j.qn (univ : Finset (Fin j.n)) × (Fin j.n ⊕ Fin j.np → K) × (K →ₗ[Z2] Kp)) inferInstance fun _ c =>
  let o := s.2.2.2
  let f := ∑ i, (o.2.1 + ∑ x ∈ c.1.1, c.2.1 (.inl x) • Gn (pt x) + ∑ p, c.2.1 (.inr p) • Gn (s.2.1 p)) i • wd i
  let v := o.2.2.1 + ∑ x ∈ c.1.1, c.2.1 (.inl x) * ∑ r, o.1 r * (s.1.2 x).getD 0 r + ∑ p, c.2.1 (.inr p) * o.2.2.2 p
  (desc B.fr B.hs (c.2.2 (v - f.1))).bind fun e => ret (s.2.2.1 ∧ ∀ x ∈ c.1.1, s.1.2 x ≠ none, B.sw 0 (fun p u => c.2.2 (f.2 p u)) e.1, e.2)
/-- an array with Rel that fits a0 columns and folds to level 1's table -/
def Wit (Rel : X → (Grid j.ar × I → K) → Prop) (s : j.St K I X) (Om : P → Kp) : Prop := ∃ f, Rel s.1.1 (fun p => f p.1 p.2) ∧
  j.a0 ≤ #(ag (fun x => Gn (pt x)) s.1.2 f) ∧ ∑ c, s.2.2.2.1 c • f c = fun i => ev (fun p => B.e.repr (Om p)) (wd i)
lemma mid_ok (s : j.St K I X) (Om : P → Kp) (g) (hg : g = fun i => ev (fun p => B.e.repr (Om p)) (wd i))
    (h : s.2.2.1 → j.a0 + j.ar.length * j.d ≤ #(agf (fun x => Gn (pt x)) s.1.2 s.2.2.2.1 g) → (∀ p, Gn (s.2.1 p) ⬝ᵥ g = s.2.2.2.2.2.2 p) →
      s.2.2.2.2.1 ⬝ᵥ g ≠ s.2.2.2.2.2.1) : Holds (Out.no Om) (j.mid Gn pt B wd s) := by
  obtain ⟨⟨x, u⟩, ξ, k, w, A, v, al⟩ := s
  let δ : Finset (Fin j.n) → Fin j.n ⊕ Fin j.np → K := fun Q => Sum.elim (fun x => if x ∈ Q then ∑ r, w r * (u x).getD 0 r - Gn (pt x) ⬝ᵥ g else 0)
    fun p => al p - Gn (ξ p) ⬝ᵥ g
  refine .round (fun _ c => (k ∧ ∀ x ∈ c.1.1, u x ≠ none) ∧ c.2.2 (∑ s, c.2.1 s * δ c.1 s - (A ⬝ᵥ g - v)) = 0) (fun _ => ?_) fun _ c n => ?_
  · refine (Pr_step (fun Q : powersetCard j.qn univ => #(agf (fun x => Gn (pt x)) u w g) < j.a0 + j.ar.length * j.d ∧ Q.1 ⊆ agf (fun x => Gn (pt x)) u w g) _
      (c := 1 / q + 1 / Fintype.card Kp) (by positivity) fun Q n => ?_).trans (add_le_add ?_ le_rfl)
    · by_cases z : k ∧ ∀ x ∈ Q.1, u x ≠ none
      swap; · rw [Pr_false fun _ y => z y.1]; positivity
      refine (Pr_mono fun c y => y.2).trans ((Pr_step (fun b => ∑ s, b s * δ Q s = A ⬝ᵥ g - v)
        (fun c : (Fin j.n ⊕ Fin j.np → K) × (K →ₗ[Z2] Kp) => c.2 (∑ s, c.1 s * δ Q s - (A ⬝ᵥ g - v)) = 0) (c := 1 / Fintype.card Kp) (by positivity)
        fun b e => Pr_map (sub_ne_zero.2 e) 0).trans (add_le_add (Pr_aff (d := δ Q) (c := A ⬝ᵥ g - v) (by_contra fun y => ?_)) le_rfl))
      push Not at y
      refine h z.1 (not_lt.1 fun e => n ⟨e, fun x m => mem_filter.2 ⟨mem_univ _, ?_⟩⟩) (fun p => (sub_eq_zero.1 (congrFun y.1 (.inr p))).symm) (sub_eq_zero.1 y.2)
      obtain ⟨s, e⟩ := Option.ne_none_iff_exists'.1 (z.2 x m)
      simpa [δ, m, e, sub_eq_zero] using congrFun y.1 (.inl x)
    · by_cases e : #(agf (fun x => Gn (pt x)) u w g) < j.a0 + j.ar.length * j.d
      · simpa only [eq, e, true_and, card_univ, Fintype.card_fin, Nat.choose_eq_descFactorial_div_factorial] using query_distinct univ j.qn _ e
      · rw [Pr_false fun _ y => e y.1]; unfold eq; positivity
  by_cases z : k ∧ ∀ x ∈ c.1.1, u x ≠ none
  swap; · exact (lab_triv (lab_desc (L := [_]) _ (.head _) _ _) (by simp)).bind fun _ _ => .ret fun y => absurd y z
  dsimp only
  generalize hf : ∑ i, (_ : K) • wd i = f
  refine ((B.ring 0 (fun p u => c.2.2 (f.2 p u)) Om _ 0).1 fun y => n ⟨z, ?_⟩).bind fun o y => .ret fun _ => by simpa using y
  have e := congrArg (ev fun p => B.e.repr (Om p)) hf
  simp only [map_sum, map_smul, smul_eq_mul, ← congrFun hg, ← dotProduct.eq_1 _ g, add_dotProduct, sum_dotProduct, smul_dotProduct] at e
  have : ∑ p, ∑ u, B.bit (Om p) u * c.2.2 (f.2 p u) = c.2.2 (ev (fun p => B.e.repr (Om p)) f - f.1) := by simp [ev, FB.bit, ← Algebra.smul_def]
  simp only [this, FB.del, Pi.zero_apply, zero_mul, sum_const_zero, add_zero] at y
  rw [← sub_eq_zero, ← map_sub, ← e] at y
  simp only [δ, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, mul_ite, mul_zero, sum_ite_mem, univ_inter, mul_sub, sum_sub_distrib]
  exact (congrArg _ (by ring)).trans y
lemma lab_folds {S} (hq : q = 2 ^ 128) : ∀ l θ (η : Pn → ℕ → K) nk (A : Grid l → I → K) v, (∀ z ∈ j.fl l θ, z.1 ∈ S) → LabS S (folds (Fin j.n) j.D j.d l θ η nk A v)
  | [], _, _, _, _, _, _ => .ret
  | _ :: l, _, _, _, _, _, h => .round (by rw [hq, Fintype.card_fin]; exact h _ (.head _)) fun _ _ =>
      (lab_folds hq l _ _ _ _ _ fun z e => h z (.tail _ e)).bind fun _ => .ret
variable {j Gn pt} (ok : j.ok) (hq : (Fintype.card K : ℚ) = 2 ^ 128) (hG : ∀ g ≠ 0, #{y | Gn y ⬝ᵥ g = 0} < j.k) (hp : pt.Injective)
include ok hq hG hp
theorem pre_ok {fr Rel} (H : ∀ (x : X) f, Holds (fun s => ¬ Rel x f → s.no f) (fr x)) :
    Holds (fun s => ∀ Om, ¬ j.Wit Gn pt B wd Rel s Om → Holds (Out.no Om) (j.mid Gn pt B wd s)) (j.pre fr) := by
  obtain ⟨d0, n0, hD, hj, hθ, -⟩ := ok
  refine .round (fun m h => ∃ i ∈ range j.ar.length, ¬ Unl (fun x => Gn (pt x)) j.a0 j.D (fun p => Gn (h p).1) (j.θ i) i j.ar (fun p => ext (h p).2) m.2)
    (fun m => union _ _ _ (fun i e => (unl_pr (k := j.k) (L := j.L) (κ := ((j.k + j.ar.sum : ℕ) / q) ^ j.np) (fun g n => lt_of_le_of_lt
      (card_le_card_of_injOn pt (fun x m => by simpa using m) hp.injOn) (hG g n)) (by rwa [Fintype.card_fin]) _ (by positivity) (by unfold θ; positivity)
      i _ _ _ hD fun f n => ?_).trans (hq ▸ hθ i (List.mem_range.2 (mem_range.1 e)))) _ fun _ => id) fun m h n =>
    .round (fun _ _ => False) (fun _ => (Pr_false fun _ => id).le) fun α _ _ => ?_
  · refine (Pr_pi_le (fun _ (c : K × (Fin j.ar.length → K)) => pn (fun d => ext c.2 (d + 1 + i)) (Gn c.1) f = 0) (fun _ => (j.k + j.ar.sum : ℕ) / q)
      fun _ => ?_).trans_eq (by rw [prod_const, card_univ, Fintype.card_fin])
    obtain ⟨c, hc⟩ := Function.ne_iff.1 n
    have := mem_range.1 e
    refine (Pr_step (fun y => Gn y ⬝ᵥ f c = 0) _ (c := ((j.ar.drop (i + 1)).sum : ℕ) / q) (by positivity) fun y z => by
      simpa only [pn, add_assoc] using wt_kill j.ar.length (1 + i) _ (fun c => Gn y ⬝ᵥ f c) (by simp; omega) fun e => z (congrFun e c)).trans
      ((add_le_add (Pr_card (hG _ hc).le) le_rfl).trans ?_)
    rw [← add_div, ← Nat.cast_add]; gcongr
    exact (List.drop_sublist ..).sum_le_sum (by simp)
  push Not at n
  obtain ⟨f0, hf⟩ : ∃ f0, ∀ f, Fit (fun x => Gn (pt x)) j.a0 j.D (fun p => Gn (h p).1) j.ar (fun p => ext (h p).2) m.2 (fun _ => α) f → f = f0 := by
    generalize (fun p => ext (h p).2) = η, (fun p => Gn (h p).1) = y, m.2 = u
    clear n hθ hD H h m; clear fr Rel
    generalize j.ar = l at u n0
    cases l with
    | nil => exact absurd rfl n0
    | cons a l => exact ⟨_, fun f ⟨_, e, _⟩ => e⟩
  refine (H m.1 fun p => f0 p.1 p.2).bind fun s hs => (folds_ok _ _ _ _ _ d0 _ _ _ _ _ _ _ fun i e => n i (mem_range.2 e)).bind fun o ho =>
    .ret fun Om w => j.mid_ok Gn pt B wd _ Om _ rfl fun a1 a2 a3 a4 => ?_
  obtain ⟨f, b1, b2, b3, b4⟩ := ho _ a2 a3 a4
  obtain rfl := hf f b3
  exact hs (fun r => w ⟨f, r, by dsimp only at a2 ⊢; omega, b1⟩) a1 (by rw [← b2, Fintype.sum_prod_type]; rfl)
end JS
variable {F Kp K0 R X U ι : Type} [Field F] [Fintype F] [Field Kp] [Fintype Kp] [Algebra F Kp] [Algebra Z2 Kp] [Algebra Z2 K]
  [Fintype U] [DecidableEq U] [Fintype ι] [DecidableEq ι] [Fintype R] [DecidableEq R] [Field K0] [Algebra F K0] [Fintype K0]
/-- **Two levels, closed** (Gr.sr gives the game bound) -/
theorem twoLevel_top {j : JS} {s : Sh} {st : Bool} (ok : j.ok) (C : s.Closed st) (hk : j.kap = s.L * s.D) (S : TS F Kp (Fin s.j) U s.b s.D) (Dom : Finset F)
    {thr : ℚ → ℕ} (hF : Fintype.card F = 2 ^ s.L) (h0 : finrank F K0 = s.t) (hι : Fintype.card ι = s.n) (hD : Dom.card = s.n) (hq : q = 2 ^ 128)
    (hg : ∀ z ∈ s.tab (Xi F Kp s.D).card ++ j.tab, thr z.1 ≤ z.2) {Gn : K → I → K} {pt} (hG : ∀ g ≠ 0, #{y | Gn y ⬝ᵥ g = 0} < j.k) (hp : Function.Injective pt)
    (B : FB Kp U) (wd : I → Fm K (R × Fin s.b × Fin s.j) U) {fr : X → _} {Rel A} (H : ∀ x f, ¬ Rel x f → Holds (Out.no f) (fr x)) (hl : ∀ x, LabS A (fr x))
    (hA : ∀ ε ∈ A, 0 ≤ ε ∧ ε * thr ε / 2 ^ 64 ≤ 1 / 2 ^ 132) : Gr thr ((j.pre fr).bind fun o =>
      s.tree K0 ι st S Dom (fun _ : Unit => j.mid Gn pt B wd o) fun _ => j.Wit Gn pt B wd Rel o) := by
  have a : ∀ z ∈ j.tab, z.1 ∈ j.tab.map (·.1) ++ A := fun z e => List.mem_append_left _ (List.mem_map_of_mem e)
  refine C F Kp K0 R Unit U ι S Dom _ (j.pre fr) (fun o _ => j.mid Gn pt B wd o) (fun o _ => j.Wit Gn pt B wd Rel o) (j.tab.map (·.1) ++ A) thr hF h0 hι hD (fun z e => hg z (List.mem_append_left _ e))
    ((JS.pre_ok B wd ok hq hG hp fun x f => if r : Rel x f then (lab_triv (hl x) fun ε e => (hA ε e).1).mono fun _ _ n => absurd r n
      else (H x f r).mono fun _ y _ => y).mono fun _ h _ => h) ⟨.round (a _ (.head _)) fun _ _ => .round (a (0, 2 ^ 64) (.tail _ (.tail _ (.head _)))) fun _ _ =>
      (Sh.lab_mono (hl _) (List.subset_append_right ..)).bind fun _ => (j.lab_folds hq _ _ _ _ _ _ fun z e => a z (by simp [JS.tab, e])).bind fun _ => .ret,
      fun _ _ => .round ?_ fun _ _ => (lab_desc _ ?_ _ _).bind fun _ => .ret⟩ (List.forall_mem_append.2 ⟨List.forall_mem_map.2 fun z e => ?_, hA⟩)
  · rw [hq, cardp S hF, ← hk]; exact a _ (.tail _ (.head _))
  · rw [cardp S hF, ← hk]; exact a _ (.tail _ (.tail _ (.tail _ (.head _))))
  · have k := ok.2.2.2.2.2 z e
    exact ⟨k.1, le_trans (by have := k.1; have := hg z (List.mem_append_right _ e); gcongr) k.2⟩
end SampledLists.TerminalLayers
#print axioms SampledLists.TerminalLayers.twoLevel_top
