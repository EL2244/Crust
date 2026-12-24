import BlockCiphers.SumsOfProducts.BilinearMasks.MissedByFewPlayers
import Foundations.PolyTime.Calculus.Strings
import Foundations.PolyTime.Search.Interpolation
import Foundations.PolyTime.Search.Kernel

/-! A function is computed (`PEval`) if it can be evaluated in polynomial time, and a subspace is computed (`USpan`)
if a listed family of such functions spans it. Sums and bounded-degree polynomials preserve computed subspaces.
Given listed points that test identities (`Tests`), linear algebra also computes intersections and coordinates. -/

open scoped Classical

noncomputable section

namespace Pke.UNormalForm

open Pke.Unif Pke.NormalForm

universe u v

variable {α : Type u} {α' : Type v} {e : α → Unif.Tree} {e' : α' → Unif.Tree} {Ω ι κ K : α → Type} [∀ a, Coded (Ω a)]
  [∀ a, Coded (ι a)] [∀ a, Coded (κ a)] [∀ a, Coded (K a)]

/-- The value of the function at a given point is found in polynomial time. -/
def PEval (e : α → Unif.Tree) (f : ∀ a, Ω a → F2) : Prop := PTime (ext e Ω) fun p => f p.1 p.2

/-- There is a listed set of points such that only the zero element of `H` vanishes on all of them. -/
def Tests (e : α → Unif.Tree) (H : ∀ a, Submodule F2 (Ω a → F2)) : Prop :=
  ∃ (P : α → Type) (_ : ∀ a, Coded (P a)) (_ : ∀ a, Fintype (P a)) (pt : ∀ a, P a → Ω a),
    PTime e pt ∧ ∀ a, ∀ f ∈ H a, (∀ p, f (pt a p) = 0) → f = 0

/-- The subspace is spanned by a listed family of computed functions. -/
def USpan (e : α → Unif.Tree) (M : ∀ a, Submodule F2 (Ω a → F2)) : Prop :=
  ∃ (I : α → Type) (_ : ∀ a, Coded (I a)) (_ : ∀ a, Fintype (I a)) (v : ∀ a, I a → Ω a → F2),
    Listed e I ∧ PEval (ext e I) (fun p => v p.1 p.2) ∧ ∀ a, M a = Submodule.span F2 (Set.range (v a))

variable {f : ∀ a, Ω a → F2} {H H' M N : ∀ a, Submodule F2 (Ω a → F2)}

theorem PEval.pull (h : PEval e f) (φ : α' → α) (hφ : PTree e' fun a => e (φ a)) : PEval e' fun a => f (φ a) :=
  PTime.pull h _ (hφ.ext_map Ω)
theorem Tests.pull (h : Tests e H) (φ : α' → α) (hφ : PTree e' fun a => e (φ a)) : Tests e' fun a => H (φ a) :=
  let ⟨_, _, _, _, hpt, sep⟩ := h
  ⟨_, _, inferInstance, _, hpt.pull φ hφ, fun a => sep (φ a)⟩
theorem USpan.pull (h : USpan e M) (φ : α' → α) (hφ : PTree e' fun a => e (φ a)) : USpan e' fun a => M (φ a) :=
  let ⟨I, _, _, _, hI, hv, eq⟩ := h
  ⟨_, _, inferInstance, _, hI.pull φ hφ, hv.pull (fun p : Σ a, I (φ a) => ⟨φ p.1, p.2⟩) (hφ.ext_map I),
    fun a => eq (φ a)⟩
theorem USpan.congr (h : USpan e M) (eq : ∀ a, N a = M a) : USpan e N := (funext eq : N = M) ▸ h

theorem PEval.add {g : ∀ a, Ω a → F2} (hf : PEval e f) (hg : PEval e g) : PEval e fun a => f a + g a :=
  PTime.add (.const _) hf hg
theorem PEval.branch {c : α → Prop} (hc : PDec e c) (yes : PEval (sub e c) fun p => f p.1)
    (no : PEval (sub e fun a => ¬c a) fun p => f p.1) : PEval e f :=
  hc.weaken.branch (PTree.pull yes _ ptree_sub_ext) (PTree.pull no _ (ptree_sub_ext (c := fun a => ¬c a)))
theorem PEval.sumElim {w : ∀ a, ι a → Ω a → F2} {w' : ∀ a, κ a → Ω a → F2} (h : PEval (ext e ι) fun p => w p.1 p.2)
    (h' : PEval (ext e κ) fun p => w' p.1 p.2) :
    PEval (ext e fun a => ι a ⊕ κ a) fun p => Sum.elim (w p.1) (w' p.1) p.2 :=
  PTime.sumCases (f := fun (p : Σ p : Σ a, ι a ⊕ κ a, Ω p.1) s => Sum.elim (w p.1.1) (w' p.1.1) s p.2)
    PTime.var.weaken
    (PTime.pull h (fun p : Σ p : Σ p : Σ a, ι a ⊕ κ a, Ω p.1, ι p.1.1 => ⟨⟨p.1.1.1, p.2⟩, p.1.2⟩)
      ((PTree.self.fst.fst.fst.node PTree.self.snd).node PTree.self.fst.snd))
    (PTime.pull h' (fun p : Σ p : Σ p : Σ a, ι a ⊕ κ a, Ω p.1, κ p.1.1 => ⟨⟨p.1.1.1, p.2⟩, p.1.2⟩)
      ((PTree.self.fst.fst.fst.node PTree.self.snd).node PTree.self.fst.snd))
/-- The indicator that a word takes a computed value is a computed function. -/
theorem PEval.indicator [∀ a, Finite (ι a)] {w : ∀ a, ι a → Ω a → F2} {b : ∀ a, ι a → F2}
    [∀ a x, Decidable ((fun i => w a i x) = b a)] (h : PEval (ext e ι) fun p => w p.1 p.2) (hb : PTime e b) :
    PEval e fun a x => if (fun i => w a i x) = b a then 1 else 0 :=
  PTime.ite (.eq (.lam (hb.listed.pull _ ptree_ext) (PTime.pull h
    (fun p : Σ p : Σ a, Ω a, ι p.1 => ⟨⟨p.1.1, p.2⟩, p.1.2⟩) ((PTree.self.fst.fst.node PTree.self.snd).node
      PTree.self.fst.snd))) hb.weaken) (.const _) (.const _)

theorem Tests.mono (h : Tests e H) (le : ∀ a, H' a ≤ H a) : Tests e H' :=
  let ⟨_, _, _, pt, hpt, sep⟩ := h
  ⟨_, _, inferInstance, pt, hpt, fun a f hf => sep a f (le a hf)⟩
theorem Tests.of_listed [∀ a, Finite (Ω a)] (h : Listed e Ω) : Tests e H :=
  ⟨Ω, _, fun _ => Fintype.ofFinite _, fun _ x => x, .lam h .var, fun _ _ _ => funext⟩

/-- On a cube, the points of weight at most `d` are test points for the functions of degree at most `d`. -/
theorem Tests.deg [∀ a, Fintype (ι a)] {d : α → ℕ} (h : Listed e ι) (hd : PTime e d)
    (bd : PBound e fun a => (Fintype.card (ι a) + 1) ^ d a) : Tests e fun a => degLE (ι a → F2) F2 (d a) := by
  classical
  have low := h.card_le hd bd
  exact ⟨fun a => {S : Finset (ι a) // S.card ≤ d a}, _, inferInstance, fun a S i => if i ∈ S.1 then 1 else 0,
    by ptime, fun a f hf zero => DegLE.eq_zero_of_low_weight hf fun S hS => zero ⟨S, hS⟩⟩
theorem Tests.deg_const [∀ a, Fintype (ι a)] (h : Listed e ι) (d : ℕ) : Tests e fun a => degLE (ι a → F2) F2 d :=
  .deg h (.const d) (((PTime.fintypeCard h).pbound.add (.const 1)).pow d)

theorem USpan.span [∀ a, Finite (ι a)] {v : ∀ a, ι a → Ω a → F2} (h : Listed e ι)
    (hv : PEval (ext e ι) fun p => v p.1 p.2) : USpan e fun a => Submodule.span F2 (Set.range (v a)) :=
  ⟨ι, _, fun _ => Fintype.ofFinite _, v, h, hv, fun _ => rfl⟩
theorem USpan.bot : USpan e fun a => (⊥ : Submodule F2 (Ω a → F2)) :=
  (USpan.span (v := fun a (_ : Unit) => (0 : Ω a → F2)) (.const _) (PTime.const 0)).congr fun a =>
    by
      symm
      show Submodule.span F2 (Set.range fun _ : Unit => (0 : Ω a → F2)) = ⊥
      exact Submodule.span_eq_bot.2 fun _ h => h.elim fun _ h => h.symm
theorem USpan.top [∀ a, Finite (Ω a)] (h : Listed e Ω) : USpan e fun a => (⊤ : Submodule F2 (Ω a → F2)) := by
  classical
  refine (USpan.span (v := fun a (i : Ω a) => (Pi.single i 1 : Ω a → F2)) h (by unfold PEval; ptime)).congr fun a => ?_
  exact (Pi.basisFun F2 (Ω a)).span_eq.symm.trans (congrArg _ (congrArg _ (funext (Pi.basisFun_apply F2 _))))
theorem USpan.sup (h : USpan e M) (h' : USpan e N) : USpan e fun a => M a ⊔ N a := by
  obtain ⟨I, _, _, v, hI, hv, eq⟩ := h
  obtain ⟨J, _, _, w, hJ, hw, eq'⟩ := h'
  refine (USpan.span (v := fun a => Sum.elim (v a) (w a)) (hI.sum hJ) (hv.sumElim hw)).congr fun a => ?_
  rw [Set.Sum.elim_range, Submodule.span_union, eq, eq']
theorem USpan.poly (h : USpan e M) (d : ℕ) : USpan e fun a => NormalForm.Poly d (M a) := by
  obtain ⟨I, _, _, v, hI, hv, eq⟩ := h
  refine (USpan.span (v := fun a (S : {S : Finset (I a) // S.card ≤ d}) => ∏ i ∈ S.1, v a i) (hI.card_le_const d)
    ?_).congr fun a => by rw [eq, poly_span_range]
  simp only [PEval] at *
  simp only [Finset.prod_apply]
  ptime

/-- The image of a computed subspace of vectors on a listed set is computed, for a linear map that can be
evaluated given a vector and a point. -/
theorem USpan.map [∀ a, Finite (ι a)] {V : ∀ a, Submodule F2 (ι a → F2)} {L : ∀ a, (ι a → F2) →ₗ[F2] (Ω a → F2)}
    (hι : Listed e ι) (h : USpan e V) (hL : PEval (ext e fun a => ι a → F2) fun p => L p.1 p.2) :
    USpan e fun a => (V a).map (L a) := by
  obtain ⟨I, _, _, v, hI, hv, eq⟩ := h
  refine (USpan.span (v := fun a i => L a (v a i)) hI ?_).congr fun a => ?_
  · simp only [PEval] at *
    have table : PTime (ext e I) fun p => v p.1 p.2 := .lam (by ptime) hv
    exact hL.pull (fun p : Σ q : Σ a, I a, Ω q.1 => ⟨⟨p.1.1, v p.1.1 p.1.2⟩, p.2⟩)
      ((ptree_ext.pull _ ptree_ext).node table.weaken |>.node PTime.var)
  · rw [eq, Submodule.map_span, ← Set.range_comp]
    rfl

/-- Belonging to a computed subspace is expressed by linear equations in the values at the test points. -/
theorem USpan.exists_equations (hH : Tests e H) (h : USpan e M) (hMH : ∀ a, M a ≤ H a) :
    ∃ (P : α → Type) (_ : ∀ a, Coded (P a)) (_ : ∀ a, Fintype (P a)) (pt : ∀ a, P a → Ω a) (R : ∀ a, P a → P a → F2),
      PTime e pt ∧ PTime e R ∧ ∀ a, ∀ f ∈ H a, f ∈ M a ↔ ∀ q, ∑ p, R a q p * f (pt a p) = 0 := by
  obtain ⟨P, _, _, pt, hpt, sep⟩ := hH
  obtain ⟨I, _, _, v, hI, hv, eq⟩ := h
  simp only [PEval] at hv
  have hP := hpt.listed
  obtain ⟨R, hR, spec⟩ := PTime.exists_equations (v := fun a i p => v a i (pt a p)) (by ptime) hP
  refine ⟨P, _, inferInstance, pt, R, hpt, hR, fun a f hf => ?_⟩
  rw [← spec a fun p => f (pt a p), eq, Submodule.mem_span_range_iff_exists_fun,
    Submodule.mem_span_range_iff_exists_fun]
  refine exists_congr fun c => ⟨fun h => funext fun p => by simp [← h], fun h => ?_⟩
  have mem : ∑ i, c i • v a i ∈ H a := hMH a (eq a ▸ (Submodule.mem_span_range_iff_exists_fun _).2 ⟨c, rfl⟩)
  exact sub_eq_zero.1 (sep a _ (sub_mem mem hf) fun p => by simpa [sub_eq_zero] using congrFun h p)

/-- The linear equations for subspaces indexed by an additional variable. -/
theorem USpan.exists_equations_curry {U : ∀ a, K a → Submodule F2 (Ω a → F2)} (hH : Tests e H)
    (h : USpan (ext e K) fun p => U p.1 p.2) (hUH : ∀ a k, U a k ≤ H a) :
    ∃ (P : ∀ a, K a → Type) (_ : ∀ a k, Coded (P a k)) (_ : ∀ a k, Fintype (P a k)) (pt : ∀ a k, P a k → Ω a)
      (R : ∀ a k, P a k → P a k → F2), Listed (ext e K) (fun p => P p.1 p.2) ∧ PTime (ext e K) (fun p => pt p.1 p.2) ∧
      PTime (ext e K) (fun p => R p.1 p.2) ∧
        ∀ a k, ∀ f ∈ H a, f ∈ U a k ↔ ∀ q, ∑ p, R a k q p * f (pt a k p) = 0 :=
  let ⟨P, _, _, pt, R, hpt, hR, spec⟩ := h.exists_equations (hH.pull _ ptree_ext) fun p => hUH p.1 p.2
  ⟨fun a k => P ⟨a, k⟩, inferInstance, inferInstance, fun a k => pt ⟨a, k⟩, fun a k => R ⟨a, k⟩, hpt.listed, hpt, hR,
    fun a k => spec ⟨a, k⟩⟩

theorem sum_mul_sum_smul_apply {Ω I P : Type} [Fintype I] [Fintype P] (r : P → F2) (pt : P → Ω) (c : I → F2)
    (v : I → Ω → F2) : ∑ p, r p * (∑ i, c i • v i) (pt p) = ∑ i, c i * ∑ p, r p * v i (pt p) := by
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_left_comm (r _)]
  exact Finset.sum_comm

/-- The spanning families for subspaces indexed by an additional variable. -/
theorem USpan.curry {U : ∀ a, K a → Submodule F2 (Ω a → F2)} (h : USpan (ext e K) fun p => U p.1 p.2) :
    ∃ (I : ∀ a, K a → Type) (_ : ∀ a k, Coded (I a k)) (_ : ∀ a k, Fintype (I a k)) (u : ∀ a k, I a k → Ω a → F2),
      Listed (ext e K) (fun p => I p.1 p.2) ∧
      PTime (ext (ext (ext e K) fun p => I p.1 p.2) fun p => Ω p.1.1) (fun p => u p.1.1.1 p.1.1.2 p.1.2 p.2) ∧
      ∀ a k, U a k = Submodule.span F2 (Set.range (u a k)) :=
  let ⟨I, _, _, u, hI, hu, eq⟩ := h
  ⟨fun a k => I ⟨a, k⟩, inferInstance, inferInstance, fun a k => u ⟨a, k⟩, hI, hu, fun a k => eq ⟨a, k⟩⟩

section
variable [∀ a, Finite (K a)] {U : ∀ a, K a → Submodule F2 (Ω a → F2)} {c : ∀ a, K a → Prop}
theorem USpan.biSup (hK : Listed e K) (hc : PDec (ext e K) fun p => c p.1 p.2)
    (h : USpan (ext e K) fun p => U p.1 p.2) : USpan e fun a => ⨆ (v : K a) (_ : c a v), U a v := by
  obtain ⟨I, _, _, u, hI, hu, eq⟩ := h.curry
  refine (USpan.span (v := fun a (j : Σ v : {v // c a v}, I a v.1) => u a j.1.1 j.2) (by ptime) ?_).congr fun a => ?_
  · unfold PEval
    ptime
  · simp only [Set.range_sigma_eq_iUnion_range, Submodule.span_iUnion, iSup_subtype', eq]
theorem USpan.iSup (hK : Listed e K) (h : USpan (ext e K) fun p => U p.1 p.2) : USpan e fun a => ⨆ v, U a v :=
  (USpan.biSup (c := fun _ _ => True) hK (.const _) h).congr fun _ => by simp
/-- Within a tested space, an intersection of subspaces is the kernel of their equations. -/
theorem USpan.inf_biInf (hH : Tests e H) (hK : Listed e K) (hc : PDec (ext e K) fun p => c p.1 p.2) (hM : USpan e M)
    (h : USpan (ext e K) fun p => U p.1 p.2) (hMH : ∀ a, M a ≤ H a) (hUH : ∀ a v, U a v ≤ H a) :
    USpan e fun a => M a ⊓ ⨅ (v : K a) (_ : c a v), U a v := by
  obtain ⟨P, _, _, pt, R, hP, hpt, hR, spec⟩ := h.exists_equations_curry hH hUH
  obtain ⟨I, _, _, m, hI, hm, eq⟩ := hM
  simp only [PEval] at hm
  have := fun a => Fintype.ofFinite (Σ k : {k // c a k}, P a k.1)
  have hQ : Listed e fun a => Σ k : {k // c a k}, P a k.1 := by ptime
  obtain ⟨w, hw, ker⟩ := PTime.exists_kernel (e := e)
    (v := fun a i (q : Σ k : {k // c a k}, P a k.1) => ∑ p, R a q.1 q.2 p * m a i (pt a q.1 p)) (by ptime) hQ
  refine ((USpan.span (v := w) hI hw.unlam.unlam).map (L := fun a => Fintype.linearCombination F2 (m a)) hI
    ?_).congr fun a => ?_
  · simp only [PEval, Fintype.linearCombination_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    ptime
  have iff (x : I a → F2) : (∑ i, x i • m a i ∈ ⨅ (v : K a) (_ : c a v), U a v) ↔
      x ∈ Submodule.span F2 (Set.range (w a)) := by
    have mem : ∑ i, x i • m a i ∈ H a := hMH a (eq a ▸ (Submodule.mem_span_range_iff_exists_fun _).2 ⟨x, rfl⟩)
    simp only [Submodule.mem_iInf, spec a _ _ mem, ker, sum_mul_sum_smul_apply]
    simp [funext_iff, Sigma.forall]
  ext f
  simp only [Submodule.mem_inf, Submodule.mem_map, Fintype.linearCombination_apply, ← iff, eq,
    Submodule.mem_span_range_iff_exists_fun]
  exact ⟨fun ⟨⟨x, hx⟩, hf⟩ => ⟨x, hx ▸ hf, hx⟩, fun ⟨x, hf, hx⟩ => ⟨⟨x, hx⟩, hx ▸ hf⟩⟩
theorem USpan.inf (hH : Tests e H) (h : USpan e M) (h' : USpan e N) (hMH : ∀ a, M a ≤ H a) (hNH : ∀ a, N a ≤ H a) :
    USpan e fun a => M a ⊓ N a :=
  (USpan.inf_biInf (K := fun _ => Unit) (c := fun _ _ => True) (U := fun a _ => N a) hH (.const _) (.const _) h
    (h'.pull _ ptree_ext) hMH fun a _ => hNH a).congr fun _ => by simp [iInf_unique]
/-- The part of `M` held by the players not in a given small set. -/
theorem USpan.inf_outside (hH : Tests e H) (hK : Listed e K) (h : USpan (ext e K) fun p => U p.1 p.2) (hM : USpan e M)
    (hUH : ∀ a v, U a v ≤ H a) (hMH : ∀ a, M a ≤ H a) (n : ℕ) :
    USpan (ext e fun a => {T : Finset (K a) // T.card ≤ n}) fun p => M p.1 ⊓ ⨅ v ∉ p.2.1, U p.1 v :=
  USpan.inf_biInf (K := fun p : Σ a, {T : Finset (K a) // T.card ≤ n} => K p.1) (c := fun p v => v ∉ p.2.1)
    (U := fun p => U p.1) (hH.pull _ ptree_ext) (by ptime) (by ptime) (hM.pull _ ptree_ext)
    (h.pull _ (ptree_ext.ext_map K)) (fun p => hMH p.1) fun p => hUH p.1
theorem USpan.shared (hH : Tests e H) (hK : Listed e K) (h : USpan (ext e K) fun p => U p.1 p.2)
    (hUH : ∀ a v, U a v ≤ H a) (Δ : ℕ) (hΔ : ∀ a, Δ < Nat.card (K a)) : USpan e fun a => Shared Δ (U a) := by
  have := fun a => Fintype.ofFinite (K a)
  have parts := USpan.inf_outside (M := fun a => ⨆ v, U a v) hH hK h (.iSup hK h) hUH (fun a => iSup_le (hUH a)) Δ
  exact (USpan.iSup (K := fun a => {T : Finset (K a) // T.card ≤ Δ}) (U := fun a T => (⨆ v, U a v) ⊓ ⨅ v ∉ T.1, U a v)
    (hK.card_le_const Δ) parts).congr fun a => shared_eq_iSup (hΔ a)
theorem USpan.missed (hH : Tests e H) (hK : Listed e K) (h : USpan (ext e K) fun p => U p.1 p.2) (hM : USpan e M)
    (hUH : ∀ a v, U a v ≤ H a) (hMH : ∀ a, M a ≤ H a) (Δ d D : ℕ) (hc : PDec (ext e K) fun p => c p.1 p.2) :
    USpan e fun a => Missed (U a) (M a) Δ d {v | c a v} D := by
  classical
  have := fun a => Fintype.ofFinite (K a)
  exact (USpan.biSup (U := fun a T => NormalForm.Poly d (M a ⊓ ⨅ v ∉ T.1, U a v))
    (c := fun a T => (T.1.filter (c a)).card ≤ D) (hK.card_le_const (d * Δ)) (by ptime)
    ((USpan.inf_outside hH hK h hM hUH hMH (d * Δ)).poly d)).congr fun a => missed_eq_iSup
end

/-- Coordinates of a function in the span of a computed family. -/
theorem PEval.exists_coords [∀ a, Fintype (ι a)] {v : ∀ a, ι a → Ω a → F2} (hH : Tests e H) (hι : Listed e ι)
    (hv : PEval (ext e ι) fun p => v p.1 p.2) (hf : PEval e f) (hvH : ∀ a i, v a i ∈ H a)
    (mem : ∀ a, f a ∈ Submodule.span F2 (Set.range (v a))) :
    ∃ c : ∀ a, ι a → F2, PTime e c ∧ ∀ a, f a = ∑ i, c a i • v a i := by
  obtain ⟨P, _, _, pt, hpt, sep⟩ := hH
  have hP := hpt.listed
  simp only [PEval] at hv hf
  obtain ⟨c, hc, eq⟩ := PTime.exists_solution (e := e) (v := fun a i p => v a i (pt a p))
    (b := fun a p => f a (pt a p)) (by ptime) (by ptime) fun a =>
      ((Submodule.mem_span_range_iff_exists_fun _).1 (mem a)).imp fun c hc => funext fun p => by simp [← hc]
  refine ⟨c, hc, fun a => sub_eq_zero.1 (sep a _ (sub_mem ?_ ?_) fun p => ?_)⟩
  · exact Submodule.span_le.2 (Set.range_subset_iff.2 (hvH a)) (mem a)
  · exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hvH a i)
  · simpa [sub_eq_zero] using congrFun (eq a) p

/-- If an affine system of membership conditions has a solution, then it has a computed one. -/
theorem exists_solution [∀ a, Fintype (ι a)] [∀ a, Finite (κ a)] {Z : ∀ a, ι a → Submodule F2 (Ω a → F2)}
    {T : ∀ a, κ a → Submodule F2 (Ω a → F2)} {b : ∀ a, κ a → Ω a → F2} {A : ∀ a, κ a → ι a → F2} (hH : Tests e H)
    (hι : Listed e ι) (hκ : Listed e κ) (hZ : USpan (ext e ι) fun p => Z p.1 p.2)
    (hT : USpan (ext e κ) fun p => T p.1 p.2) (hb : PEval (ext e κ) fun p => b p.1 p.2) (hA : PTime e A)
    (hZH : ∀ a i, Z a i ≤ H a) (hTH : ∀ a k, T a k ≤ H a) (hbH : ∀ a k, b a k ∈ H a)
    (ex : ∀ a, ∃ z : ι a → Ω a → F2, (∀ i, z i ∈ Z a i) ∧ ∀ k, b a k + ∑ i, A a k i • z i ∈ T a k) :
    ∃ z : ∀ a, ι a → Ω a → F2, PEval (ext e ι) (fun p => z p.1 p.2) ∧
      ∀ a, (∀ i, z a i ∈ Z a i) ∧ ∀ k, b a k + ∑ i, A a k i • z a i ∈ T a k := by
  obtain ⟨P, _, _, pt, R, hP, hpt, hR, spec⟩ := hT.exists_equations_curry hH hTH
  obtain ⟨J, _, _, u, hJ, hu, eq⟩ := hZ.curry
  simp only [PEval] at hb ⊢
  have := fun a => Fintype.ofFinite (κ a)
  have hQ : Listed e fun a => Σ k, P a k := by ptime
  have hI : Listed e fun a => Σ i, J a i := by ptime
  have mem (a i) (x : J a i → F2) : ∑ j, x j • u a i j ∈ Z a i :=
    eq a i ▸ (Submodule.mem_span_range_iff_exists_fun _).2 ⟨x, rfl⟩
  -- rewrite the system in terms of the coordinates of the unknowns
  have iff (a) (x : (Σ i, J a i) → F2) : (∀ k, b a k + ∑ i, A a k i • ∑ j, x ⟨i, j⟩ • u a i j ∈ T a k) ↔
      (fun q : Σ k, P a k => ∑ p, R a q.1 q.2 p * b a q.1 (pt a q.1 p)) = ∑ j : Σ i, J a i, x j •
        fun q : Σ k, P a k => ∑ p, R a q.1 q.2 p * (A a q.1 j.1 * u a j.1 j.2 (pt a q.1 p)) := by
    have sum (k) : ∑ i, A a k i • ∑ j, x ⟨i, j⟩ • u a i j = ∑ j : Σ i, J a i, x j • A a k j.1 • u a j.1 j.2 := by
      simp only [Fintype.sum_sigma, Finset.smul_sum, smul_comm (A a k _)]
    rw [funext_iff, Sigma.forall]
    refine forall_congr' fun k => ?_
    rw [spec a k _ (add_mem (hbH a k) (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hZH a i (mem a i _)))),
      sum]
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, sum_mul_sum_smul_apply, CharTwo.add_eq_zero]
    simp
  obtain ⟨x, hx, solves⟩ := PTime.exists_solution (e := e)
    (v := fun a (j : Σ i, J a i) (q : Σ k, P a k) => ∑ p, R a q.1 q.2 p * (A a q.1 j.1 * u a j.1 j.2 (pt a q.1 p)))
    (b := fun a q => ∑ p, R a q.1 q.2 p * b a q.1 (pt a q.1 p)) (by ptime) (by ptime) fun a => by
      obtain ⟨z, hz, h⟩ := ex a
      choose x hx using fun i => (Submodule.mem_span_range_iff_exists_fun _).1 (eq a i ▸ hz i)
      exact ⟨fun j => x j.1 j.2, (iff a _).1 (by simpa only [hx] using h)⟩
  refine ⟨fun a i => ∑ j, x a ⟨i, j⟩ • u a i j, ?_, fun a => ⟨fun i => mem a i _, (iff a _).2 (solves a)⟩⟩
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  ptime

/-- A spanning family whose length is given in advance. -/
theorem USpan.exists_spanning [∀ a, Fintype (ι a)] {V : ∀ a, Submodule F2 (ι a → F2)} {s : α → ℕ} (hι : Listed e ι)
    (h : USpan e V) (hs : PTime e s) (le : ∀ a, Module.finrank F2 (V a) ≤ s a) :
    ∃ v : ∀ a, Fin (s a) → ι a → F2, PTime e v ∧ ∀ a, V a = Submodule.span F2 (Set.range (v a)) := by
  obtain ⟨I, _, _, u, hI, hu, eq⟩ := h
  have table : PTime e u := .lam hI (.lam (by ptime) hu)
  obtain ⟨t, ht, spec⟩ := table.exists_basis_card
  refine ⟨fun a k => (sorted (t a))[k.1]?.elim 0 (u a), by ptime, fun a => le_antisymm ?_ (Submodule.span_le.2 ?_)⟩
  · rw [eq, ← (spec a).1]
    refine Submodule.span_mono ?_
    rintro _ ⟨i, hi, rfl⟩
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem (mem_sorted.2 hi)
    have lt : k < s a := hk.trans_le (by rw [length_sorted, (spec a).2, ← eq]; exact le a)
    exact ⟨⟨k, lt⟩, by simp [List.getElem?_eq_getElem hk]⟩
  · rintro _ ⟨k, rfl⟩
    dsimp only
    cases (sorted (t a))[k.1]? with
    | none => exact zero_mem _
    | some i => exact eq a ▸ Submodule.subset_span ⟨i, rfl⟩
theorem USpan.finrank [∀ a, Fintype (ι a)] {V : ∀ a, Submodule F2 (ι a → F2)} (hι : Listed e ι) (h : USpan e V) :
    PTime e fun a => Module.finrank F2 (V a) := by
  obtain ⟨I, _, _, u, hI, hu, eq⟩ := h
  obtain ⟨t, ht, spec⟩ := PTime.exists_basis_card (v := u) (.lam hI (.lam (by ptime) hu))
  exact ht.card.congr fun a => by rw [eq, (spec a).2]

end Pke.UNormalForm
