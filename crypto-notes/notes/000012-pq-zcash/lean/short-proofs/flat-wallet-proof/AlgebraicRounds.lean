import PublicCoinTrees
import Support.SeededPinGenerators

/-! Algebraic rounds.  All lemmas hold for ARBITRARY hidden tables over K (no bits
assumed) and in any characteristic (in characteristic 2 read - as +). -/
open Polynomial Finset
namespace SampledLists
open Pt
open UniformProbability (Pr Pr_mono Pr_false Pr_nonneg)
variable {K : Type} [Field K] [Fintype K]
local notation "q" => (Fintype.card K : ℚ)

/-- t reduces the claim "v = tv" to "v' = tv' o" (o = public output), on outputs with ok o -/
structure Rd {O : Type} (t : K → Pt (O × K)) (ok : O → Prop) (tv : K) (tv' : O → K) : Prop where
  sound : ∀ v, v ≠ tv → Holds (fun o => ok o.1 → o.2 ≠ tv' o.1) (t v)
  compl : Wins (fun o => ok o.1 → o.2 = tv' o.1) (t tv)

lemma Pr_poly {g : K[X]} (hg : g ≠ 0) {d : ℕ} (hd : g.natDegree ≤ d) :
    Pr (fun x : K => g.eval x = 0) ≤ d / q := by
  classical
  unfold Pr
  gcongr
  refine (card_le_card (t := g.roots.toFinset) fun x h => ?_).trans
    ((Multiset.toFinset_card_le _).trans ((card_roots' g).trans hd))
  simpa [hg] using h

lemma Pr_one {p : K → Prop} (h : ∀ x y, p x → p y → x = y) : Pr p ≤ 1 / q := by
  unfold Pr
  gcongr
  norm_cast
  exact card_le_one.2 fun x a y b => h x y (by simpa using a) (by simpa using b)

section Iter
variable (ε : ℚ) (M : Type)
/-- l rounds: message m, coin x ∈ K, v := u b x m v -/
def iter : (l : ℕ) → (Fin l → K → M → K → K) → K → Pt ((Fin l → K) × K)
  | 0, _, v => ret (Fin.elim0, v)
  | l + 1, u, v => round ε M K inferInstance fun m x =>
      (iter l (Fin.tail u) (u 0 x m v)).bind fun o => ret (Fin.cons x o.1, o.2)

variable {ε M}
lemma iter_triv (h : 0 ≤ ε) : ∀ l u (v : K), Holds (fun _ => True) (iter ε M l u v)
  | 0, _, _ => .ret trivial
  | l + 1, _, _ => .round (fun _ _ => False) (fun _ => by rw [Pr_false (by simp)]; exact h)
      fun _ _ _ => (iter_triv h l _ _).bind fun _ _ => .ret trivial
lemma iter_triv' [Nonempty M] : ∀ l u (v : K), Wins (fun _ => True) (iter ε M l u v)
  | 0, _, _ => .ret trivial
  | l + 1, _, _ => .round (Classical.arbitrary M)
      fun _ => (iter_triv' l _ _).bind fun _ _ => .ret trivial

lemma Rd.nil {u} {ok} {tv : K} {tv'} (h : tv' Fin.elim0 = tv) : Rd (iter ε M 0 u) ok tv tv' :=
  ⟨fun _ hv => .ret fun _ => by rwa [h], .ret fun _ => h.symm⟩

lemma Rd.cons {l : ℕ} {u : Fin (l + 1) → K → M → K → K} {ok : K → Prop} {tv : K}
    {tv' : (Fin (l + 1) → K) → K} (t1 : K → K) (h0 : 0 ≤ ε)
    (hs : ∀ m v, v ≠ tv → Pr (fun x => ok x ∧ u 0 x m v = t1 x) ≤ ε)
    (hc : ∃ m, ∀ x, ok x → u 0 x m tv = t1 x)
    (ih : ∀ x, Rd (iter ε M l (Fin.tail u)) (fun xs => ∀ b, ok (xs b)) (t1 x)
      fun xs => tv' (Fin.cons x xs)) :
    Rd (iter ε M (l + 1) u) (fun xs => ∀ b, ok (xs b)) tv tv' := by
  refine ⟨fun v hv => .round _ (fun m => hs m v hv) fun m x hx => ?_, ?_⟩
  · by_cases h : ok x
    · exact ((ih x).sound _ fun e => hx ⟨h, e⟩).bind fun o ho => .ret fun a => ho fun b => a b.succ
    · exact (iter_triv h0 _ _ _).bind fun o _ => .ret fun a => absurd (a 0) h
  · obtain ⟨m, hm⟩ := hc
    have : Nonempty M := ⟨m⟩
    refine .round m fun x => ?_
    by_cases h : ok x
    · rw [hm x h]
      exact (ih x).compl.bind fun o ho => .ret fun a => ho fun b => a b.succ
    · exact (iter_triv' _ _ _).bind fun o _ => .ret fun a => absurd (a 0) h
end Iter

section Fold
variable {V : Type} [AddCommGroup V] [Module K V] {l : ℕ}
/-- Σ_c Π_b w(x_b, c_b) T(c) -/
def tfold (w : K → Bool → K) (x : Fin l → K) (T : (Fin l → Bool) → V) : V :=
  ∑ c, (∏ b, w (x b) (c b)) • T c
/-- one fold -/
def fold1 (w : K → Bool → K) (x : K) (T : (Fin (l + 1) → Bool) → V) (c : Fin l → Bool) : V :=
  w x false • T (Fin.cons false c) + w x true • T (Fin.cons true c)
def eqw (x : K) (c : Bool) : K := if c then x else 1 - x
def tw (x : K) (c : Bool) : K := if c then x else 1
noncomputable def twi (x : K) (c : Bool) : K := if c then x⁻¹ else 1
def tws (x : K) (c : Bool) : K := if c then 1 else x

lemma sum_cube {A : Type} [AddCommMonoid A] (f : (Fin (l + 1) → Bool) → A) :
    ∑ c, f c = ∑ c : Fin l → Bool, (f (Fin.cons false c) + f (Fin.cons true c)) := by
  rw [← (Fin.consEquiv fun _ => Bool).sum_comp, Fintype.sum_prod_type_right]
  simp [Fin.consEquiv, add_comm]
lemma tfold_zero (w) (x : Fin 0 → K) (T : (Fin 0 → Bool) → V) : tfold w x T = T Fin.elim0 := by
  simp [tfold]; congr
lemma tfold_cons (w) (x : K) (xs : Fin l → K) (T : (Fin (l + 1) → Bool) → V) :
    tfold w (Fin.cons x xs) T = tfold w xs (fold1 w x T) := by
  unfold tfold fold1
  rw [sum_cube]
  simp [Fin.prod_univ_succ, smul_smul, mul_comm]
lemma tfold_map {V' : Type} [AddCommGroup V'] [Module K V'] (L : V →ₗ[K] V') (w) (x : Fin l → K) (T) :
    L (tfold w x T) = tfold w x fun c => L (T c) := by simp [tfold]

/-- weights for which a fold of a nonzero pair has at most one root -/
def OneRoot (w : K → Bool → K) : Prop :=
  ∀ x y, x ≠ y → w x false * w y true - w y false * w x true ≠ 0
lemma oneRoot_eqw : OneRoot (eqw : K → _) := fun x y h e => h (by
  simp only [eqw, ite_true, Bool.false_eq_true, ite_false] at e; linear_combination -e)
lemma oneRoot_tw : OneRoot (tw : K → _) := fun x y h e => h (by
  simp only [tw, ite_true, Bool.false_eq_true, ite_false] at e; linear_combination -e)

lemma Pr_fold1 {w : K → Bool → K} (hw : OneRoot w) {T : (Fin (l + 1) → Bool) → V} (hT : T ≠ 0) :
    Pr (fun x => fold1 w x T = 0) ≤ 1 / q := Pr_one fun x y hx hy => by
  by_contra h
  refine hT (funext fun c => ?_)
  have a := congrFun hx (Fin.tail c)
  have b := congrFun hy (Fin.tail c)
  simp only [fold1, Pi.zero_apply] at a b
  refine (smul_eq_zero.1 ?_).resolve_left (hw x y h)
  rw [← Fin.cons_self_tail c]
  cases c 0
  · linear_combination (norm := module) w y true • a - w x true • b
  · linear_combination (norm := module) w x false • b - w y false • a

/-- **alive**: along ANY iterated rounds with error label ≥ 1/|K| a nonzero table keeps a nonzero fold -/
theorem alive {w : K → Bool → K} (hw : OneRoot w) {ε : ℚ} (hε : 1 / q ≤ ε) {M : Type} :
    ∀ l u (v : K) (T : (Fin l → Bool) → V), T ≠ 0 → Holds (fun o => tfold w o.1 T ≠ 0) (iter ε M l u v)
  | 0, _, _, T, h => .ret fun e => h (funext fun c => by
      rw [tfold_zero] at e; rw [Subsingleton.elim c Fin.elim0]; exact e)
  | l + 1, _, _, T, h => .round (fun _ x => fold1 w x T = 0) (fun _ => (Pr_fold1 hw h).trans hε)
      fun _ _ hx => (alive hw hε l _ _ _ hx).bind fun o ho => .ret (by rwa [tfold_cons])

/-- **batching by tensor coins drawn at once** -/
theorem Pr_tfold {w : K → Bool → K} (hw : OneRoot w) :
    ∀ l (T : (Fin l → Bool) → V), T ≠ 0 → Pr (fun x => tfold w x T = 0) ≤ l / q
  | 0, T, h => by
    rw [Pr_false fun x e => h (funext fun c => by
      rw [tfold_zero] at e; rw [Subsingleton.elim c Fin.elim0]; exact e)]; positivity
  | l + 1, T, h => by
    rw [← Pr_equiv (Fin.consEquiv fun _ => K)]
    refine (Pr_step (fun x => fold1 w x T = 0) _ (c := l / q) (by positivity) fun x hx => ?_).trans ?_
    · refine le_trans (Pr_mono fun xs e => ?_) (Pr_tfold hw l _ hx)
      rw [← tfold_cons]; exact e
    · have := Pr_fold1 hw h
      push_cast; rw [add_div]; linarith
end Fold

/-- **batching by powers** -/
theorem Pr_powers {n : ℕ} {a b : Fin n → K} (h : a ≠ b) :
    Pr (fun g : K => ∑ s : Fin n, g ^ (s : ℕ) * a s = ∑ s : Fin n, g ^ (s : ℕ) * b s) ≤ ((n - 1 : ℕ) : ℚ) / q :=
  le_trans (Pr_mono fun g e => by simp [mul_sub, e]) (Pr_pow (sub_ne_zero.2 h))

section Poly
variable {d : ℕ}
/-- Σ_j (x^(j+1) - μ_j) h_j; for example d = 2, μ = r, or μ_j = Σ a_δ δ^(j+1) -/
def wP (μ : Fin d → K) (x : K) (h : Fin d → K) : K := ∑ j : Fin d, (x ^ ((j : ℕ) + 1) - μ j) * h j
lemma wP_add (μ : Fin d → K) (x) (a b) : wP μ x (a + b) = wP μ x a + wP μ x b := by
  simp [wP, mul_add, sum_add_distrib]
lemma wP_two (r x : K) (h : Fin 2 → K) : wP (fun _ => r) x h = (x - r) * h 0 + (x ^ 2 - r) * h 1 := by
  simp [wP]

lemma wP_sound (μ δ : Fin d → K) {e : K} (he : e ≠ 0) : Pr (fun x => e + wP μ x δ = 0) ≤ d / q := by
  refine le_trans (Pr_mono fun x h => ?_) (Pr_pow (w := d + 1)
    (c := Fin.cons (e - ∑ j, μ j * δ j) δ) fun h => he ?_)
  · simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Fin.val_zero, Fin.val_succ, pow_zero]
    simp only [wP, sub_mul, sum_sub_distrib] at h
    linear_combination h
  · have h1 : ∀ j, δ j = 0 := fun j => congrFun h j.succ
    simpa [h1] using congrFun h 0

lemma eval_split {g : K[X]} (hg : g.natDegree ≤ d) (x : K) :
    g.eval x = g.coeff 0 + ∑ j : Fin d, x ^ ((j : ℕ) + 1) * g.coeff (j + 1) := by
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hg), Finset.sum_range, Fin.sum_univ_succ]
  simp [mul_comm]

/-- **one polynomial round**, functional Σ_δ a_δ g(δ) with Σ a_δ = 1; padded -/
theorem poly_round {Δ : Type} [Fintype Δ] (a pt : Δ → K) (ha : ∑ i, a i = 1) {μ : Fin d → K}
    (hμ : ∀ j, μ j = ∑ i, a i * pt i ^ ((j : ℕ) + 1)) {g : K[X]} (hg : g.natDegree ≤ d) (ρ : K)
    (pad : Fin d → K) :
    (∀ m v, v ≠ ∑ i, a i * g.eval (pt i) + ρ →
      Pr (fun x => v + wP μ x m = g.eval x + (ρ + wP μ x pad)) ≤ d / q) ∧
    ∃ m, ∀ x, ∑ i, a i * g.eval (pt i) + ρ + wP μ x m = g.eval x + (ρ + wP μ x pad) := by
  have key : ∀ x, ∑ i, a i * g.eval (pt i) + wP μ x (fun j : Fin d => g.coeff (j + 1)) = g.eval x := fun x => by
    simp only [eval_split hg, mul_add, sum_add_distrib, ← sum_mul, ha, wP, sub_mul, sum_sub_distrib, hμ]
    simp only [mul_sum, sum_mul, mul_assoc]
    rw [sum_comm]; ring
  refine ⟨fun m v hv => le_trans (Pr_mono fun x h => ?_)
    (wP_sound μ (m - ((fun j : Fin d => g.coeff (j + 1)) + pad)) (sub_ne_zero.2 hv)),
    (fun j : Fin d => g.coeff (j + 1)) + pad, fun x => by rw [wP_add, ← key x]; ring⟩
  have := wP_add μ x (m - ((fun j : Fin d => g.coeff (j + 1)) + pad)) ((fun j : Fin d => g.coeff (j + 1)) + pad)
  rw [sub_add_cancel, wP_add] at this
  linear_combination h - this - key x

variable {V : Type} [AddCommGroup V] [Module K V]
/-- P has degree ≤ d on lines -/
def Deg (P : V → K) (d : ℕ) : Prop :=
  ∀ a b : V, ∃ g : K[X], g.natDegree ≤ d ∧ ∀ x : K, P ((1 - x) • a + x • b) = g.eval x
lemma Deg.lin (L : V →ₗ[K] K) : Deg L 1 := fun a b =>
  ⟨C (L b - L a) * X + C (L a), natDegree_linear_le, fun x => by simp; ring⟩
lemma Deg.mono {P : V → K} {e} (h : Deg P d) (hd : d ≤ e) : Deg P e := fun a b =>
  let ⟨g, h1, h2⟩ := h a b; ⟨g, h1.trans hd, h2⟩
lemma Deg.add {P P' : V → K} (h : Deg P d) (h' : Deg P' d) : Deg (fun a => P a + P' a) d := fun a b =>
  let ⟨g, h1, h2⟩ := h a b; let ⟨g', h3, h4⟩ := h' a b
  ⟨g + g', (natDegree_add_le _ _).trans (max_le h1 h3), fun x => by simp [h2, h4]⟩
lemma Deg.mul {P P' : V → K} {e} (h : Deg P d) (h' : Deg P' e) : Deg (fun a => P a * P' a) (d + e) :=
  fun a b => let ⟨g, h1, h2⟩ := h a b; let ⟨g', h3, h4⟩ := h' a b
  ⟨g * g', natDegree_mul_le.trans (add_le_add h1 h3), fun x => by simp [h2, h4]⟩
lemma Deg.sum {I : Type} (S : Finset I) {P : I → V → K} (h : ∀ i, Deg (P i) d) :
    Deg (fun a => ∑ i ∈ S, P i a) d := fun a b => by
  choose g h1 h2 using fun i => h i a b
  exact ⟨∑ i ∈ S, g i, natDegree_sum_le_of_forall_le _ _ fun i _ => h1 i,
    fun x => by simp [h2, eval_finsetSum]⟩

/-- **eq-sumcheck**, l padded rounds at τ_b of degree d; the rider passes with factor 1 -/
theorem eq_rounds {P : V → K} (hP : Deg P d) {ε : ℚ} (hε : d / q ≤ ε) :
    ∀ l (τ : Fin l → K) (T : (Fin l → Bool) → V) (ρ : K) (pad : Fin l → Fin d → K),
    Rd (iter ε (Fin d → K) l fun b x m v => v + wP (fun _ => τ b) x m) (fun xs => ∀ b, (fun _ => True) (xs b))
      (tfold eqw τ (fun c => P (T c)) + ρ)
      fun x => P (tfold eqw x T) + (ρ + ∑ b, wP (fun _ => τ b) (x b) (pad b))
  | 0, _, _, _, _ => .nil (by simp [tfold_zero])
  | l + 1, τ, T, ρ, pad => by
    choose g h1 h2 using fun c : Fin l → Bool => hP (T (Fin.cons false c)) (T (Fin.cons true c))
    have hG : ∀ x, (∑ c, C (∏ b, eqw (Fin.tail τ b) (c b)) * g c).eval x =
        tfold eqw (Fin.tail τ) fun c => P (fold1 eqw x T c) := fun x => by
      simp only [eval_finsetSum, eval_mul, eval_C, tfold, ← h2]; rfl
    obtain ⟨a, m, b⟩ := poly_round (eqw (τ 0)) (fun c => if c then 1 else 0) (by simp [eqw])
      (μ := fun _ : Fin d => τ 0) (by simp [eqw]) (natDegree_sum_le_of_forall_le univ
        (fun c => C (∏ b, eqw (Fin.tail τ b) (c b)) * g c) fun c _ =>
        (natDegree_C_mul_le _ _).trans (h1 c)) ρ (pad 0)
    simp only [hG] at a b
    have e : (∑ i : Bool, eqw (τ 0) i * tfold eqw (Fin.tail τ) fun c =>
        P (fold1 eqw (if i then (1 : K) else 0) T c)) = tfold eqw τ fun c => P (T c) := by
      conv_rhs => rw [← Fin.cons_self_tail τ, tfold_cons]
      simp only [tfold, mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun c _ => ?_
      generalize ∏ b, eqw (Fin.tail τ b) (c b) = z
      simp [fold1, eqw]; ring
    rw [e] at a b
    refine .cons (ok := fun _ => True) _ (le_trans (by positivity) hε)
      (fun m v hv => ((Pr_mono fun x h => h.2).trans (a m v hv)).trans hε) ⟨m, fun x _ => b x⟩ fun x => ?_
    convert eq_rounds hP hε l (Fin.tail τ) (fold1 eqw x T) (ρ + wP (fun _ => τ 0) x (pad 0))
      (Fin.tail pad) using 2
    · rfl
    simp [tfold_cons, Fin.sum_univ_succ, add_assoc, Fin.tail]
end Poly

section IP
variable {V W : Type} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  (β : V →ₗ[K] W →ₗ[K] K)
/-- the rider after the rounds: ρ := s(x) ρ + w0(x) pad0 + w2(x) pad2 -/
def rid (s w0 w2 : K → K) : (l : ℕ) → (Fin l → K) → (Fin l → K × K) → K → K
  | 0, _, _, ρ => ρ
  | l + 1, x, pad, ρ => rid s w0 w2 l (Fin.tail x) (Fin.tail pad)
      (s (x 0) * ρ + (w0 (x 0) * (pad 0).1 + w2 (x 0) * (pad 0).2))
lemma rid_one (w0 w2 : K → K) : ∀ l x pad ρ, rid (fun _ => 1) w0 w2 l x pad ρ =
    ρ + ∑ b, (w0 (x b) * (pad b).1 + w2 (x b) * (pad b).2)
  | 0, _, _, _ => by simp [rid]
  | l + 1, _, _, _ => by rw [rid, rid_one, Fin.sum_univ_succ, one_mul, add_assoc]; rfl
lemma rid_zero (s w0 w2 : K → K) : ∀ l x ρ, rid s w0 w2 l x 0 ρ = (∏ b, s (x b)) * ρ
  | 0, _, _ => by simp [rid]
  | l + 1, x, ρ => by
    rw [rid, show Fin.tail (0 : Fin (l + 1) → K × K) = 0 from rfl, rid_zero, Fin.prod_univ_succ]
    simp [Fin.tail]; ring

lemma ip_rounds {ε : ℚ} (h0 : 0 ≤ ε) (ok : K → Prop) (wa wb : K → Bool → K) (s w0 w2 : K → K)
    (hs : ∀ e d0 d2, e ≠ 0 → Pr (fun x => ok x ∧ s x * e + (w0 x * d0 + w2 x * d2) = 0) ≤ ε)
    (hc : ∀ a b c d : K, ∃ m0 m2, ∀ x, ok x → wa x false * wb x false * a + wa x false * wb x true * b +
      wa x true * wb x false * c + wa x true * wb x true * d = s x * (a + d) + (w0 x * m0 + w2 x * m2)) :
    ∀ l (A : (Fin l → Bool) → V) (B : (Fin l → Bool) → W) (ρ : K) (pad : Fin l → K × K),
    Rd (iter ε (K × K) l fun _ x m v => s x * v + (w0 x * m.1 + w2 x * m.2)) (fun xs => ∀ b, ok (xs b))
      (∑ c, β (A c) (B c) + ρ) fun x => β (tfold wa x A) (tfold wb x B) + rid s w0 w2 l x pad ρ
  | 0, _, _, _, _ => .nil (by simp [tfold, rid])
  | l + 1, A, B, ρ, pad => by
    let p := fun i j => ∑ c : Fin l → Bool, β (A (Fin.cons i c)) (B (Fin.cons j c))
    obtain ⟨m0, m2, hm⟩ := hc (p false false) (p false true) (p true false) (p true true)
    have key : ∀ x, ok x → ∑ c, β (fold1 wa x A c) (fold1 wb x B c) =
        s x * (∑ c, β (A c) (B c)) + (w0 x * m0 + w2 x * m2) := fun x hx => by
      rw [sum_cube, sum_add_distrib]
      refine Eq.trans ?_ (hm x hx)
      simp only [p, mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun c _ => by simp [fold1]; ring
    refine .cons (fun x => ∑ c, β (fold1 wa x A c) (fold1 wb x B c) +
      (s x * ρ + (w0 x * (pad 0).1 + w2 x * (pad 0).2))) h0 (fun m v hv => le_trans
        (Pr_mono fun x h => ⟨h.1, ?_⟩) (hs _ (m.1 - m0 - (pad 0).1) (m.2 - m2 - (pad 0).2)
        (sub_ne_zero.2 hv))) ⟨(m0 + (pad 0).1, m2 + (pad 0).2), fun x hx => ?_⟩ fun x => ?_
    · linear_combination h.2 + key x h.1
    · linear_combination -key x hx
    · convert ip_rounds h0 ok wa wb s w0 w2 hs hc l (fold1 wa x A) (fold1 wb x B) _ (Fin.tail pad) using 2
      · rfl
      simp [tfold_cons, rid]

lemma Pr_quad {a b c : K} (h : ¬ (a = 0 ∧ b = 0 ∧ c = 0)) :
    Pr (fun x => a + x * b + x ^ 2 * c = 0) ≤ 2 / q := by
  refine le_trans (Pr_mono fun x e => ?_) ((Pr_pow (w := 3) (c := ![a, b, c]) fun e =>
    h ⟨congrFun e 0, congrFun e 1, congrFun e 2⟩).trans (by norm_num))
  simpa [Fin.sum_univ_three] using e

variable {ε : ℚ} (hε : 2 / (Fintype.card K : ℚ) ≤ ε) {l : ℕ} (A : (Fin l → Bool) → V)
  (B : (Fin l → Bool) → W) (ρ : K)
include hε
/-- **halving rounds**, padded; x = 0 must be REJECTED by the verifier; rider factor 1 -/
theorem H_rounds (pad : Fin l → K × K) :
    Rd (iter ε (K × K) l fun _ x m v => 1 * v + (x⁻¹ * m.1 + x * m.2)) (fun xs => ∀ b, xs b ≠ 0)
      (∑ c, β (A c) (B c) + ρ) fun x => β (tfold tw x A) (tfold twi x B) +
        (ρ + ∑ b, ((x b)⁻¹ * (pad b).1 + x b * (pad b).2)) := by
  have := ip_rounds β (le_trans (by positivity) hε) (· ≠ 0) tw twi (fun _ => 1) (·⁻¹) id
    (fun e d0 d2 he => le_trans (Pr_mono fun x h => by
      have := mul_inv_cancel₀ h.1
      have h2 : 1 * e + (x⁻¹ * d0 + x * d2) = 0 := h.2
      linear_combination x * h2 - d0 * this)
      ((Pr_quad (a := d0) (b := e) (c := d2) fun h => he h.2.1).trans hε))
    (fun a b c d => ⟨b, c, fun x hx => by
      have := mul_inv_cancel₀ hx
      simp only [tw, twi, ite_true, Bool.false_eq_true, ite_false, id]
      linear_combination d * this⟩) l A B ρ pad
  simpa only [rid_one, id] using this

/-- **scaled halving**: v := c0 + x v + x² c2; the rider is scaled by Π x -/
theorem Hs_rounds :
    Rd (iter ε (K × K) l fun _ x m v => x * v + (1 * m.1 + x ^ 2 * m.2))
      (fun xs => ∀ b, (fun _ => True) (xs b))
      (∑ c, β (A c) (B c) + ρ) fun x => β (tfold tw x A) (tfold tws x B) + (∏ b, x b) * ρ := by
  have := ip_rounds β (le_trans (by positivity) hε) (fun _ => True) tw tws id (fun _ => 1) (· ^ 2)
    (fun e d0 d2 he => le_trans (Pr_mono fun x h => by
      have h2 : x * e + (1 * d0 + x ^ 2 * d2) = 0 := h.2
      linear_combination h2)
      ((Pr_quad (a := d0) (b := e) (c := d2) fun h => he h.2.1).trans hε))
    (fun a b c d => ⟨b, c, fun x _ => by
      simp only [tw, tws, ite_true, Bool.false_eq_true, ite_false, id]; ring⟩) l A B ρ 0
  simpa only [rid_zero, id] using this

/-- **quadratic rounds**: v := c0 + c1 x + c2 x², c1 := v - 2 c0 - c2; a rider is scaled by Π x -/
theorem quad_rounds :
    Rd (iter ε (K × K) l fun _ x m v => m.1 + (v - 2 * m.1 - m.2) * x + m.2 * x ^ 2)
      (fun xs => ∀ b, (fun _ => True) (xs b))
      (∑ c, β (A c) (B c) + ρ) fun x => β (tfold eqw x A) (tfold eqw x B) + (∏ b, x b) * ρ := by
  have := ip_rounds β (le_trans (by positivity) hε) (fun _ => True) eqw eqw id (fun x => 1 - 2 * x)
    (fun x => x ^ 2 - x)
    (fun e d0 d2 he => le_trans (Pr_mono fun x h => by
      have h2 : x * e + ((1 - 2 * x) * d0 + (x ^ 2 - x) * d2) = 0 := h.2
      linear_combination h2)
      ((Pr_quad (a := d0) (b := e - 2 * d0 - d2) (c := d2) fun h => he (by
        linear_combination h.2.1 + 2 * h.1 + h.2.2)).trans hε))
    (fun a b c d => ⟨a, a - b - c + d, fun x _ => by
      simp only [eqw, ite_true, Bool.false_eq_true, ite_false, id]; ring⟩) l A B ρ 0
  simp only [rid_zero, id] at this
  convert this using 2
  funext _ x m v
  ring

end IP

section Tail
variable {I : Type} [Fintype I] [DecidableEq I]
lemma Pr_aff {d : I → K} {c : K} (h : d ≠ 0 ∨ c ≠ 0) :
    Pr (fun r : I → K => ∑ i, r i * d i = c) ≤ 1 / q := by
  by_cases hd : d = 0
  · rw [Pr_false fun r e => (h.resolve_left (by simp [hd])) (by simpa [hd] using e.symm)]; positivity
  obtain ⟨a, ha⟩ := Function.ne_iff.1 hd
  rw [← Pr_equiv ((Equiv.prodComm _ _).trans (Equiv.piSplitAt a fun _ => K).symm)]
  refine (Pr_step (fun _ => False) _ (by positivity) fun g _ => Pr_one fun x y hx hy => ?_).trans
    (by rw [Pr_false (by simp), zero_add])
  have := sub_eq_zero.2 (hx.trans hy.symm)
  rw [← sum_sub_distrib, sum_eq_single a (fun b _ hb => by simp [hb]) (by simp)] at this
  refine mul_right_cancel₀ ha ?_
  simpa [sub_eq_zero] using this

/-- send A*, coin r, v += <r,A*> -/
def tail (ε : ℚ) (v : K) : Pt (((I → K) × (I → K)) × K) :=
  round ε (I → K) (I → K) inferInstance fun m r => ret ((m, r), v + ∑ i, r i * m i)

lemma tail_err {A B m : I → K} {ρ v : K} (hv : v ≠ ∑ i, A i * B i + ρ) :
    Pr (fun r : I → K => v + ∑ i, r i * m i - (∑ i, m i * B i + ∑ i, r i * A i + ρ) = 0) ≤ 1 / q := by
  refine le_trans (Pr_mono fun r e => ?_) (Pr_aff (d := m - A) (c := ∑ i, m i * B i + ρ - v) ?_)
  · simp only [Pi.sub_apply, mul_sub, sum_sub_distrib]; linear_combination e
  · refine or_iff_not_imp_left.2 fun h => ?_
    rw [sub_eq_zero.1 (not_not.1 h)]; exact sub_ne_zero.2 hv.symm

/-- **tail** -/
theorem tail_round {ε : ℚ} (hε : 1 / q ≤ ε) (A B : I → K) (ρ : K) :
    Rd (tail ε) (fun _ => True) (∑ i, A i * B i + ρ)
      fun o => ∑ i, o.1 i * B i + ∑ i, o.2 i * A i + ρ :=
  ⟨fun _ hv => .round _ (fun _ => (tail_err hv).trans hε) fun _ _ h => .ret fun _ e => h (sub_eq_zero.2 e),
    .round A fun r => .ret fun _ => by ring⟩

end Tail

section Frob
lemma _root_.RingAut.mul_apply' (f g : RingAut K) (a : K) : (f * g) a = f (g a) := rfl
variable (fr : RingAut K)
/-- co_0 = 1, co_(o+h) = co_o fr^-o(x_h); x 0 is the coin of the largest h -/
def co : (l : ℕ) → (Fin l → K) → ℕ → K
  | 0, _, _ => 1
  | l + 1, x, o => if o < 2 ^ l then co l (Fin.tail x) o
      else co l (Fin.tail x) (o - 2 ^ l) * (fr⁻¹ ^ (o - 2 ^ l)) (x 0)

lemma inv_pow_pow (o : ℕ) (a : K) : (fr⁻¹ ^ o) ((fr ^ o) a) = a := by
  rw [← RingAut.mul_apply', inv_pow, inv_mul_cancel]; rfl
lemma pow_inv_pow (o : ℕ) (a : K) : (fr ^ o) ((fr⁻¹ ^ o) a) = a := by
  rw [← RingAut.mul_apply', inv_pow, mul_inv_cancel]; rfl

/-- **the rounds S_h**, for any automorphism fr and h = 2^(l-1), .., 1; terms that are not folded pass with coefficient 1 -/
theorem frob_rounds {ε : ℚ} (hε : 1 / q ≤ ε) : ∀ l (Q : ℕ → K) (ρ : K),
    Rd (iter ε K l fun b x m v => v - (fr ^ 2 ^ (b.rev : ℕ)) m + x * m)
      (fun xs => ∀ b, (fun _ => True) (xs b)) (∑ o ∈ range (2 ^ l), Q o + ρ)
      fun x => ∑ o ∈ range (2 ^ l), co fr l x o * (fr⁻¹ ^ o) (Q o) + ρ
  | 0, _, _ => .nil (by simp [co]; rfl)
  | l + 1, Q, ρ => by
    set m0 := (fr⁻¹ ^ 2 ^ l) (∑ o ∈ range (2 ^ l), Q (2 ^ l + o)) with hm0
    have key : ∀ x, ∑ o ∈ range (2 ^ l), (Q o + x * (fr⁻¹ ^ 2 ^ l) (Q (2 ^ l + o))) =
        ∑ o ∈ range (2 ^ (l + 1)), Q o - (fr ^ 2 ^ l) m0 + x * m0 := fun x => by
      rw [sum_add_distrib, ← mul_sum, ← map_sum, hm0, pow_inv_pow, pow_succ, mul_two, sum_range_add]
      ring
    have r0 : ((0 : Fin (l + 1)).rev : ℕ) = l := by simp
    refine .cons (ok := fun _ => True) (fun x => ∑ o ∈ range (2 ^ l), (Q o + x * (fr⁻¹ ^ 2 ^ l) (Q (2 ^ l + o))) + ρ)
      (le_trans (by positivity) hε) (fun m v hv => le_trans (Pr_one fun x y hx hy => ?_) hε)
      ⟨m0, fun x _ => by simp only [key, r0]; ring⟩ fun x => ?_
    · have a := hx.2; have b := hy.2
      simp only [key, r0] at a b
      refine mul_right_cancel₀ (b := m - m0) (fun e => hv ?_) (by linear_combination a - b)
      rw [sub_eq_zero.1 e] at a
      linear_combination a
    · convert frob_rounds hε l _ ρ using 2 with xs
      · funext b; simp [Fin.tail, Fin.rev_succ]
      rw [pow_succ, mul_two, sum_range_add, ← sum_add_distrib]
      congr 1
      refine sum_congr rfl fun o ho => ?_
      rw [co, co, ite_eq_left (mem_range.1 ho), ite_eq_right (by omega), Nat.add_sub_cancel_left, add_comm (2 ^ l) o,
        pow_add, RingAut.mul_apply', map_add, map_mul]
      simp only [Fin.tail_cons, Fin.cons_zero]
      ring

lemma co_zero : ∀ l x, co fr l x 0 = 1
  | 0, _ => rfl
  | l + 1, x => by rw [co, ite_eq_left (by positivity), co_zero]
/-- Y_i weighs x_h -/
lemma co_pow : ∀ l x (b : Fin l), co fr l x (2 ^ (b.rev : ℕ)) = x b
  | l + 1, x, b => by
    refine Fin.cases ?_ (fun b => ?_) b
    · simp [co, co_zero]
    · rw [Fin.rev_succ, Fin.val_castSucc, co, ite_eq_left (Nat.pow_lt_pow_right (by norm_num) b.rev.2), co_pow]
      rfl

/-- coordinates ("bits") of ANY Om ∈ L in a basis e with trace-dual es -/
theorem bit_eq {F0 L I : Type} [Field F0] [Field L] [Finite L] [Algebra F0 L] [Fintype I] [DecidableEq I]
    (e : Module.Basis I F0 L) (es : I → L)
    (h : ∀ c c', Algebra.trace F0 L (es c * e c') = if c = c' then 1 else 0) (Om : L) (c : I) :
    algebraMap F0 L (e.repr Om c) =
      ∑ o ∈ range (Module.finrank F0 L), es c ^ Nat.card F0 ^ o * Om ^ Nat.card F0 ^ o := by
  have : e.repr Om c = Algebra.trace F0 L (es c * Om) := by
    conv_rhs => rw [← e.sum_repr Om]
    simp only [mul_sum, mul_smul_comm, map_sum, map_smul, h]
    simp
  rw [this, FiniteField.algebraMap_trace_eq_sum_pow]
  simp only [mul_pow]

lemma frob_pow (p : ℕ) [ExpChar K p] [PerfectRing K p] (o : ℕ) (a : K) :
    ((frobeniusEquiv K p : RingAut K) ^ o) a = a ^ p ^ o := by
  induction o with
  | zero => simp
  | succ o ih => rw [pow_succ', RingAut.mul_apply', ih, pow_succ, pow_mul]; rfl
end Frob

/-- sequential composition of reductions -/
theorem Rd.seq {O O' : Type} {t : K → Pt (O × K)} {t' : O → K → Pt (O' × K)} {ok : O → Prop}
    {ok' : O → O' → Prop} {tv : K} {t1 : O → K} {t2 : O → O' → K}
    (h : Rd t ok tv t1) (h' : ∀ o, Rd (t' o) (ok' o) (t1 o) (t2 o))
    (a : ∀ o v, Holds (fun _ => True) (t' o v)) (b : ∀ o v, Wins (fun _ => True) (t' o v)) :
    Rd (fun v => (t v).bind fun o => (t' o.1 o.2).bind fun o' => ret ((o.1, o'.1), o'.2))
      (fun o => ok o.1 ∧ ok' o.1 o.2) tv fun o => t2 o.1 o.2 := by
  refine ⟨fun v hv => (h.sound v hv).bind fun o ho => ?_, h.compl.bind fun o ho => ?_⟩ <;>
    by_cases k : ok o.1
  · exact ((h' _).sound _ (ho k)).bind fun _ e => .ret fun z => e z.2
  · exact (a _ _).bind fun _ _ => .ret fun z => absurd z.1 k
  · rw [ho k]; exact (h' _).compl.bind fun _ e => .ret fun z => e z.2
  · exact (b _ _).bind fun _ _ => .ret fun z => absurd z.1 k
end SampledLists
#print axioms SampledLists.Pr_tfold
#print axioms SampledLists.Pr_powers
#print axioms SampledLists.poly_round
#print axioms SampledLists.eq_rounds
#print axioms SampledLists.H_rounds
#print axioms SampledLists.Hs_rounds
#print axioms SampledLists.quad_rounds
#print axioms SampledLists.tail_round
#print axioms SampledLists.frob_rounds
#print axioms SampledLists.co_pow
#print axioms SampledLists.bit_eq
#print axioms SampledLists.frob_pow
#print axioms SampledLists.Rd.seq
