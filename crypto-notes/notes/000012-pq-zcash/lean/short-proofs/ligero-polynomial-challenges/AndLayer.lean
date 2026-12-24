import FrobeniusHalving
import Mathlib.Tactic

/-! One AND-layer (automorphism rounds, product rounds, final merge) and depth-j layered circuits
(arity 2). The verifier is an interaction tree built WITHOUT the witness. -/
namespace LayeredSumcheck.AndLayerRounds
open Finset LayeredSumcheck.FrobeniusHalving
open scoped Classical
set_option linter.deprecated false
set_option linter.unusedSectionVars false

/-- Public-coin interaction tree: prover sends a field elements, verifier b uniform ones. -/
inductive Proto (F S : Type) : Type
  | done : S → Proto F S
  | round (a b : ℕ) (k : (Fin a → F) → (Fin b → F) → Proto F S) : Proto F S

section Games
variable {F S S' : Type} [Fintype F] [Nonempty F]

def Proto.bind : Proto F S → (S → Proto F S') → Proto F S'
  | .done s, f => f s
  | .round a b k, f => .round a b fun m c => (k m c).bind f

/-- Adaptive deterministic prover strategies. -/
def Strat : Proto F S → Type
  | .done _ => Unit
  | .round a _ k => Σ m : Fin a → F, ∀ c, Strat (k m c)

/-- Probability (uniform challenges) that the output satisfies ok. -/
noncomputable def prob (ok : S → Prop) : (p : Proto F S) → Strat p → ℚ
  | .done s, _ => if ok s then 1 else 0
  | .round _ b k, P => (∑ c, prob ok (k P.1 c) (P.2 c)) / Fintype.card (Fin b → F)

/-- Round-by-round doom: every round errs with probability at most d/|F|, d ≤ 2; the index is
the sum of the d. -/
inductive Doomed (ok : S → Prop) : Proto F S → ℕ → Prop
  | done {s} : ¬ ok s → Doomed ok (.done s) 0
  | round {a b k} (d n : ℕ) (hd : d ≤ 2) (bad : (Fin a → F) → (Fin b → F) → Prop)
      (hB : ∀ m, (univ.filter (bad m)).card * Fintype.card F ≤ d * Fintype.card (Fin b → F))
      (h : ∀ m c, ¬ bad m c → Doomed ok (k m c) n) : Doomed ok (.round a b k) (d + n)

/-- Perfect completeness. -/
inductive Wins (ok : S → Prop) : Proto F S → Prop
  | done {s} : ok s → Wins ok (.done s)
  | round {a b k} (m) (h : ∀ c, Wins ok (k m c)) : Wins ok (.round a b k)

/-- On every path the prover sends exactly n field elements. -/
inductive Sent : Proto F S → ℕ → Prop
  | done {s} : Sent (.done s) 0
  | round {a b k} (n) (h : ∀ m c, Sent (k m c) n) : Sent (.round a b k) (a + n)

theorem prob_le_one (ok : S → Prop) (p : Proto F S) : ∀ P, prob ok p P ≤ 1 := by
  induction p with
  | done s => intro P; unfold prob; split_ifs <;> norm_num
  | round a b k ih =>
    intro P
    unfold prob
    refine div_le_one_of_le₀ ((sum_le_sum fun c _ => ih _ c _).trans ?_) (by positivity)
    simp

theorem Doomed.prob_le {ok : S → Prop} {p : Proto F S} {n : ℕ} (h : Doomed ok p n) :
    ∀ P, prob ok p P ≤ n / Fintype.card F := by
  have hF : (0 : ℚ) < Fintype.card F := by exact_mod_cast Fintype.card_pos
  induction h with
  | done hs => intro P; simp [prob, hs]
  | @round a b k d n _ bad hB _ ih =>
    intro P
    have hC : (0 : ℚ) < Fintype.card (Fin b → F) := by exact_mod_cast Fintype.card_pos
    unfold prob
    have e : ∑ c, prob ok (k P.1 c) (P.2 c) ≤
        ∑ c, ((if bad P.1 c then 1 else 0) + (n : ℚ) / Fintype.card F) :=
      sum_le_sum fun c _ => by
        split_ifs with hc
        · exact (prob_le_one _ _ _).trans (le_add_of_nonneg_right (by positivity))
        · rw [zero_add]; exact ih _ c hc _
    rw [sum_add_distrib, sum_boole, sum_const, card_univ, nsmul_eq_mul] at e
    have hb : ((univ.filter (bad P.1)).card : ℚ) ≤ d * Fintype.card (Fin b → F) / Fintype.card F := by
      rw [le_div_iff₀ hF]; exact_mod_cast hB P.1
    rw [div_le_iff₀ hC]
    refine e.trans ((add_le_add hb le_rfl).trans (le_of_eq ?_))
    push_cast; ring

theorem Wins.prob_eq {ok : S → Prop} {p : Proto F S} (h : Wins ok p) : ∃ P, prob ok p P = 1 := by
  induction h with
  | done hs => exact ⟨(), by simp [prob, hs]⟩
  | @round a b k m _ ih =>
    choose Q hQ using ih
    refine ⟨⟨m, Q⟩, ?_⟩
    have hC : (0 : ℚ) < Fintype.card (Fin b → F) := by exact_mod_cast Fintype.card_pos
    show (∑ c, prob ok (k m c) (Q c)) / (Fintype.card (Fin b → F) : ℚ) = 1
    simp only [hQ, sum_const, card_univ, nsmul_eq_mul, mul_one]
    exact div_self hC.ne'

theorem Doomed.bind {ok : S → Prop} {ok' : S' → Prop} {p : Proto F S} {n n' : ℕ}
    {f : S → Proto F S'} (h : Doomed ok p n) (hf : ∀ s, ¬ ok s → Doomed ok' (f s) n') :
    Doomed ok' (p.bind f) (n + n') := by
  induction h with
  | done hs => rw [zero_add]; exact hf _ hs
  | round d n hd bad hB _ ih => rw [add_assoc]; exact .round d _ hd bad hB ih

theorem Wins.bind {ok : S → Prop} {ok' : S' → Prop} {p : Proto F S}
    {f : S → Proto F S'} (h : Wins ok p) (hf : ∀ s, ok s → Wins ok' (f s)) :
    Wins ok' (p.bind f) := by
  induction h with
  | done hs => exact hf _ hs
  | round m _ ih => exact .round m ih

theorem Sent.bind {p : Proto F S} {n n' : ℕ}
    {f : S → Proto F S'} (h : Sent p n) (hf : ∀ s, Sent (f s) n') :
    Sent (p.bind f) (n + n') := by
  induction h with
  | done => rw [zero_add]; exact hf _
  | round n _ ih => rw [add_assoc]; exact .round _ ih

theorem card_one (q : F → Prop) (d : ℕ) (h : (univ.filter q).card ≤ d) :
    (univ.filter fun c : Fin 1 → F => q (c 0)).card * Fintype.card F
      ≤ d * Fintype.card (Fin 1 → F) := by
  have : (univ.filter fun c : Fin 1 → F => q (c 0)).card ≤ (univ.filter q).card :=
    card_le_card_of_injOn (fun c => c 0) (fun c hc => by simpa using hc)
      (fun c _ c' _ e => funext fun i => by rw [Subsingleton.elim i 0]; exact e)
  simpa using Nat.mul_le_mul_right _ (this.trans h)
end Games

variable {K F : Type} [Field K] [Fintype K] [Field F] [Fintype F] [Algebra K F]
variable {V V' : Type} [AddCommGroup V] [Module K V] [AddCommGroup V'] [Module K V']

/-- A linear claim ⟨A,w⟩ = v: A is an F-valued K-linear functional (a vector in F^W). -/
structure Claim (K F V : Type) [Field K] [Field F] [Algebra K F] [AddCommGroup V]
    [Module K V] where
  A : V →ₗ[K] F
  v : F

def Claim.ok (w : V) (c : Claim K F V) : Prop := c.A w = c.v

theorem up_apply (n : ℕ) (Y : ℕ → V →ₗ[K] F) (u : ℕ) (w : V) :
    up n Y u w = up n (fun u => Y u w) u := by
  unfold up; split_ifs <;> rfl

/-- Product-round verifier: m product rounds (2 elements each), then the remaining Y are sent. -/
noncomputable def gP : (m n : ℕ) → (Y U : ℕ → V →ₗ[K] F) → (V →ₗ[K] F) → F →
    Proto F (Claim K F V)
  | 0, n, Y, U, lin, v => .round n n fun Ys c =>
      .done ⟨(∑ u, Ys u • U u + lin) + ∑ u, c u • Y u, v + ∑ u, c u * Ys u⟩
  | m+1, n, Y, U, lin, v => .round 2 1 fun e r =>
      gP m ((n+1)/2) (fun u => Y u + r 0 • up n Y u) (fun u => r 0 • U u + up n U u)
        (r 0 • lin) (e 0 + r 0 * v + r 0 ^ 2 * e 1)

/-- number of products left after m halvings -/
def rem : ℕ → ℕ → ℕ
  | 0, n => n
  | m+1, n => rem m ((n+1)/2)

theorem rem_le : ∀ (m n t : ℕ), n ≤ t * 2 ^ m → rem m n ≤ t
  | 0, n, t, h => by simpa [rem] using h
  | m+1, n, t, h => rem_le m _ t (by rw [pow_succ, ← mul_assoc] at h; omega)

theorem gP_sent : ∀ (m n : ℕ) (Y U : ℕ → V →ₗ[K] F) (lin : V →ₗ[K] F) (v : F),
    Sent (gP m n Y U lin v) (2 * m + rem m n)
  | 0, n, Y, U, lin, v => by
    rw [show 2 * 0 + rem 0 n = n + 0 by simp [rem]]; exact .round 0 fun _ _ => .done
  | m+1, n, Y, U, lin, v => by
    rw [show 2 * (m+1) + rem (m+1) n = 2 + (2 * m + rem m ((n+1)/2)) by rw [rem]; ring]
    exact .round _ fun _ _ => gP_sent m _ _ _ _ _

theorem gP_doomed (w : V) : ∀ (m n : ℕ) (Y U : ℕ → V →ₗ[K] F) (lin : V →ₗ[K] F) (v : F),
    ∑ u ∈ range n, Y u w * U u w + lin w ≠ v →
    Doomed (Claim.ok w) (gP m n Y U lin v) (2 * m + 1)
  | 0, n, Y, U, lin, v, h => by
    rw [sum_range] at h
    refine Doomed.round 1 0 (by omega) (fun Ys c => (∑ u : Fin n, Ys u * U u w + lin w)
      + ∑ u : Fin n, c u * Y u w = v + ∑ u, c u * Ys u) (fun Ys => ?_) fun Ys c hc => .done ?_
    · have := halving_final_merge (fun u : Fin n => Y u w) (fun u => U u w) Ys (lin w) v h
      simp only [Nat.card_eq_fintype_card, Fintype.card_subtype] at this
      rw [one_mul]; convert this
    · simpa [Claim.ok] using hc
  | m+1, n, Y, U, lin, v, h => by
    rw [show 2 * (m+1) + 1 = 2 + (2 * m + 1) by ring]
    refine Doomed.round 2 _ le_rfl (fun e r =>
      (Gstep ⟨n, fun u => Y u w, fun u => U u w, lin w, v⟩ (e 0, e 1) (r 0)).ok)
      (fun e => card_one _ _ (Gstep_sound ⟨n, fun u => Y u w, fun u => U u w, lin w, v⟩ (e 0, e 1) h))
      fun e r hc => gP_doomed w m _ _ _ _ _ ?_
    simpa [GState.ok, Gstep, up_apply] using hc

theorem gP_wins (w : V) : ∀ (m n : ℕ) (Y U : ℕ → V →ₗ[K] F) (lin : V →ₗ[K] F) (v : F),
    ∑ u ∈ range n, Y u w * U u w + lin w = v → Wins (Claim.ok w) (gP m n Y U lin v)
  | 0, n, Y, U, lin, v, h => by
    rw [sum_range] at h
    exact .round (fun u => Y u w) fun c => .done (by simpa [Claim.ok] using h)
  | m+1, n, Y, U, lin, v, h => by
    refine .round ![∑ u : Fin ((n+1)/2), Y u w * up n U u w,
      ∑ u : Fin ((n+1)/2), up n Y u w * U u w] fun r => gP_wins w m _ _ _ _ _ ?_
    have := halving_identity (ι := Fin ((n+1)/2)) (fun u => Y u w) (fun u => up n Y u w)
      (fun u => U u w) (fun u => up n U u w) (lin w) (r 0)
    have e : ∑ u : Fin ((n+1)/2), Y u w * U u w + ∑ u : Fin ((n+1)/2), up n Y u w * up n U u w
        + lin w = v := by
      rw [← h, sum_split n, sum_range, sum_range]
      congr 2
      refine sum_congr rfl fun u _ => ?_
      unfold up
      split_ifs <;> simp
    rw [e] at this
    rw [sum_range]
    simpa using this

/-- z_t(w) = Σ_u Y_u(w) B_{t,u}(w) + lin_t(w) -/
def zv (n : ℕ) (Y : ℕ → V →ₗ[K] F) (B : ℕ → ℕ → V →ₗ[K] F) (lin : ℕ → V →ₗ[K] F) (w : V)
    (t : ℕ) : F := ∑ u ∈ range n, Y u w * B t u w + lin t w

/-- Automorphism-round verifier (m rounds, one element each), followed by the product-round verifier. -/
noncomputable def fP (σ : F ≃ₐ[K] F) (m2 n : ℕ) (Y : ℕ → V →ₗ[K] F) :
    (m T : ℕ) → (ℕ → ℕ → V →ₗ[K] F) → (ℕ → V →ₗ[K] F) → F → Proto F (Claim K F V)
  | 0, _, B, lin, v => gP m2 n Y (B 0) (lin 0) v
  | m+1, T, B, lin, v => .round 1 1 fun e ρ =>
      fP σ m2 n Y m ((T+1)/2) (fun t => B t + (σ ^ t).symm (ρ 0) • up T B t)
        (fun t => lin t + (σ ^ t).symm (ρ 0) • up T lin t)
        ((v - e 0) + ρ 0 * (σ ^ ((T+1)/2)).symm (e 0))

theorem zv_step (n T : ℕ) (Y : ℕ → V →ₗ[K] F) (B : ℕ → ℕ → V →ₗ[K] F) (lin : ℕ → V →ₗ[K] F)
    (w : V) (c : ℕ → F) :
    zv n Y (fun t => B t + c t • up T B t) (fun t => lin t + c t • up T lin t) w
      = fun t => zv n Y B lin w t + c t * up T (zv n Y B lin w) t := by
  funext t
  unfold zv up
  split_ifs with h
  · simp only [if_pos h, Pi.add_apply, Pi.smul_apply, LinearMap.add_apply, LinearMap.smul_apply,
      smul_eq_mul, mul_add, sum_add_distrib, mul_sum, mul_left_comm (c t)]
    ring
  · simp [h]

theorem fP_sent (σ : F ≃ₐ[K] F) (m2 n : ℕ) (Y : ℕ → V →ₗ[K] F) : ∀ m T B lin v,
    Sent (fP σ m2 n Y m T B lin v) (m + (2 * m2 + rem m2 n))
  | 0, _, _, _, _ => by rw [zero_add]; exact gP_sent ..
  | m+1, _, _, _, _ => by
    rw [show m + 1 + (2 * m2 + rem m2 n) = 1 + (m + (2 * m2 + rem m2 n)) by ring]
    exact .round _ fun _ _ => fP_sent σ m2 n Y m _ _ _ _

theorem fP_doomed (σ : F ≃ₐ[K] F) (m2 n : ℕ) (Y : ℕ → V →ₗ[K] F) (w : V) : ∀ m T B lin v,
    1 ≤ T → T ≤ 2 ^ m → ¬ FState.ok σ ⟨T, zv n Y B lin w, v⟩ →
    Doomed (Claim.ok w) (fP σ m2 n Y m T B lin v) (m + (2 * m2 + 1))
  | 0, T, B, lin, v, h1, h2, h => by
    obtain rfl : T = 1 := by simp at h2; omega
    rw [zero_add]
    exact gP_doomed w _ _ _ _ _ _ (by simpa [FState.ok, zv] using h)
  | m+1, T, B, lin, v, h1, h2, h => by
    rw [show m + 1 + (2 * m2 + 1) = 1 + (m + (2 * m2 + 1)) by ring]
    rw [pow_succ] at h2
    refine Doomed.round 1 _ (by omega) (fun e ρ => (Fstep σ ⟨T, zv n Y B lin w, v⟩ (e 0) (ρ 0)).ok σ)
      (fun e => card_one _ _ (Fstep_sound σ _ _ h)) fun e ρ hc =>
      fP_doomed σ m2 n Y w m _ _ _ _ (by omega) (by omega) ?_
    rw [zv_step n T Y B lin w fun t => (σ ^ t).symm (ρ 0)]; exact hc

theorem fP_wins (σ : F ≃ₐ[K] F) (m2 n : ℕ) (Y : ℕ → V →ₗ[K] F) (w : V) : ∀ m T B lin v,
    1 ≤ T → T ≤ 2 ^ m → FState.ok σ ⟨T, zv n Y B lin w, v⟩ →
    Wins (Claim.ok w) (fP σ m2 n Y m T B lin v)
  | 0, T, B, lin, v, h1, h2, h => by
    obtain rfl : T = 1 := by simp at h2; omega
    exact gP_wins w _ _ _ _ _ _ (by simpa [FState.ok, zv] using h)
  | m+1, T, B, lin, v, h1, h2, h => by
    rw [pow_succ] at h2
    refine .round (fun _ => ∑ t ∈ Ico ((T+1)/2) T, (σ ^ t) (zv n Y B lin w t)) fun ρ =>
      fP_wins σ m2 n Y w m _ _ _ _ (by omega) (by omega) ?_
    rw [zv_step n T Y B lin w fun t => (σ ^ t).symm (ρ 0)]
    exact Fstep_complete σ _ (ρ 0) h

/-- An AND-layer: n words of |I| = [F:K] left operands; m2 = number of product rounds used. -/
structure Layer (K I V V' : Type) [Field K] [AddCommGroup V] [Module K V] [AddCommGroup V']
    [Module K V'] where
  n : ℕ
  m2 : ℕ
  lin : V →ₗ[K] V'
  left : ℕ → I → V →ₗ[K] K
  right : ℕ → I → V →ₗ[K] V'

variable {I : Type} [Fintype I]

/-- out_o = lin_o(w) + Σ_{u,i} left_{u,i}(w) · right_{o,u,i}(w) -/
def Layer.eval (l : Layer K I V V') (w : V) : V' :=
  l.lin w + ∑ u ∈ range l.n, ∑ i, l.left u i w • l.right u i w

/-- The verifier of one layer: input claim on out(w), output claim on w. No w argument. -/
noncomputable def layerP (b : Module.Basis I K F) (m1 : ℕ) (l : Layer K I V V')
    (c : Claim K F V') : Proto F (Claim K F V) :=
  fP (frob K F) l.m2 l.n (fun u => ∑ j, (l.left u j).smulRight (b j)) m1 (Module.finrank K F)
    (fun t u => ∑ i, b.traceDual i • ((frob K F ^ t).symm.toLinearMap ∘ₗ c.A ∘ₗ l.right u i))
    (fun t => if t = 0 then c.A ∘ₗ l.lin else 0) c.v

theorem start_iff (b : Module.Basis I K F) (l : Layer K I V V') (c : Claim K F V') (w : V) :
    FState.ok (frob K F) ⟨Module.finrank K F, zv l.n (fun u => ∑ j, (l.left u j).smulRight (b j))
      (fun t u => ∑ i, b.traceDual i • ((frob K F ^ t).symm.toLinearMap ∘ₗ c.A ∘ₗ l.right u i))
      (fun t => if t = 0 then c.A ∘ₗ l.lin else 0) w, c.v⟩ ↔ c.ok (l.eval w) := by
  have := claim_eq (N := Fin l.n) (W := Unit) b (fun u i => l.left u i w)
    (fun u i _ => c.A (l.right u i w)) (fun _ => c.A (l.lin w)) (fun _ => 1)
  unfold FState.ok Claim.ok
  apply Eq.congr_left
  refine Eq.trans (sum_congr rfl fun t _ => congrArg _ ?_) (this.trans ?_)
  · simp only [zv, zz, ip, sum_range]
    split_ifs <;> simp
  · simp [ip, Layer.eval, sum_range, add_comm]

theorem layer_doomed (b : Module.Basis I K F) (m1 : ℕ) (hm : Module.finrank K F ≤ 2 ^ m1)
    (l : Layer K I V V') (c : Claim K F V') (w : V) (h : ¬ c.ok (l.eval w)) :
    Doomed (Claim.ok w) (layerP b m1 l c) (m1 + (2 * l.m2 + 1)) :=
  fP_doomed _ _ _ _ w _ _ _ _ _ Module.finrank_pos hm (by rwa [start_iff])

theorem layer_wins (b : Module.Basis I K F) (m1 : ℕ) (hm : Module.finrank K F ≤ 2 ^ m1)
    (l : Layer K I V V') (c : Claim K F V') (w : V) (h : c.ok (l.eval w)) :
    Wins (Claim.ok w) (layerP b m1 l c) :=
  fP_wins _ _ _ _ w _ _ _ _ _ Module.finrank_pos hm (by rwa [start_iff])

/-- One layer, soundness against every adaptive prover. -/
theorem layer_sound (b : Module.Basis I K F) (m1 : ℕ) (hm : Module.finrank K F ≤ 2 ^ m1)
    (l : Layer K I V V') (c : Claim K F V') (w : V) (h : c.A (l.eval w) ≠ c.v)
    (P : Strat (layerP b m1 l c)) :
    prob (fun c' => c'.A w = c'.v) (layerP b m1 l c) P
      ≤ (m1 + 2 * l.m2 + 1) / Fintype.card F := by
  have := (layer_doomed b m1 hm l c w h).prob_le P
  push_cast at this
  rwa [← add_assoc] at this

theorem layer_complete (b : Module.Basis I K F) (m1 : ℕ) (hm : Module.finrank K F ≤ 2 ^ m1)
    (l : Layer K I V V') (c : Claim K F V') (w : V) (h : c.A (l.eval w) = c.v) :
    ∃ P, prob (fun c' => c'.A w = c'.v) (layerP b m1 l c) P = 1 :=
  (layer_wins b m1 hm l c w h).prob_eq

theorem layer_sent (b : Module.Basis I K F) (m1 : ℕ) (l : Layer K I V V') (c : Claim K F V') :
    Sent (layerP b m1 l c) (m1 + (2 * l.m2 + rem l.m2 l.n)) := fP_sent ..

/-- Layered circuits from a input wires, arbitrary widths. -/
inductive Circ (K I : Type) [Field K] (a : ℕ) : ℕ → Type
  | nil : Circ K I a a
  | snoc {p q : ℕ} : Circ K I a p → Layer K I (Fin p → K) (Fin q → K) → Circ K I a q

variable {a : ℕ}

def Circ.eval (w : Fin a → K) : {q : ℕ} → Circ K I a q → Fin q → K
  | _, .nil => w
  | _, .snoc C l => l.eval (C.eval w)

/-- Σ over layers of f(n, m2) -/
def Circ.total (f : ℕ → ℕ → ℕ) : {q : ℕ} → Circ K I a q → ℕ
  | _, .nil => 0
  | _, .snoc C l => f l.n l.m2 + C.total f

noncomputable def circP (b : Module.Basis I K F) (m1 : ℕ) : {q : ℕ} → Circ K I a q →
    Claim K F (Fin q → K) → Proto F (Claim K F (Fin a → K))
  | _, .nil, c => .done c
  | _, .snoc C l, c => (layerP b m1 l c).bind (circP b m1 C)

theorem circ_doomed (b : Module.Basis I K F) (m1 : ℕ) (hm : Module.finrank K F ≤ 2 ^ m1)
    (w : Fin a → K) {q : ℕ} (C : Circ K I a q) : ∀ c, ¬ c.ok (C.eval w) →
    Doomed (Claim.ok w) (circP b m1 C c) (C.total fun _ m2 => m1 + (2 * m2 + 1)) := by
  induction C with
  | nil => exact fun c h => .done h
  | snoc C l ih => exact fun c h => (layer_doomed b m1 hm l c _ h).bind ih

theorem circ_wins (b : Module.Basis I K F) (m1 : ℕ) (hm : Module.finrank K F ≤ 2 ^ m1)
    (w : Fin a → K) {q : ℕ} (C : Circ K I a q) : ∀ c, c.ok (C.eval w) →
    Wins (Claim.ok w) (circP b m1 C c) := by
  induction C with
  | nil => exact fun c h => .done h
  | snoc C l ih => exact fun c h => (layer_wins b m1 hm l c _ h).bind ih

theorem circ_sent (b : Module.Basis I K F) (m1 : ℕ) {q : ℕ} (C : Circ K I a q) : ∀ c,
    Sent (circP b m1 C c) (C.total fun n m2 => m1 + (2 * m2 + rem m2 n)) := by
  induction C with
  | nil => exact fun c => .done
  | snoc C l ih => exact fun c => (layer_sent b m1 l c).bind ih

/-- Random F-combination of the affine K-system Λ_e(C(w)) = d_e, then all layers. -/
noncomputable def gkrP (b : Module.Basis I K F) (m1 : ℕ) {q E : ℕ} (C : Circ K I a q)
    (Λ : Fin E → (Fin q → K) →ₗ[K] K) (d : Fin E → K) : Proto F (Claim K F (Fin a → K)) :=
  .round 0 E fun _ β => circP b m1 C ⟨∑ e, (Λ e).smulRight (β e), ∑ e, d e • β e⟩

theorem gkr_doomed (b : Module.Basis I K F) (m1 : ℕ) (hm : Module.finrank K F ≤ 2 ^ m1)
    {q E : ℕ} (C : Circ K I a q) (Λ : Fin E → (Fin q → K) →ₗ[K] K) (d : Fin E → K)
    (w : Fin a → K) (h : ∃ e, Λ e (C.eval w) ≠ d e) :
    Doomed (Claim.ok w) (gkrP b m1 C Λ d) (1 + C.total fun _ m2 => m1 + (2 * m2 + 1)) := by
  refine Doomed.round 1 _ (by omega)
    (fun _ β => ∑ e, β e * algebraMap K F (Λ e (C.eval w) - d e) = 0) (fun _ => ?_)
    fun _ β hβ => circ_doomed b m1 hm w C _ fun hc => hβ ?_
  · obtain ⟨e, he⟩ := h
    have := merge (fun e => algebraMap K F (Λ e (C.eval w) - d e)) (fun h0 => he (by
      simpa [sub_eq_zero] using congrFun h0 e)) 0
    simp only [Nat.card_eq_fintype_card, Fintype.card_subtype] at this
    rw [one_mul]; convert this.le
  · simp only [Claim.ok, LinearMap.sum_apply, LinearMap.smulRight_apply, Algebra.smul_def] at hc
    simp only [map_sub, sub_mul, sum_sub_distrib, mul_comm (β _), hc, sub_self]

/-- Whole circuit: error (1 + Σ_layers (m1 + 2 m2 + 1))/|F| against every adaptive prover. -/
theorem gkr_sound (b : Module.Basis I K F) (m1 : ℕ) (hm : Module.finrank K F ≤ 2 ^ m1)
    {q E : ℕ} (C : Circ K I a q) (Λ : Fin E → (Fin q → K) →ₗ[K] K) (d : Fin E → K)
    (w : Fin a → K) (h : ∃ e, Λ e (C.eval w) ≠ d e) (P : Strat (gkrP b m1 C Λ d)) :
    prob (fun c' => c'.A w = c'.v) (gkrP b m1 C Λ d) P
      ≤ ((1 + C.total fun _ m2 => m1 + (2 * m2 + 1) : ℕ) : ℚ) / Fintype.card F :=
  (gkr_doomed b m1 hm C Λ d w h).prob_le P

theorem gkr_complete (b : Module.Basis I K F) (m1 : ℕ) (hm : Module.finrank K F ≤ 2 ^ m1)
    {q E : ℕ} (C : Circ K I a q) (Λ : Fin E → (Fin q → K) →ₗ[K] K) (d : Fin E → K)
    (w : Fin a → K) (h : ∀ e, Λ e (C.eval w) = d e) :
    ∃ P, prob (fun c' => c'.A w = c'.v) (gkrP b m1 C Λ d) P = 1 :=
  Wins.prob_eq (ok := Claim.ok w) (.round 0 fun β => circ_wins b m1 hm w C _ (by
    simp [Claim.ok, h]))

theorem gkr_sent (b : Module.Basis I K F) (m1 : ℕ) {q E : ℕ} (C : Circ K I a q)
    (Λ : Fin E → (Fin q → K) →ₗ[K] K) (d : Fin E → K) :
    Sent (gkrP b m1 C Λ d) (0 + C.total fun n m2 => m1 + (2 * m2 + rem m2 n)) :=
  .round _ fun _ _ => circ_sent b m1 C _

/-- every claim on K^a is ⟨A,w⟩ for a vector A in F^a -/
theorem claim_vec (c : Claim K F (Fin a → K)) (w : Fin a → K) :
    c.A w = ip (fun x => c.A (Pi.single x 1)) w := by
  rw [LinearMap.pi_apply_eq_sum_univ, ip]
  refine sum_congr rfl fun x _ => ?_
  congr 2; funext j; simp [Pi.single_apply, eq_comm]

end LayeredSumcheck.AndLayerRounds
#print axioms LayeredSumcheck.AndLayerRounds.layer_doomed
#print axioms LayeredSumcheck.AndLayerRounds.layer_sound
#print axioms LayeredSumcheck.AndLayerRounds.layer_complete
#print axioms LayeredSumcheck.AndLayerRounds.layer_sent
#print axioms LayeredSumcheck.AndLayerRounds.gkr_doomed
#print axioms LayeredSumcheck.AndLayerRounds.gkr_sound
#print axioms LayeredSumcheck.AndLayerRounds.gkr_complete
#print axioms LayeredSumcheck.AndLayerRounds.gkr_sent
#print axioms LayeredSumcheck.AndLayerRounds.rem_le
#print axioms LayeredSumcheck.AndLayerRounds.claim_vec
