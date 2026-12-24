import Reproof.TreeSaltSteps
import Reproof.DrawReplacement
/-! tree_replace_bound composed with the compiler. -/
open Finset Classical
noncomputable section
namespace Reproofs
open Law
attribute [local irreducible] Law.E Law.bind Law.map Law.pi Law.unif Law.ret
variable {X W Ω Msg C A P B L V Z : Type} {Nd : ℕ → Type} [AddCommGroup L] (G : Forest Nd B L V Z)
  (lf : Nd 0 → V → Z)

theorem dg_up (s) : ∀ i n, ({G with leaf := lf}).dg s i n = G.up (fun n => lf n (s n)) i n
  | 0, _ => rfl
  | i + 1, n => by simp only [Forest.dg, Forest.up, dg_up s i]
theorem path_leaf (J) : ∀ i n, ({G with leaf := lf}).Path J i n ↔ G.Path J i n
  | 0, _ => Iff.rfl
  | i + 1, n => by simp only [Forest.Path, path_leaf J i]
theorem expand_leaf : ∀ i σ lab, ({G with leaf := lf}).expand i σ lab = G.expand i σ lab
  | 0, _, _ => rfl
  | i + 1, _, _ => by simp only [Forest.expand, expand_leaf i]
theorem seed_leaf [Finite B] [Finite L] : ∀ i, ({G with leaf := lf}).seed i = G.seed i
  | 0 => rfl
  | i + 1 => by simp only [Forest.seed, seed_leaf i]
theorem gen_leaf [Finite B] [Finite L] : ({G with leaf := lf}).gen = G.gen := by
  simp only [Forest.gen, seed_leaf, expand_leaf]

variable [AddCommGroup A] [AddCommGroup V] [Fintype (Nd 0)] {I : IOP X W Ω Msg C (Nd 0) A}
  {K : Compiler X Msg C (Nd 0) A V Z P} {t : ℕ} {G}

theorem OnTree.factor (h : OnTree I K G t) (x w T r k) : ∃ (lf : Nd 0 → V → Z)
    (Jf : Z → Finset (Nd 0)) (res : _ → Option P), (∀ d, (Jf d).card ≤ t) ∧ ∀ s,
    K.result x (record I K x T (exec I K x w T r k s I.n)) = res (({G with leaf := lf}).seen Jf s) := by
  obtain ⟨H', hH⟩ := h.H
  obtain ⟨Out', hO⟩ := h.Out
  let lf : Nd 0 → V → Z := fun j v => K.h x j (I.leaf x w r [] j + k 0 + T v, v)
  let tr : Z → ℕ → List A × List Msg × List C := fun d i => Nat.rec ([], [], []) (fun i p =>
    (k i :: p.1, I.msg x w r p.2.2 :: p.2.1,
      H' x T (k i :: p.1) (I.msg x w r p.2.2 :: p.2.1) d :: p.2.2)) i
  have e : ∀ s i, exec I K x w T r k s (i + 1) = (fun p : List A × List Msg × List C =>
      ⟨p.1, p.2.1, p.2.2, fun j => some (lf j (s j), s j)⟩)
      (tr (G.root (G.up (fun j => lf j (s j)) G.i₀)) (i + 1)) := by
    intro s i
    induction i with
    | zero => simp only [exec, h.one.2, ite_true, tr]; congr 2; exact hH _ _ _ _ _ _
    | succ i ih =>
      rw [exec, ih]
      simp only [h.one.2, (Nat.succ_ne_zero i).symm, ite_false]
      congr 2; exact hH _ _ _ _ _ _
  obtain ⟨n, hn⟩ : ∃ n, I.n = n + 1 := ⟨I.n - 1, by have := h.one.1; omega⟩
  refine ⟨lf, fun d => univ.filter (I.opened x (tr d I.n).2.1 (tr d I.n).2.2.tail), fun y =>
    if K.Good x (tr y.1 I.n).2 then Out' x T (tr y.1 I.n).1 (tr y.1 I.n).2 y.1 y.2.1 y.2.2 else none,
    fun d => h.few _ _ _, fun s => ?_⟩
  have u : ∀ i, ({G with leaf := lf}).dg s i = G.up (fun n => lf n (s n)) i :=
    fun i => funext (dg_up G lf s i)
  have sd : ∀ J i n, ({G with leaf := lf}).Side J i n ↔ G.Side J i n := fun J i n => by
    simp only [Forest.Side, path_leaf]
  simp only [hn, e, Forest.seen, Forest.shown, u, sd, Compiler.result, record]
  split_ifs with g g'
  · simp at g'
  · refine (hO _ _ _ _ _ _).trans ?_
    congr 1; funext j; simp [salts]
  · rfl
  · contradiction

theorem forest_bound_attempt [∀ i, Finite (Nd i)] [Finite B] [Nonempty B] [Finite L] [Finite V] [Finite Z]
    (h : OnTree I K G t) (hG : G.OK t) (hs : K.salt = unif V) (x w) :
    DV ((K.key.bind fun T => attemptS I K G.gen T x w).map (K.result x))
      ((K.key.bind fun T => attemptT I K T x w).map (K.result x))
      (Nat.card (Nd 0) * (Nat.card Z ^ 2 / Nat.card L)) := by
  have e : ∀ σ, (K.key.bind fun T => attemptS I K σ T x w).map (K.result x) = K.key.bind fun T =>
      (I.coins x w).bind fun r => (pi fun _ : Fin I.n => K.shift).bind fun k => σ.map fun s =>
        K.result x (record I K x T
          (exec I K x w T r (fun i => if h : i < I.n then k ⟨i, h⟩ else 0) s I.n)) := fun σ =>
    ext_E fun f => by simp only [attemptS, bind_eq, pure_eq, E_map, E_bind, E_ret]
  rw [attemptT, e, e, hs, pi_unif]
  refine DV.mono (DV.bindR _ fun T _ => DV.bindR _ fun r _ => DV.bindR _
    (e := fun _ => Nat.card (Nd 0) * (Nat.card Z ^ 2 / Nat.card L)) fun k _ => ?_) (by simp)
  obtain ⟨lf, Jf, res, a, b⟩ := h.factor x w T r fun i => if h : i < I.n then k ⟨i, h⟩ else 0
  simp only [b]
  have := fun i => Fintype.ofFinite (Nd i); have := Fintype.ofFinite B
  have := (({G with leaf := lf}).forest_bound hG.cut hG.key (by simpa using hG.pool) (by simpa using hG.top)
    Jf a).map res
  rw [gen_leaf, map_map, map_map, ← Nat.card_eq_fintype_card] at this
  exact this
end Reproofs
