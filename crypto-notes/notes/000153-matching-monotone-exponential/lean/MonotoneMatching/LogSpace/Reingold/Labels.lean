import MonotoneMatching.LogSpace.Reingold.Eigenvalues
import MonotoneMatching.Graph.Expander

/-!
# Graphs on numbers

For the algorithm, vertices and labels of edges are numbers, and a graph is a function `step` that takes a label and a vertex to a
vertex. This file puts the bounds on eigenvalues in that form, and numbers the powers of the Margulis–Gabber–Galil graph.
-/

noncomputable section

namespace MonotoneMatching.Reingold

open Equiv

variable {V : Type} [Fintype V] {name : V → ℕ} {D d q : ℕ} {step step' : ℕ → ℕ → ℕ} {ε μ : ℝ}

/-- On the numbers `name v`, the maps `step t` for `t < D` are permutations whose nontrivial singular values are at most `ε`. -/
def Mixes (name : V → ℕ) (D : ℕ) (step : ℕ → ℕ → ℕ) (ε : ℝ) : Prop :=
  ∃ π : Fin D → Perm V, IsExpandingFamily π ε ∧ ∀ t v, name (π t v) = step t (name v)

theorem Mixes.product (h : Mixes name D step ε) (h' : Mixes name d step' μ) :
    Mixes name (d * D) (fun t v => step' (t / D) (step (t % D) v)) (ε * μ) := by
  obtain ⟨π, hπ, first⟩ := h
  obtain ⟨σ, hσ, second⟩ := h'
  exact ⟨_, (isExpandingFamily_product hπ hσ).congr finProdFinEquiv.symm (.refl V),
    fun t v => (second _ _).trans (congrArg _ (first _ _))⟩

/-! ## The expander on the labels -/

/-- The number of a point of the torus. -/
def number (p : Torus q) : ℕ := p.1.val + q * p.2.val

/-- The point with a given number. -/
def point (q x : ℕ) : Torus q := ((x : ZMod q), ((x / q : ℕ) : ZMod q))

theorem number_lt [NeZero q] (p : Torus q) : number p < q * q :=
  calc p.1.val + q * p.2.val < q * (p.2.val + 1) := by have := p.1.val_lt; rw [Nat.mul_succ]; omega
    _ ≤ q * q := Nat.mul_le_mul_left q p.2.val_lt

theorem point_number [NeZero q] (p : Torus q) : point q (number p) = p := by
  simp [point, number, Nat.add_mul_div_left _ _ (NeZero.pos q), Nat.div_eq_of_lt p.1.val_lt]

/-- The points have the numbers below `q²`. -/
def numbering (q : ℕ) [NeZero q] : Torus q ≃ Fin (q * q) where
  toFun p := ⟨number p, number_lt p⟩
  invFun x := point q x
  left_inv := point_number
  right_inv x := by
    simp only [number, point, ZMod.val_natCast, Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul x.2), Nat.mod_add_div]

/-- The generator that is named by the last octal digit of `a`. -/
def generator (a : ℕ) : Generator := finSumFinEquiv.symm (Fin.ofNat 8 a)

/-- One step in the Margulis–Gabber–Galil graph. -/
def shearStep (q a x : ℕ) : ℕ := number (Margulis.family q (generator a) (point q x))

/-- The end of the walk from `x` that is described by the last `k` octal digits of `a`. -/
def neighbor (q a x : ℕ) : ℕ → ℕ
  | 0 => x
  | k + 1 => shearStep q (a / 8 ^ k) (neighbor q a x k)

theorem neighbor_mod (a x : ℕ) {j k : ℕ} (le : j ≤ k) : neighbor q (a % 8 ^ k) x j = neighbor q a x j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have digit : a % 8 ^ k / 8 ^ j % 8 = a / 8 ^ j % 8 := by
      rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self, ← pow_succ, Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 8 le)]
    simp only [neighbor, ih (by omega), shearStep, generator, Fin.ofNat, digit]

/-- The walks of length `k` form an expander of degree `8 ^ k`. -/
theorem mixes_neighbor (q k : ℕ) [NeZero q] : Mixes (number (q := q)) (8 ^ k) (fun a x => neighbor q a x k) ((73 / 80) ^ k) := by
  have one : Mixes (number (q := q)) 8 (shearStep q) (73 / 80) :=
    ⟨_, (Margulis.isExpandingFamily q).congr finSumFinEquiv.symm (.refl _), fun a p => by
      rw [shearStep, point_number, generator, Fin.ofNat_val_eq_self]; rfl⟩
  induction k with
  | zero => exact ⟨fun _ => 1, fun f _ => by simp, fun _ _ => rfl⟩
  | succ k ih => simpa only [neighbor_mod _ _ le_rfl, pow_succ' 8, pow_succ (73 / 80 : ℝ), neighbor] using ih.product one

/-! ## The derandomized square -/

/-- A label `t` of the derandomized square consists of the label `t % q²` of the first step, and of a walk of length `k` that
leads from there to the label of the second step. -/
def secondLabel (q k t : ℕ) : ℕ := neighbor q (t / (q * q)) (t % (q * q)) k

theorem Mixes.derandomizedSquare [NeZero q] (h : Mixes name (q * q) step ε) {k : ℕ} (hμ : (73 / 80) ^ k ≤ μ) (hμ' : μ ≤ 1) :
    Mixes name (8 ^ k * (q * q)) (fun t v => step (secondLabel q k t) (step (t % (q * q)) v)) ((1 - μ) * ε ^ 2 + μ) := by
  obtain ⟨π, hπ, steps⟩ := h
  obtain ⟨H, hH, walks⟩ := mixes_neighbor q k
  have pos : (0 : ℝ) < (73 / 80) ^ k := by positivity
  have square := isExpandingFamily_derandomizedSquare hπ ((hH.mono pos.le hμ).congr (.refl _) (numbering q)) (pos.trans_le hμ) hμ'
  have second (a : Fin (8 ^ k)) (x : Fin (q * q)) : numbering q (H a ((numbering q).symm x)) = neighbor q a x k :=
    (walks a _).trans (congrArg (fun y : Fin (q * q) => neighbor q a y k) ((numbering q).apply_symm_apply x))
  exact ⟨_, square.congr finProdFinEquiv.symm (.refl V), fun t v => (steps _ _).trans (congrArg₂ step (second _ _) (steps _ _))⟩

/-! ## The graph that we start from -/

open Classical in
/-- The label `t` names two vertices below `q`, which are exchanged if they are adjacent. -/
def exchange (G : SimpleGraph ℕ) (q t : ℕ) : Perm ℕ := if G.Adj (t % q) (t / q) then swap (t % q) (t / q) else 1

/-- On each connected component, these exchanges have an inverse polynomial gap. -/
theorem mixes_exchange {G : SimpleGraph ℕ} (K : G.ConnectedComponent) [Fintype K] (below : ∀ v ∈ K, v < q) :
    Mixes (Subtype.val : K → ℕ) (q * q) (fun t => exchange G q t) (1 - 1 / (4 * q ^ 7)) := by
  have pos : 0 < q := K.nonempty_supp.elim fun v mem => Nat.zero_lt_of_lt (below v mem)
  have stays (t v : ℕ) : exchange G q t v ∈ K ↔ v ∈ K := by
    unfold exchange
    split_ifs with adj
    · rw [swap_apply_def]
      split_ifs with left right
      exacts [left ▸ K.mem_supp_congr_adj adj.symm, right ▸ K.mem_supp_congr_adj adj, .rfl]
    · exact .rfl
  refine ⟨fun t => (exchange G q t).subtypePerm (stays t), ?_, fun _ _ => rfl⟩
  refine isExpandingFamily_of_connected K.connected_toSimpleGraph.preconnected (i₀ := ⟨0, Nat.mul_pos pos pos⟩) ?lazy ?follows pos
    ?vertices (Fintype.card_fin _)
  case lazy => exact fun v => Subtype.ext (show exchange G q 0 v = v by simp [exchange])
  case vertices =>
    simpa using Fintype.card_le_of_injective (fun v : K => (⟨v, below v v.2⟩ : Fin q)) fun _ _ eq => Subtype.ext (Fin.mk.inj eq)
  case follows =>
    rintro ⟨a, ha⟩ ⟨b, hb⟩ (adj : G.Adj a b)
    refine ⟨finProdFinEquiv (⟨b, below b hb⟩, ⟨a, below a ha⟩), Subtype.ext (show exchange G q (a + q * b) a = b from ?_)⟩
    rw [exchange, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (below a ha), Nat.add_mul_div_left _ _ pos,
      Nat.div_eq_of_lt (below a ha), Nat.zero_add, ite_eq_left adj, swap_apply_left]

end MonotoneMatching.Reingold
