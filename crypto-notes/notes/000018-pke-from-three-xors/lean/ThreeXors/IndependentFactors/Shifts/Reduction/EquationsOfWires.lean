import ThreeXors.IndependentFactors.Shifts.Reduction.AggregatesCoinsAndTables
import ThreeXors.IndependentFactors.Shifts.Reduction.NoiseProductsOfBatches

/-! # The circuit computes the selected tables (Lemma 26.46)

Suppose that each ciphertext whose assignment agrees with the hidden bits encrypts the value of its leaf under the
selected labels. Then the intended values of the wires satisfy the equations of the circuit (`Values.runs`), and hence
those of the branching programs of the noise factors (`Values.lane_runs`).

The other ciphertexts only have to be blind to their windows, so the result also applies in the hybrids. -/

noncomputable section

namespace Pke.IndependentFactors.Shift

open Pke.Keys Noise Finset Classical MvPolynomial

namespace Ledger
variable (S : Ledger) (k : S.FKey)

/-- The value of a vertex is the quadratic generator applied to the values of its children. -/
theorem ev_sym_eq_children (r : Root S.toSetting) {β : S.Path} (h : β.length < S.depth) :
    S.ev k (S.sym (r, β)) = ∑ w, S.ev k (S.sym (r, β ++ [(none, w)])) + ∑ ty, ∑ w, ∑ w',
      S.ev k (S.sym (r, β ++ [(some (ty, 0), w)])) * S.ev k (S.sym (r, β ++ [(some (ty, 1), w')])) := by
  by_cases e : S.IsRoot r
  · simpa [sym, e, ev, Forest.Opens, Forest.opened, Forest.word, Forest.child, sum_mul_sum] using
      S.F.opens_value k (ν := (⟨r, e⟩, β)) h
  · simp [sym, e]

end Ledger

namespace Whole
variable (S : Whole)

/-- The public tables made of the open data `y` and the ciphertexts `ct`. -/
noncomputable def publicTables (y : S.Open) (ct : S.Tri → S.Tb) : S.Data :=
  fun q => slotPub (fun b _ => y.1 b) (y.2.1 q) (ct q)

/-- `val` gives the wires their intended values: tree wires carry the vertices of the selected trees, gates follow the
decryption circuits, and the active ciphertext of each leaf encrypts its value. -/
structure Values (c : S.Vec) (y : S.Open) (k : S.FKey) (ct : S.Tri → S.Tb) (val : Wire S.toSetting → S.Tb) : Prop where
  node : ∀ i β, val (.node i β) = S.ev k (S.sym (i.root (i.sel.f c), β))
  tree : ∀ i β, val (.leaf (.tree i β)) = S.ev k (S.sym (i.root (i.sel.f c), β))
  leaf_mem : ∀ l, S.IsLeaf l → val (.leaf l) ∈ Bl (S.leafWin l)
  slot : ∀ l b e w, val (.slot l b e w) = (S.circ S.Γ l b).val (S.pub (S.publicTables y ct) l b) (fun v _ => c v) e w
  ct_mem : ∀ q, ct q ∈ Bl (S.leafWin q.1.1)
  ct_live : ∀ q : S.Tri, q.1.2 = q.1.1.sel.at c → ct q = val (.leaf q.1.1) + y.2.2 q

variable {S} {c : S.Vec} {y : S.Open} {k : S.FKey} {ct : S.Tri → S.Tb} {val : Wire S.toSetting → S.Tb}

/-- The public tables are blind to their windows if the ciphertexts are. -/
theorem Active.publicTables_mem (h : S.Active c y) (mem : ∀ q, ct q ∈ Bl (S.leafWin q.1.1)) (q j) :
    S.publicTables y ct q j ∈ Bl (S.leafWin q.1.1) := by
  rcases j with _ | j | _
  exacts [const_mem_Bl _, h.point q j.1 j.2, mem q]

omit c y k ct val in
theorem pub_mem {δ : S.Data} (mem : ∀ q j, δ q j ∈ Bl (S.leafWin q.1.1)) (l b j) :
    S.pub δ l b j ∈ Bl (S.leafWin l) := by
  unfold Engine.pub
  split_ifs with h
  exacts [mem ⟨(l, b), h⟩ j, zero_mem _]

namespace Values
variable (V : S.Values c y k ct val)
include V

/-- A tree wire carries a vertex of the selected tree. -/
theorem treeWire (i β) : val (treeWire i β) = S.ev k (S.sym (i.root (i.sel.f c), β)) := by
  unfold Shift.treeWire
  split_ifs
  exacts [V.node .., V.tree ..]

/-- A decryption circuit outputs the value of its leaf if its assignment agrees with the hidden bits, and 0
otherwise. -/
theorem stop (h : S.Active c y) {l b} (hl : S.IsLeaf l) (hb : l.sel.Cube b) :
    val (.slot l b S.E .stop) = if b = l.sel.at c then val (.leaf l) else 0 := by
  -- The output is the product of the tests times the ciphertext plus the pad of the selected labels.
  obtain ⟨L, hL⟩ : ∃ L, S.E = L + 1 := ⟨S.E - 1, by have := S.depth_le.1; omega⟩
  have out := S.Γ.val_stop_bits (places l.sel.S S.t) b l.part (y.2.1 ⟨(l, b), hl, hb⟩) (ct ⟨(l, b), hl, hb⟩) y.1 c
    (L := L) (by have := S.depth_le.1; omega) (by have := S.depth_le.2; omega)
  rw [V.slot, Engine.pub, dite_eq_left ⟨hl, hb⟩, hL]
  refine out.trans ?_
  -- The tests pass only for the active ciphertext, and there the two pads cancel.
  rw [hb.prod_eq]
  split_ifs with e
  · rw [one_smul, V.ct_live _ e, h.active _ e, add_assoc]
    exact add_eq_left.2 (Table.add_self _)
  · exact zero_smul ..

/-- Lemma 26.46: all values and edge tables are blind to their windows, and each wire is the sum over its edges. -/
theorem runs (h : S.Active c y) :
    (S.wires S.Γ).Runs c (fun g => S.coef S.Γ (S.publicTables y ct) g.1) fun g => val g.1 := by
  have pub := pub_mem (h.publicTables_mem V.ct_mem)
  refine ⟨?_, ?_, ?_, fun g pos => ?_⟩
  -- The edge tables are constants or public tables, so they are blind to their windows.
  · rintro ⟨_ | l | ⟨l, b, _ | n, w⟩, hg⟩ (_ | _ | b' | _) <;> simp only [Engine.coef]
    all_goals first
      | exact zero_mem _
      | exact one_mem_Bl
      | exact const_mem_Bl _
      | exact BiasedNoise.Layered.coefVal_mem_Bl _ (pub l b) _ _ _ _
      | (split_ifs; exacts [one_mem_Bl, zero_mem _])
  -- So are the values, since both trees of an item have the same windows.
  · rintro ⟨⟨i, β⟩ | l | ⟨l, b, _ | n, w⟩, hg⟩
    · exact V.node i β ▸ Bl.mono (Ledger.ev_sym_mem _ k _) (S.win_twin hg.1.chain.1 hg.2.le _).ge
    · exact V.leaf_mem l hg
    · exact V.slot .. ▸ const_mem_Bl _
    · exact V.slot .. ▸ BiasedNoise.Layered.val_mem_Bl _ (pub l b) (fun _ => const_mem_Bl _) _ _
  -- Only gates lie on level 0, where they carry hidden bits.
  · rintro ⟨⟨i, β⟩ | l | ⟨l, b, n, w⟩, hg⟩ e
    · have := hg.2
      simp only [Wire.level, Setting.L₀] at e
      omega
    · cases e
    · obtain rfl : n = 0 := e
      exact V.slot ..
  -- It remains to check the equation of a wire above level 0.
  have kid (e z) : ((S.wires S.Γ).kid g e z).elim 1 (fun g => val g.1) = (g.1.kid e z).elim 1 val := by
    have key (o : Option (Wire S.toSetting)) (ho : ∀ g', o = some g' → g.1.kid e z = some g') :
        (o.pmap (fun g' h => (⟨g', S.isWire_kid g.2 h⟩ : S.Wr)) ho).elim 1 (fun g => val g.1) = o.elim 1 val := by
      cases o <;> rfl
    exact key ..
  simp only [kid, Edge.sum_eq]
  obtain ⟨⟨i, β⟩ | l | ⟨l, b, _ | n, w⟩, hg⟩ := g
  -- For a vertex it is the formula of the quadratic generator.
  · have := hg.2
    rw [V.node, S.ev_sym_eq_children k _ (by simp only [Setting.depth, Setting.d₀] at this ⊢; omega)]
    simp [Engine.coef, Wire.kid, V.treeWire]
  -- A leaf is the sum of the outputs of its decryption circuits, of which only the active one counts.
  · have term (b) : (if l.sel.Cube b then 1 else 0) * (Wire.kid (.leaf l) (.vec b) false).elim 1 val =
        if b = l.sel.at c then val (.leaf l) else 0 := by
      by_cases hb : l.sel.Cube b
      · simp [Wire.kid, hb, V.stop h hg hb]
      · rw [ite_eq_right hb, zero_mul, ite_eq_right fun e : b = _ => hb (e ▸ l.sel.cube_at c)]
    have none (b) : Wire.kid (.leaf l) (.vec b) true = none := by simp [Wire.kid]
    simp only [Engine.coef, none, Option.elim_none, mul_one, term, zero_mul, sum_const_zero, zero_add, add_zero,
      sum_ite_eq', mem_univ, ite_true]
  · exact (pos rfl).elim
  -- For a gate it is the recursion of its circuit.
  · have opt (o : Option S.DecWire) : (o.map (.slot l b n)).elim 1 val =
        (S.circ S.Γ l b).optVal (S.pub (S.publicTables y ct) l b) (fun v _ => c v) n o := by
      cases o
      exacts [rfl, V.slot ..]
    simp only [V.slot, BiasedNoise.Layered.val_succ, Engine.coef, Wire.kid, zero_mul, sum_const_zero, zero_add,
      Bool.cond_true, Bool.cond_false, opt]

/-- The branching programs of the noise factors are evaluated correctly, for any known factors `C` of the sinks that are
blind to their contents. -/
theorem lane_runs (h : S.Active c y) {C : S.Sink → S.Tb} (mem : ∀ φ, C φ ∈ Bl (φ.1.1.x.set S.σ)) {ℓ : S.lanes.Live}
    (item : ∀ (u : Lane.Conts S.B × S.V) lam a, val (.leaf (.lane u.1.1 u.2 lam a)) = ℓ u lam a) :
    Lane.Setting.Runs (T := S.lanes) c (S.D.sinkValue C fun g => val g.1) ℓ
      (S.D.tabs C fun g => S.coef S.Γ (S.publicTables y ct) g.1) (S.D.vals C fun g => val g.1) :=
  S.D.runs (S.D.coding S.τ S.ν) (V.runs h) (fun φ => Bl.mono (mem φ) (S.sinkOut_subset φ)) item

end Values

end Whole

end Pke.IndependentFactors.Shift
