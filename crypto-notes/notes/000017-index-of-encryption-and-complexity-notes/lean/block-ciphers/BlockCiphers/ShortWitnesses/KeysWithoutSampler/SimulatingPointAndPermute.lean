import BlockCiphers.SchemeSecurity.Background.Circuits.PointAndPermuteGarbling
import ThreeXors.Background.Circuits.UniversalTopology
import Foundations.Circuit.Gates
import Foundations.Math.Sizes
import Foundations.Prob.Beside
import Foundations.Prob.Padding
import Foundations.Prob.Predict
import Foundations.Prob.Tree

/-! Proves that point-and-permute garbling can be simulated when the keys follow a given distribution under which
their pads are pseudorandom (`garble_simH`). The advantage is at most that against one pad times the number of
gates. The theorem `chainH` applies this to a fixed graph made of chains of gates. -/

open scoped Classical

section
noncomputable section

set_option synthInstance.maxSize 2048

namespace Pke.Kdm

variable {n W : ℕ}

/-- The graph formed by the chains. Their start is an extra input, and for i ≤ j the gate (i, j) reads the
start and the first input. -/
def chainWiring (hn : 1 ≤ n) (W : ℕ) : Wiring (Fin n ⊕ Unit) W where
  left g := if 0 < (g.2 : ℕ) ∧ g.2 < g.1 then .inr (g.1, ⟨g.2 - 1, by omega⟩) else .inl (.inr ())
  right g := if g.2 < g.1 then (if h : g.2 < n then .inl (.inl ⟨g.2, h⟩) else .inr (g.2, ⟨g.2 - 1, by omega⟩))
    else .inl (.inl ⟨0, hn⟩)
  rk := Sum.elim (Sum.elim 0 1) fun g => W * g.1 + g.2 + 2
  right_lt := fun (i, j) => by
    have : (j : ℕ) < i → W * j + W ≤ W * i := fun h => Nat.mul_le_mul_left W h
    simp only [Fin.lt_def]
    split_ifs <;> simp <;> omega
  left_lt := fun (i, j) => by
    split_ifs with h
    · have := h.1; simp only [Sum.elim_inr]; simp at this ⊢; omega
    · exact Nat.lt_add_left _ one_lt_two

/-- The equations of the graph hold for the values at the links of the chains. -/
theorem exists_nodes {V : Type} (hn : 1 ≤ n) (W : ℕ) (start : V) (gate : ℕ → ℕ → V → V → V) (x : Fin n → V) :
    ∃ v : Gate W → V, (∀ g, v g = gate g.1 g.2 (Sum.elim (Sum.elim x fun _ => start) v ((chainWiring hn W).left g))
      (Sum.elim (Sum.elim x fun _ => start) v ((chainWiring hn W).right g))) ∧
      ∀ (i : Fin W), n ≤ i → v (i, ⟨i - 1, by omega⟩) = chain start gate x i := by
  let v (g : Gate W) : V := if g.2 < g.1 then link start gate x g.1 (g.2 + 1) else gate g.1 g.2 start (x ⟨0, hn⟩)
  have inner (i : Fin W) (k : ℕ) (h0 : 0 < k) (hk : k ≤ i) : v (i, ⟨k - 1, by omega⟩) = link start gate x i k := by
    simp only [v, Nat.sub_add_cancel h0]
    exact ite_eq_left (by rw [Fin.lt_def]; simp only; omega)
  have last (i : Fin W) (hi : n ≤ i) : v (i, ⟨i - 1, by omega⟩) = chain start gate x i := by
    rw [inner i i (by omega) le_rfl, chain_of_le _ _ _ hi]
  refine ⟨v, fun (i, j) => ?_, last⟩
  by_cases hj : j < i
  · simp only [chainWiring, hj, and_true, ite_true]
    rw [show v (i, j) = _ from ite_eq_left hj, link_succ]
    congr 1
    · split_ifs with h0
      · exact (inner i j h0 hj.le).symm
      · simp [Nat.eq_zero_of_not_pos h0]
    · split_ifs with h
      exacts [chain_of_lt _ _ _ h, (last j (not_lt.1 h)).symm]
  · simp [chainWiring, v, hj]

theorem chainStatement : ChainStatement := by
  intro lam s n N m ε pad h hn
  let W := n + N + m
  let w := chainWiring hn W
  let out (o : Fin m) : Gate W := (⟨n + N + o, by omega⟩, ⟨n + N + o - 1, by omega⟩)
  -- the active label of the start is 0, and its idle pad is part of the coins
  let ext (z : Unit → F2 → Pads lam W) (T : Fin n → F2 → Pads lam W) := Sum.elim T (plant₂ (fun _ => pad 0) 0 z)
  refine ⟨Coins lam W × (Unit → F2 → Pads lam W), inferInstance, inferInstance,
    fun ω p => (w.garble pad ω.1 p.1 (ext ω.2 p.2), fun o => ω.1.1 (out o) 0), fun ω => ?_, fun ω c => ?_,
    fun c x act => ?_⟩
  · refine .prodMk (.mono ?_ (by omega : 3 ≤ 4)) (IsProj.const _).localCirc
    exact (w.garble_local pad ω.1).comp_proj (f := fun p : _ × _ => (p.1, ext ω.2 p.2)) (by fun_prop)
  · exact ((w.garble_shift pad ω.1 c).sumElim_left _).prodMk (.const _)
  obtain ⟨val, hval, val_out⟩ := exists_nodes hn W 0
    (fun i j a b => if h : i < W ∧ j < W then c (⟨i, h.1⟩, ⟨j, h.2⟩, a, b) else a) x
  choose ev hev ev_out using fun R : Row W → Label lam => exists_nodes hn W (0, pad 0)
    (fun i j A B => if h : i < W ∧ j < W then openRow pad R (⟨i, h.1⟩, ⟨j, h.2⟩) A B else A) fun a => (x a, act a)
  have start : (Sum.elim (fun a => (x a, act a)) fun _ : Unit => (0, pad 0)) =
      fun a => (Sum.elim x 0 a, Sum.elim act (fun _ => pad 0) a) := funext fun a => by cases a <;> rfl
  have sim := (w.garble_sim (Sum.elim x 0) (Sum.elim act fun _ => pad 0) h c (val := val) (ev := ev)
    (fun g => (hval g).trans (by simp; rfl)) fun R g => by simpa [start] using hev R g).map_proj
      (f := fun p => (p.1, fun o => p.2 (out o))) (by fun_prop)
  have coins : (law fun p : (Coins lam W × (Unit → F2 → Pads lam W)) × (Fin n → F2 → Pads lam W) =>
      (p.1.1, Sum.elim p.2 p.1.2)) = unif _ :=
    law_of_surjective (AddMonoidHom.mk' _ fun _ _ => Prod.ext rfl (funext fun a => by cases a <;> rfl)) fun q =>
      ⟨((q.1, fun u => q.2 (.inr u)), fun a => q.2 (.inl a)), Prod.ext rfl (funext fun a => by cases a <;> rfl)⟩
  rw [law_map, law_map, ← law_comp coins] at sim
  convert sim using 1
  · simp [W]
  · refine law_congr fun p => congrArg (w.garble pad p.1.1 c ·, _) (funext fun a => ?_)
    cases a <;> rfl
  · refine law_congr fun R => Prod.ext rfl (funext fun o => ?_)
    have ho : n ≤ n + N + o := by omega
    exact (congrArg₂ (fun A v => A.1 + v) (ev_out R (out o).1 ho) (val_out (out o).1 ho)).symm

end Pke.Kdm
end
end

noncomputable section
set_option synthInstance.maxSize 2048
namespace Pke.Kdm

variable {In Ω : Type} [Finite Ω] [Nonempty Ω] {lam W s : ℕ} {ε : ℝ}

/-- Every gate gets one mask bit together with the coins for both of its keys. -/
abbrev CoinsH (Ω : Type) (W : ℕ) : Type := (Gate W → F2) × (Gate W → F2 → Ω)
def CoinsH.coins (dk : Ω → Key lam) (ω : CoinsH Ω W) : Coins lam W :=
  (fun g => Fin.cons (ω.1 g) (dk (ω.2 g 0)), fun g => dk (ω.2 g 1))
/-- The active labels determined by the select bits and the coins. -/
def labelsH (dk : Ω → Key lam) (ξ : Gate W → F2 × Ω) : Gate W → Label lam := fun g => Fin.cons (ξ g).1 (dk (ξ g).2)

namespace Wiring
variable (w : Wiring In W) {pad : Key lam → Pads lam W} {dk : Ω → Key lam} (x : In → F2) (act : In → Pads lam W) [Fintype In]

theorem idle_rowsH (h : Pseudorandom s ε fun ω => pad (dk ω)) (c : Row W → F2) {val : Gate W → F2}
    (hval : ∀ g, val g = c (g.1, g.2, Sum.elim x val (w.left g), Sum.elim x val (w.right g)))
    (A : Gate W → Label lam) :
    (law fun p : (Gate W → Ω) × (In → F2 → Pads lam W) => w.garble pad (fun g => pairLabel (A g) (dk (p.1 g)) (val g),
      fun g => Fin.tail (pairLabel (A g) (dk (p.1 g)) (val g + 1))) c (plant₂ act x p.2)) ≈[s, W ^ 2 * ε]
      law (w.fill pad x act A) := by
  let K := Ω × (F2 → Pads lam W)
  let idle : In ⊕ Gate W → K → Pads lam W := Sum.elim (fun a k => k.2 (x a + 1)) fun _ k => pad (dk k.1)
  let sel (v) := (active pad x act A v).1
  -- the pads of a node, indexed by the select bit
  let pads (k : In ⊕ Gate W → K) (v) (d : F2) := if d = sel v then (active pad x act A v).2 else idle v (k v)
  let label (k : In ⊕ Gate W → K) (r : Row W) := pairLabel (A r.gate) (dk (k (.inr r.gate)).1) (c (r.1, r.2.1,
    r.2.2.1 + (sel (w.left r.gate) + Sum.elim x val (w.left r.gate)),
    r.2.2.2 + (sel (w.right r.gate) + Sum.elim x val (w.right r.gate))) + val r.gate)
  obtain ⟨B, hB⟩ := (Set.finite_range w.rk).bddAbove
  have le (v) : w.rk v ≤ B := hB ⟨v, rfl⟩
  have posts := Pseudorandom.posts (s := s) (F := idle) (e := Sum.elim 0 fun _ => ε)
    (fun v => v.casesOn
      (fun a => .of_law_eq ((law_snd fun z : F2 → _ => z (x a + 1)).trans (law_apply _)))
      fun g => h.comp_key (law_fst fun k => k))
    (B - w.rk ·) (fun r : Row W => if r.2.2.2 = sel (w.right r.gate) then w.left r.gate else w.right r.gate)
    (ad := fun r => (r, if r.2.2.2 = sel (w.right r.gate) then 0 else 1)) (fun _ _ e => congrArg (·.2.1) e)
    (g := fun k r => label k r + if r.2.2.2 = sel (w.right r.gate) then (active pad x act A (w.right r.gate)).2 (r, 1)
      else pads k (w.left r.gate) r.2.2.1 (r, 0)) fun r k k' hk => by
        have h1 := w.left_lt r.gate
        have h2 := w.right_lt r.gate
        have := le (.inr r.gate)
        have own : k (.inr r.gate) = k' (.inr r.gate) := hk _ (by split_ifs <;> omega)
        simp only [label, own]
        split_ifs with hr
        · rfl
        · simp only [pads, hk (w.left r.gate) (by rw [ite_eq_right hr]; omega)]
  have keys : (law fun k : In ⊕ Gate W → K => (fun g => (k (.inr g)).1, fun a => (k (.inl a)).2)) = unif _ :=
    law_fst_of_bijective (e := fun k : In ⊕ Gate W → K => (((fun g => (k (.inr g)).1, fun a => (k (.inl a)).2),
      (fun a => (k (.inl a)).1, fun g => (k (.inr g)).2)) : ((Gate W → Ω) × (In → F2 → Pads lam W)) ×
        (In → Ω) × (Gate W → F2 → Pads lam W)))
      (Function.bijective_iff_has_inverse.2 ⟨fun q => Sum.elim (fun a => (q.2.1 a, q.1.2 a)) fun g => (q.1.1 g, q.2.2 g),
        fun k => funext fun v => by cases v <;> rfl, fun q => rfl⟩)
  have := Indist.map_proj posts (f := w.fill pad x act A) (by unfold fill; fun_prop)
  rw [law_map, unif_map] at this
  rw [← law_comp keys]
  convert this using 1
  · simp [Fintype.sum_sum_type, pow_two]
  refine law_congr fun k => funext fun r => ?_
  set ω : Coins lam W := (fun g => pairLabel (A g) (dk (k (.inr g)).1) (val g),
    fun g => Fin.tail (pairLabel (A g) (dk (k (.inr g)).1) (val g + 1)))
  have mask (v) : ω.mask v = sel v + Sum.elim x val v := by
    cases v
    exacts [(CharTwo.add_self_eq_zero _).symm, pairLabel_sel ..]
  have padsEq (v d) : ω.pads pad (plant₂ act x fun a => (k (.inl a)).2) v (d + ω.mask v) = pads k v d := by
    rcases v with a | g
    · simp only [Coins.pads, Coins.mask, plant₂, pads, sel, active, idle, Sum.elim_inl, Pi.zero_apply, add_zero]
      by_cases hd : d = x a
      · simp only [hd, ite_true]
      · simp only [hd, ite_false, F2.add_one_eq_of_ne hd]
    · simp only [mask, Coins.pads, ω, pairLabel_pairLabel, pads, sel, active, idle, Sum.elim_inr]
      rw [add_assoc, add_assoc, CharTwo.add_self_eq_zero, add_zero, pairLabel]
      by_cases hd : d = A g 0
      · simp [hd, CharTwo.add_self_eq_zero]
      · simp [hd, CharTwo.add_eq_zero]
  have real : w.garble pad ω c (plant₂ act x fun a => (k (.inl a)).2) r =
      label k r + pads k (w.left r.gate) r.2.2.1 (r, 0) + pads k (w.right r.gate) r.2.2.2 (r, 1) := by
    simp only [garble, padsEq]
    simp only [mask, ω, pairLabel_pairLabel, label]
  rw [real, fill]
  obtain ⟨i, j, α, β⟩ := r
  by_cases hβ : β = sel (w.right (i, j))
  · by_cases hα : α = sel (w.left (i, j))
    · subst hα hβ
      rw [ite_eq_left (by rfl)]
      simp only [label, pads, ite_true, ← add_assoc, CharTwo.add_self_eq_zero, zero_add, ← hval (i, j), pairLabel_zero]
    · rw [ite_eq_right fun e => hα (congrArg (·.2.2.1) e)]
      simp only [pads, hβ, hα, ite_true, ite_false]
      exact add_right_comm ..
  · rw [ite_eq_right fun e => hβ (congrArg (·.2.2.2) e)]
    simp only [pads, hβ, ite_false]

theorem garble_simH (h : Pseudorandom s ε fun ω => pad (dk ω)) (c : Row W → F2) {val : Gate W → F2}
    (hval : ∀ g, val g = c (g.1, g.2, Sum.elim x val (w.left g), Sum.elim x val (w.right g)))
    {ev : (Row W → Label lam) → Gate W → F2 × Pads lam W}
    (hev : ∀ R g, ev R g = openRow pad R g (Sum.elim (fun a => (x a, act a)) (ev R) (w.left g))
      (Sum.elim (fun a => (x a, act a)) (ev R) (w.right g))) :
    (law fun p : CoinsH Ω W × (In → F2 → Pads lam W) =>
      (w.garble pad (p.1.coins dk) c (plant₂ act x p.2), fun g => (p.1.coins dk).1 g 0)) ≈[s, W ^ 2 * ε]
      law fun ξ : (Gate W → F2 × Ω) × (Row W → Label lam) => (w.fill pad x act (labelsH dk ξ.1) ξ.2,
        fun g => (ev (w.fill pad x act (labelsH dk ξ.1) ξ.2) g).1 + val g) := by
  let flip (p : (Gate W → F2 × Ω) × (Gate W → Ω) × (In → F2 → Pads lam W)) :
      CoinsH Ω W × (In → F2 → Pads lam W) := ((fun g => (p.1 g).1 + val g,
    fun g b => if b = val g then (p.1 g).2 else p.2.1 g), p.2.2)
  have ne (b : F2) : ¬ b + 1 = b := by rcases F2.eq_zero_or_one b with rfl | rfl <;> decide
  have coins : law flip = unif _ := by
    refine law_bijective (Function.bijective_iff_has_inverse.2 ⟨fun q =>
      (fun g => (q.1.1 g + val g, q.1.2 g (val g)), fun g => q.1.2 g (val g + 1), q.2), fun p => ?_, fun q => ?_⟩)
    · refine Prod.ext (funext fun g => Prod.ext ?_ ?_) (Prod.ext (funext fun g => ?_) rfl)
      · show (p.1 g).1 + val g + val g = _
        rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
      · exact ite_eq_left rfl
      · exact ite_eq_right (ne _)
    · refine Prod.ext (Prod.ext (funext fun g => ?_) (funext fun g => funext fun b => ?_)) rfl
      · show q.1.1 g + val g + val g = _
        rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
      · show (if b = val g then q.1.2 g (val g) else q.1.2 g (val g + 1)) = _
        by_cases hb : b = val g
        · rw [ite_eq_left hb, hb]
        · rw [ite_eq_right hb, F2.add_one_eq_of_ne hb]
  have same (p) : (flip p).1.coins dk = (fun g => pairLabel (labelsH dk p.1 g) (dk (p.2.1 g)) (val g),
      fun g => Fin.tail (pairLabel (labelsH dk p.1 g) (dk (p.2.1 g)) (val g + 1))) := by
    refine Prod.ext (funext fun g => ?_) (funext fun g => ?_) <;>
      simp only [flip, CoinsH.coins, labelsH] <;> rcases F2.eq_zero_or_one (val g) with e | e <;> rw [e] <;>
      simp [pairLabel, CharTwo.add_self_eq_zero]
  rw [← law_comp coins]
  refine Indist.law_prod fun ξ => ?_
  have := (w.idle_rowsH x act h c hval (labelsH dk ξ)).map_proj
    (f := fun R => (R, fun g => labelsH dk ξ g 0 + val g)) (by fun_prop)
  simp only [law_map] at this
  simpa only [same, pairLabel_sel, w.ev_fill pad x act (hev _), active, Sum.elim_inr] using this

end Wiring

theorem chainH {n N m : ℕ} (pad : Key lam → Pads lam (n + N + m)) {dk : Ω → Key lam}
    (h : Pseudorandom s ε fun ω => pad (dk ω)) (hn : 1 ≤ n) :
    ∃ (Ω' : Type) (_ : Finite Ω') (_ : Nonempty Ω') (gb : Ω' → (Row (n + N + m) → F2) ×
        (Fin n → F2 → Pads lam (n + N + m)) → (Row (n + N + m) → Label lam) × (Fin m → F2))
      (Sm : Type) (_ : Finite Sm) (_ : Nonempty Sm)
      (rows : Sm → (Fin n → F2) → (Fin n → Pads lam (n + N + m)) → Row (n + N + m) → Label lam),
      (∀ ω, LocalCirc (gb ω) 4) ∧ (∀ ω c, EntryShift fun T => gb ω (c, T)) ∧
      ∀ c x act, (law fun p : Ω' × _ => gb p.1 (c, plant₂ act x p.2)) ≈[s, (n + N + m) ^ 2 * ε]
        law fun ξ => (rows ξ x act, fun o : Fin m =>
          chainEv pad x act (rows ξ x act) (n + N + o) + chainVal c x (n + N + o)) := by
  let W := n + N + m
  let w := chainWiring hn W
  let out (o : Fin m) : Gate W := (⟨n + N + o, by omega⟩, ⟨n + N + o - 1, by omega⟩)
  -- the active label of the start is 0, and its idle pad is part of the coins
  let ext (z : Unit → F2 → Pads lam W) (T : Fin n → F2 → Pads lam W) := Sum.elim T (plant₂ (fun _ => pad 0) 0 z)
  refine ⟨CoinsH Ω W × (Unit → F2 → Pads lam W), inferInstance, inferInstance,
    fun ω p => (w.garble pad (ω.1.coins dk) p.1 (ext ω.2 p.2), fun o => (ω.1.coins dk).1 (out o) 0),
    (Gate W → F2 × Ω) × (Row W → Label lam), inferInstance, inferInstance,
    fun ξ x act => w.fill pad (Sum.elim x 0) (Sum.elim act fun _ => pad 0) (labelsH dk ξ.1) ξ.2, fun ω => ?_, fun ω c => ?_,
    fun c x act => ?_⟩
  · refine .prodMk (.mono ?_ (by omega : 3 ≤ 4)) (IsProj.const _).localCirc
    exact (w.garble_local pad (ω.1.coins dk)).comp_proj (f := fun p : _ × _ => (p.1, ext ω.2 p.2)) (by fun_prop)
  · exact ((w.garble_shift pad (ω.1.coins dk) c).sumElim_left _).prodMk (.const _)
  obtain ⟨val, hval, val_out⟩ := exists_nodes hn W 0
    (fun i j a b => if h : i < W ∧ j < W then c (⟨i, h.1⟩, ⟨j, h.2⟩, a, b) else a) x
  choose ev hev ev_out using fun R : Row W → Label lam => exists_nodes hn W (0, pad 0)
    (fun i j A B => if h : i < W ∧ j < W then openRow pad R (⟨i, h.1⟩, ⟨j, h.2⟩) A B else A) fun a => (x a, act a)
  have start : (Sum.elim (fun a => (x a, act a)) fun _ : Unit => (0, pad 0)) =
      fun a => (Sum.elim x 0 a, Sum.elim act (fun _ => pad 0) a) := funext fun a => by cases a <;> rfl
  have sim := (w.garble_simH (Sum.elim x 0) (Sum.elim act fun _ => pad 0) h c (val := val) (ev := ev)
    (fun g => (hval g).trans (by simp; rfl)) fun R g => by simpa [start] using hev R g).map_proj
      (f := fun p => (p.1, fun o => p.2 (out o))) (by fun_prop)
  have coins : (law fun p : (CoinsH Ω W × (Unit → F2 → Pads lam W)) × (Fin n → F2 → Pads lam W) =>
      (p.1.1, Sum.elim p.2 p.1.2)) = unif _ :=
    law_bijective (Function.bijective_iff_has_inverse.2 ⟨fun q => ((q.1, fun u => q.2 (.inr u)), fun a => q.2 (.inl a)),
      fun _ => rfl, fun q => Prod.ext rfl (funext fun a => by cases a <;> rfl)⟩)
  rw [law_map, law_map, ← law_comp coins] at sim
  convert sim using 1
  · simp [W]
  · refine law_congr fun p => congrArg (w.garble pad (p.1.1.coins dk) c ·, _) (funext fun a => ?_)
    cases a <;> rfl
  · refine law_congr fun R => Prod.ext rfl (funext fun o => ?_)
    have ho : n ≤ n + N + o := by omega
    exact (congrArg₂ (fun A v => A.1 + v) (ev_out _ (out o).1 ho) (val_out (out o).1 ho)).symm

end Pke.Kdm
