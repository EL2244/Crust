import Vrf.Ring.Proof.Circuit
namespace Vrf.Ring
open Vrf.Ascon Finset Polynomial
variable {K : Type} [Field K]
/-- All entries have degree at most d. -/
def Deg (d : ℕ) (s : State K[X]) : Prop := ∀ i j, (s i j).natDegree ≤ d
theorem dAdd {p q : K[X]} {d} (h : p.natDegree ≤ d) (h' : q.natDegree ≤ d) : (p + q).natDegree ≤ d :=
  (natDegree_add_le p q).trans (max_le h h')
theorem dMul {p q : K[X]} {d e} (h : p.natDegree ≤ d) (h' : q.natDegree ≤ e) : (p * q).natDegree ≤ d + e :=
  natDegree_mul_le.trans (add_le_add h h')
theorem dSum {ι} (S : Finset ι) {f : ι → K[X]} {d} (h : ∀ i, (f i).natDegree ≤ d) : (∑ i ∈ S, f i).natDegree ≤ d :=
  natDegree_sum_le_of_forall_le _ _ fun i _ => h i
theorem deg_sbox {x : Fin 5 → K[X]} {d} (h : ∀ i, (x i).natDegree ≤ d) (i) : (sbox x i).natDegree ≤ 2 * d := by
  have h1 : ∀ i, (x i).natDegree ≤ 2 * d := fun i => (h i).trans (by omega)
  have h2 : ∀ i j, (x i * x j).natDegree ≤ 2 * d := fun i j => (dMul (h i) (h j)).trans (by omega)
  have h0 : (1 : K[X]).natDegree ≤ 2 * d := by simp
  fin_cases i <;> simp only [sbox, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val] <;>
    with_reducible repeat' first | apply dAdd | exact h1 _ | exact h2 _ _ | exact h0
theorem deg_unbox {x : Fin 5 → K[X]} {d} (h : ∀ i, (x i).natDegree ≤ d) (i) : (unbox x i).natDegree ≤ 3 * d := by
  have h1 : ∀ i, (x i).natDegree ≤ 3 * d := fun i => (h i).trans (by omega)
  have h2 : ∀ i j, (x i * x j).natDegree ≤ 3 * d := fun i j => (dMul (h i) (h j)).trans (by omega)
  have h3 : ∀ i j k, (x i * x j * x k).natDegree ≤ 3 * d := fun i j k => (dMul (dMul (h i) (h j)) (h k)).trans (by omega)
  have h0 : (1 : K[X]).natDegree ≤ 3 * d := by simp
  fin_cases i <;> simp only [unbox, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val] <;>
    with_reducible repeat' first | apply dAdd | exact h1 _ | exact h2 _ _ | exact h3 _ _ _ | exact h0
theorem deg_chi {a b c : K[X]} {d e f} (ha : a.natDegree ≤ f) (hb : b.natDegree ≤ d) (hc : c.natDegree ≤ e) (h : d + e ≤ f) :
    (chi a b c).natDegree ≤ f := dAdd ha ((dMul (dAdd hb (by simp)) hc).trans h)
theorem deg_chiBox {x : Fin 5 → K[X]} {d} (h : ∀ i, (x i).natDegree ≤ d) (i) : (chiBox x i).natDegree ≤ 2 * d := by
  have c : ∀ {a b c : K[X]}, a.natDegree ≤ d → b.natDegree ≤ d → c.natDegree ≤ d → (chi a b c).natDegree ≤ 2 * d :=
    fun a b c => deg_chi (a.trans (by omega)) b c (by omega)
  have a := dAdd (h 0) (h 4); have b := h 1; have e := dAdd (h 2) (h 1); have f := h 3; have g := dAdd (h 4) (h 3)
  fin_cases i <;> simp only [chiBox, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val]
  exacts [dAdd (c a b e) (c g a b), dAdd (c b e f) (c a b e), dAdd (c e f g) (by simp), dAdd (c f g a) (c e f g), c g a b]
theorem deg_chiUnbox {x : Fin 5 → K[X]} {d} (h : ∀ i, (x i).natDegree ≤ d) (i) : (chiUnbox x i).natDegree ≤ 3 * d := by
  have k : ∀ {a b c e f : K[X]}, a.natDegree ≤ d → b.natDegree ≤ d → c.natDegree ≤ d → e.natDegree ≤ d → f.natDegree ≤ d →
      (chi a b (chi c e f)).natDegree ≤ 3 * d :=
    fun a b c e f => deg_chi (a.trans (by omega)) b (deg_chi (f := 2 * d) (c.trans (by omega)) e f (by omega)) (by omega)
  have a := dAdd (h 0) (h 4); have c : (x 2 + 1).natDegree ≤ d := dAdd (h 2) (by simp); have e := h 4
  have b := dAdd (h 1) a; have f := dAdd (h 3) c
  fin_cases i <;> simp only [chiUnbox, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val]
  exacts [dAdd (k a b c f e) (dAdd (k e a b c f) (k f e a b c)), k b c f e a, dAdd (k c f e a b) (k b c f e a), k f e a b c,
    dAdd (k e a b c f) (k f e a b c)]
namespace Deg
variable {d e : ℕ} {s s' : State K[X]}
theorem mono (h : Deg d s) (l : d ≤ e) : Deg e s := fun i j => (h i j).trans l
theorem add (h : Deg d s) (h' : Deg d s') : Deg d (s + s') := fun i j => dAdd (h i j) (h' i j)
theorem const (r) : Deg d (const r : State K[X]) := fun i j => by unfold Ascon.const; split_ifs <;> simp
theorem spread (e) (h : Deg d s) : Deg d (spread e s) := fun i _ => dAdd (dAdd (h i _) (h i _)) (h i _)
theorem lin (h : Deg d s) : Deg d (lin s) := h.spread 1
theorem unlin (h : Deg d s) : Deg d (unlin s) := (((((h.spread _).spread _).spread _).spread _).spread _).spread _
theorem sbox (h : Deg d s) : Deg (2 * d) (layer sbox s) := fun i j => deg_sbox (fun i => h i j) i
theorem unbox (h : Deg d s) : Deg (3 * d) (layer unbox s) := fun i j => deg_unbox (fun i => h i j) i
theorem chiBox (h : Deg d s) : Deg (2 * d) (layer chiBox s) := fun i j => deg_chiBox (fun i => h i j) i
theorem chiUnbox (h : Deg d s) : Deg (3 * d) (layer chiUnbox s) := fun i j => deg_chiUnbox (fun i => h i j) i
theorem fwd (a n) (h : Deg d s) : Deg (2 ^ n * d) (chiFwd a n s) := by
  induction n with
  | zero => rw [pow_zero, one_mul]; exact h
  | succ n ih => exact ((ih.add (const _)).chiBox.lin).mono (by rw [pow_succ]; nlinarith)
theorem back (a n) (h : Deg d s) : Deg (3 ^ n * d) (chiBack a n s) := by
  induction n generalizing s d with
  | zero => rw [pow_zero, one_mul]; exact h
  | succ n ih => exact (ih (h.unlin.chiUnbox.add (const _))).mono (by rw [pow_succ]; nlinarith)
theorem gap (a f b) (h : Deg d s) (h' : Deg d s') : Deg (max (2 ^ f) (3 ^ b) * d) (gap a f b s s') :=
  ((h.fwd a f).mono (Nat.mul_le_mul_right _ (le_max_left ..))).add
    ((h'.back _ b).mono (Nat.mul_le_mul_right _ (le_max_right ..)))
end Deg
/-- The key's wires have degree at most d. -/
def Key.Deg (d : ℕ) (k : Key K[X]) : Prop :=
  (∀ j, (k.k1 j).natDegree ≤ d) ∧ (∀ j, (k.k2 j).natDegree ≤ d) ∧ ∀ j, (k.k3 j).natDegree ≤ d
theorem deg_half {x : Fin 32 → K[X]} {d} (h : ∀ j, (x j).natDegree ≤ d) (j) : (half x j).natDegree ≤ d := by
  unfold half; split_ifs; exacts [h _, by simp]
theorem deg_out {k : Key K[X]} {d} (h : k.Deg d) : Deg d k.out := Deg.lin fun i j => by
  fin_cases i <;> simp [outLanes, h.1, h.2.1]
theorem deg_affine {f : (Fin 5 → K[X]) → Fin 5 → K[X]} (hf : ∀ s, Deg 0 s → Deg 0 (layer f s)) {l}
    (hl : ∀ u v w : K[X], u.natDegree ≤ 0 → v.natDegree ≤ 0 → w.natDegree ≤ 0 → Deg 0 (l (fun _ => u) (fun _ => v) fun _ => w))
    {p} (hp : Deg 0 p) {k : Key K[X]} {z d} (hk : k.Deg d) (hz : ∀ j, (z j).natDegree ≤ d) : Deg d (affine f l p k z) := by
  intro i j
  have g : ∀ u v w : K[X], u.natDegree ≤ 0 → v.natDegree ≤ 0 → w.natDegree ≤ 0 →
      (layer f (p + l (fun _ => u) (fun _ => v) fun _ => w) i j).natDegree ≤ 0 :=
    fun u v w a b c => hf _ (hp.add (hl u v w a b c)) i j
  have z0 : (0 : K[X]).natDegree ≤ 0 := by simp
  have z1 : (1 : K[X]).natDegree ≤ 0 := by simp
  have m : ∀ {a b : K[X]}, a.natDegree ≤ 0 → b.natDegree ≤ d → (a * b).natDegree ≤ d := fun a b => by simpa using dMul a b
  exact dAdd (dAdd (dAdd (dAdd ((g _ _ _ z0 z0 z0).trans d.zero_le) (m (dAdd (g _ _ _ z0 z0 z0) (g _ _ _ z1 z0 z0)) (hk.1 j)))
    (m (dAdd (g _ _ _ z0 z0 z0) (g _ _ _ z0 z1 z0)) (hk.2.1 j)))
    (m (dAdd (g _ _ _ z0 z0 z0) (g _ _ _ z0 z0 z1)) (deg_half hk.2.2 j)))
    (m (dAdd (dAdd (dAdd (g _ _ _ z0 z0 z0) (g _ _ _ z1 z0 z0)) (g _ _ _ z0 z1 z0)) (g _ _ _ z1 z1 z0)) (hz j))
theorem deg_afterFirst {h} (hh : Deg 0 h) {k : Key K[X]} {z d} (hk : k.Deg d) (hz : ∀ j, (z j).natDegree ≤ d) :
    Deg d (afterFirst h k z) :=
  (deg_affine (fun _ h => h.sbox) (fun u v w a b c i j => by
    fin_cases i <;> simp only [inLanes] <;> simp_all) (hh.add (Deg.const _)) hk hz).lin
theorem deg_beforeLast {h} (hh : Deg 0 h) {k : Key K[X]} {z d} (hk : k.Deg d) (hz : ∀ j, (z j).natDegree ≤ d) :
    Deg d (beforeLast h k z) :=
  (deg_affine (fun _ h => h.unbox) (fun u v w a b c i j => by
    fin_cases i <;> simp only [outLanes] <;> simp_all) hh.unlin hk hz).add (Deg.const _)
theorem deg_pack (β : Fin 128 → K) {s d} (h : Deg d s) (r) : (pack (fun i => C (β i)) s r).natDegree ≤ d :=
  dSum _ fun i => dSum _ fun j => by
    split_ifs
    · simpa using dMul (natDegree_C _).le (h i j)
    · simp
theorem deg_full {t} {c : Fin t → ℕ} {s : Sel c K[X]} {d} (h : ∀ a j, (s a j).natDegree ≤ d) (a j) :
    (full s a j).natDegree ≤ d := by
  refine Fin.lastCases ?_ (fun j => ?_) j
  · simp only [full, Fin.snoc_last]; exact dAdd (by simp) (dSum _ (h a))
  · simpa [full] using h a j
theorem deg_lookUp {t} {c : Fin t → ℕ} {T : Digits c → K[X]} {s : Sel c K[X]} {d} (hT : ∀ i, (T i).natDegree ≤ 0)
    (h : ∀ a j, (s a j).natDegree ≤ d) : (lookUp T s).natDegree ≤ t * d := dSum _ fun i => by
  have : (∏ a, full s a (i a)).natDegree ≤ t * d :=
    (natDegree_prod_le _ _).trans ((Finset.sum_le_card_nsmul _ _ d fun a _ => deg_full h a _).trans (by simp))
  simpa using dMul (hT i) this
theorem deg_oneHot {t} {c : Fin t → ℕ} {s : Sel c K[X]} {d} (h : ∀ a j, (s a j).natDegree ≤ d) (p) :
    (oneHot s p).natDegree ≤ 2 * d := (dMul (h _ _) (dSum _ (h _))).trans (by omega)
/-- The line through w in the direction v. -/
noncomputable def line {ι} (w v : ι → K) : ι → K[X] := fun n => C (w n) + X * C (v n)
theorem deg_line {ι} (w v : ι → K) (n) : (line w v n).natDegree ≤ 1 :=
  dAdd (by simp) (by simpa using dMul natDegree_X_le (natDegree_C (v n)).le)
theorem eval_line {ι} (w v : ι → K) (t : K) : (fun n => evalRingHom t (line w v n)) = w + t • v := by
  funext n; simp only [line, coe_evalRingHom, eval_add, eval_mul, eval_C, eval_X, Pi.add_apply, Pi.smul_apply, smul_eq_mul]

theorem deg_at {c : Fin 9 → ℕ} (β : Fin 128 → K) (U : Public c K[X]) (w : Wires c K[X]) (hT : ∀ i, Deg 0 (U.table i))
    (hv : Deg 0 U.v) (h0 : Deg 0 U.hKey) (h1 : Deg 0 U.hIn) (hk : w.k.Deg 1) (hz : ∀ j, (w.z j).natDegree ≤ 1)
    (a : Deg 1 w.in6) (b : Deg 1 w.key6) (e : Deg 1 w.key11) (hs : ∀ a j, (w.s a j).natDegree ≤ 1) (n : Check c) :
    (n.at (fun i => C (β i)) U w).natDegree ≤ 9 := by
  cases n with
  | product j => exact dAdd ((hz _).trans (by omega)) ((dMul (hk.1 _) (hk.2.1 _)).trans (by omega))
  | oneHot p => exact (deg_oneHot hs p).trans (by omega)
  | key r =>
    have a2 := deg_pack β ((Deg.fwd 11 1 e).add ((deg_out hk).mono (by omega))) r
    have a3 := deg_lookUp (fun i => deg_pack β (hT i) r) hs
    exact dAdd (a2.trans (by omega)) a3
  | gap g i j =>
    have g0 := Deg.gap 1 3 2 (deg_afterFirst h1 hk hz) a i j
    have g1 := Deg.gap 6 3 2 a (deg_beforeLast hv hk hz) i j
    have g2 := Deg.gap 1 3 2 (deg_afterFirst h0 hk hz) b i j
    have g3 := Deg.gap 6 3 2 b e i j
    norm_num at g0 g1 g2 g3
    fin_cases g <;> simp only [Check.at, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val]
    exacts [g0, g1, g2, g3]

theorem circuitDegree : CircuitDegree := fun K _ _ β c u n w v => by
  cases n with
  | inr n =>
    exact ⟨line w v n * line w v n + line w v n,
      dAdd ((dMul (deg_line ..) (deg_line ..)).trans (by omega)) ((deg_line ..).trans (by omega)), fun t => by
        rw [← eval_line]; simp [constraint]⟩
  | inl n =>
    have l := deg_line w v
    refine ⟨n.at (fun i => C (β i)) ((u.map (algebraMap _ K)).map C) (.read (line w v)), ?_, fun t => ?_⟩
    · generalize line w v = x at l
      refine deg_at β _ _ ?_ ?_ ?_ ?_ ⟨?_, ?_, ?_⟩ ?_ ?_ ?_ ?_ ?_ n <;> intros <;> (try intro _ _) <;>
        simp only [Public.map, Wires.read, natDegree_C, le_refl, l]
    rw [← coe_evalRingHom, map_at, read_map, eval_line]
    simp only [constraint, Public.map, coe_evalRingHom, eval_C]

end Vrf.Ring
