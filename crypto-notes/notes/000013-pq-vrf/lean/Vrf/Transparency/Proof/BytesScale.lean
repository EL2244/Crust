import Vrf.Transparency.Proof.BytesSteps
/-! The product by a unit, as the builder makes it. -/
noncomputable section
namespace Vrf.Transparency.Bytes.Gates
open Vrf.Vole Vrf.Math Finset
open Vrf.Ascon (State)
variable {rows keys n c D : ℕ} {ns : List Node} {s : List ℕ} {Y : Type} {env : Y → ℕ → F2} {S : Y → State F2} {x : Built}

/-- The sum of the wires that p chooses among four, and among all. -/
def four (p : ℕ → Bool) (s : List ℕ) (ns : List Node) (g : ℕ) : List Node × Option ℕ :=
  (List.range' (4 * g) 4).foldl (init := (ns, none)) fun part i => if p i then addTo part s[i]! else part
def join (x : List Node × Option ℕ) (t : Option ℕ) : List Node × Option ℕ := x.2.elim (x.1, t) (addTo (x.1, t))
def total (p : ℕ → Bool) (s : List ℕ) (ns : List Node) : List Node × Option ℕ :=
  (List.range 80).foldl (init := (ns, none)) fun total g => join (four p s total.1 g) total.2
def picks (γ : F320) (row i : ℕ) : Bool := (num320 (γ * AdjoinRoot.root f320 ^ i)).testBit row
theorem scale_eq (γ) : scale x γ = (List.range 320).foldl (init := (x.1, [])) fun y row =>
    ((total (picks γ row) x.2 y.1).1, y.2 ++ [(total (picks γ row) x.2 y.1).2.getD 0]) := rfl
theorem four_eq (p g) : four p s ns g =
    (List.range 4).foldl (init := (ns, none)) fun part i => if p (4 * g + i) then addTo part s[4 * g + i]! else part := by
  rw [four, List.range'_eq_map_range, List.foldl_map]
theorem addTo_ne (z t) : (addTo z t).2 ≠ none := by obtain ⟨_, _ | _⟩ := z <;> simp [addTo]
theorem total_none {p} (h : (total p s ns).2 = none) : ∀ i < 320, p i = false := by
  refine foldl_range (fun g (z : List Node × Option ℕ) => z.2 = none → ∀ i < 4 * g, p i = false) 80 (fun _ => nofun)
    (fun g _ z ih e i l => ?_) h
  have := foldl_range (fun k (z : List Node × Option ℕ) => z.2 = none → ∀ i < k, p (4 * g + i) = false)
    (s := fun part i => if p (4 * g + i) then addTo part s[4 * g + i]! else part) (x := (z.1, none)) 4 (fun _ => nofun)
    fun k _ z ih e i l => by
      split at e
      · exact absurd e (addTo_ne _ _)
      · rcases Nat.lt_succ_iff_lt_or_eq.1 l with l | rfl
        exacts [ih e i l, eq_false_of_ne_true ‹_›]
  rw [← four_eq] at this
  rw [join] at e
  cases c : (four p s z.1 g).2 <;> rw [c] at e
  · by_cases o : i < 4 * g
    · exact ih e i o
    · simpa [show 4 * g + (i - 4 * g) = i by omega] using this c (i - 4 * g) (by omega)
  · exact absurd e (addTo_ne _ _)
theorem sum_blocks {M : Type} [AddCommMonoid M] (f : ℕ → M) (b a : ℕ) :
    ∑ g ∈ range a, ∑ i ∈ range b, f (b * g + i) = ∑ i ∈ range (b * a), f i := by
  induction a with
  | zero => simp
  | succ a ih => rw [sum_range_succ, ih, mul_add, mul_one, sum_range_add]
theorem fl_lanes (a : F320) {i} (h : i < 320) : fl (F320.lanes a) i = bit (num320 a) i := by
  obtain ⟨a, j, rfl⟩ := split320 h
  rw [fl_at, bit_num320]
/-- The product by γ on states. -/
def times (γ : F320) (s : State F2) : State F2 := F320.lanes (γ * F320.lanes.symm s)
theorem fl_times (γ s) {row} (h : row < 320) : fl (times γ s) row = ∑ i ∈ range 320, if picks γ row i then fl s i else 0 := by
  have : F320.lanes.symm s = ∑ i ∈ range 320, fl s i • AdjoinRoot.root f320 ^ i := by
    refine .trans ?_ (sum_blocks _ 64 5)
    rw [F320.lanes_symm, ← Fin.sum_univ_eq_sum_range fun a =>
      ∑ i ∈ range 64, fl s (64 * a + i) • AdjoinRoot.root f320 ^ (64 * a + i)]
    refine sum_congr rfl fun a _ => ?_
    rw [← Fin.sum_univ_eq_sum_range fun i => fl s (64 * a + i) • AdjoinRoot.root f320 ^ (64 * a.val + i)]
    exact sum_congr rfl fun (j : ZMod 64) _ => by rw [← fl_at s]; rfl
  rw [times, this, mul_sum, map_sum, fl, Finset.sum_apply, Finset.sum_apply]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_smul_comm, map_smul]
  refine (congrArg (fl s i * ·) (fl_lanes _ h)).trans ?_
  rw [bit, picks]; split <;> simp
theorem times_onto (γ : F320ˣ) : (times γ).Surjective := fun t => ⟨times γ⁻¹.1 t, by simp [times]⟩
theorem total_ne (γ : F320ˣ) {row} (h : row < 320) : (total (picks γ row) s ns).2 ≠ none := fun e => by
  obtain ⟨t, ht⟩ := times_onto γ 1
  have := fl_times γ t h
  rw [ht, sum_eq_zero fun i m => by rw [total_none e i (mem_range.1 m)]; rfl] at this
  exact one_ne_zero this

variable (env) in
/-- A sum that computes f. -/
def Acc (z : List Node × Option ℕ) (D : ℕ) (f : Y → F2) : Prop := z.2.elim (∀ y, f y = 0) (Has env z.1 · D f)
theorem Acc.congr {z f g} (h : Acc env z D f) (e : ∀ y, f y = g y) : Acc env z D g := funext e ▸ h
theorem Acc.addTo {z f g t} (w : Wf rows keys z.1) (h : Acc env z D f) (ht : Has env z.1 t D g) :
    Grow rows keys 1 [] z.1 (addTo z t).1 ∧ Acc env (addTo z t) D fun y => f y + g y := by
  obtain ⟨ns, _ | u⟩ := z
  · exact ⟨w.grow.mono zero_le_one, ht.congr fun y => by rw [h y, zero_add]⟩
  · have := Has.xor w h ht
    rwa [max_self] at this
theorem acc_fold {step : List Node × Option ℕ → ℕ → List Node × Option ℕ} (T : ℕ → Y → F2) (k) (w : Wf rows keys ns)
    (hs : ∀ i < k, ∀ z f, Wf rows keys z.1 → ns <+: z.1 → Acc env z D f →
      Grow rows keys c [] z.1 (step z i).1 ∧ Acc env (step z i) D fun y => f y + T i y) :
    let z := (List.range k).foldl step (ns, none)
    Grow rows keys (c * k) [] ns z.1 ∧ Acc env z D fun y => ∑ i ∈ range k, T i y :=
  foldl_range (fun k (z : List Node × Option ℕ) => Grow rows keys (c * k) [] ns z.1 ∧ Acc env z D fun y => ∑ i ∈ range k, T i y) k
    ⟨w.grow, fun _ => rfl⟩ fun i hi z ⟨g, a⟩ => (hs i hi z _ g.wf g.pre a).imp (fun g' => (g.trans g').mono (by rw [mul_add, mul_one]))
      (·.congr fun _ => (sum_range_succ ..).symm)
theorem acc_four {G : ℕ → Y → F2} (p a) (ha : a < 80) (w : Wf rows keys ns) (h : Flat env ns s D G) :
    Grow rows keys 4 [] ns (four p s ns a).1 ∧
      Acc env (four p s ns a) D fun y => ∑ i ∈ range 4, if p (4 * a + i) then G (4 * a + i) y else 0 := by
  rw [four_eq]
  refine acc_fold (c := 1) (fun i y => if p (4 * a + i) then G (4 * a + i) y else 0) 4 w fun i hi z f w' p' hz => ?_
  split
  · exact hz.addTo w' ((h.2 _ (by omega)).mono p')
  · exact ⟨w'.grow.mono zero_le_one, hz.congr fun y => (add_zero _).symm⟩
theorem acc_total {G : ℕ → Y → F2} (p) (w : Wf rows keys ns) (h : Flat env ns s D G) :
    Grow rows keys 400 [] ns (total p s ns).1 ∧ Acc env (total p s ns) D fun y => ∑ i ∈ range 320, if p i then G i y else 0 := by
  rw [total]
  refine (acc_fold (c := 5) (fun g y => ∑ i ∈ range 4, if p (4 * g + i) then G (4 * g + i) y else 0) 80 w
    fun a ha u f w p' hu => ?_).imp_right (·.congr fun y => sum_blocks (fun i => if p i then G i y else 0) 4 80)
  obtain ⟨g', v⟩ := acc_four p a ha w (h.mono p')
  generalize four _ _ _ _ = q at *
  have hu' : Acc env (q.1, u.2) D f := by
    obtain ⟨_, _ | _⟩ := u
    exacts [hu, Has.mono hu g'.pre]
  obtain ⟨q, _ | t⟩ := q
  · exact ⟨g'.mono (by omega), hu'.congr fun y => left_eq_add.2 (v y)⟩
  · exact (Acc.addTo (z := (q, u.2)) g'.wf hu' v).imp_left (g'.trans ·)
theorem After.scale (h : After rows keys env n D x S) (γ : F320ˣ) : After rows keys env (n + 400 * 320) D (scale x γ) fun y => times γ (S y) := by
  rw [scale_eq]
  refine h.grow ((build (c := 400) (fun _ => []) h.wf (G := fun i y => fl (times γ (S y)) i) fun row hi z g => ?_).imp_left
    (·.mono le_rfl)) fun _ _ _ => fl_at ..
  obtain ⟨g', v⟩ := acc_total (picks γ row) g.wf (h.flat.mono g.pre)
  have e := total_ne (s := x.2) (ns := z.1) γ hi
  generalize total _ _ _ = q at *
  obtain ⟨q, _ | t⟩ := q
  · exact absurd rfl e
  · exact ⟨_, rfl, g', Has.congr v fun y => (fl_times _ _ hi).symm⟩
end Vrf.Transparency.Bytes.Gates
