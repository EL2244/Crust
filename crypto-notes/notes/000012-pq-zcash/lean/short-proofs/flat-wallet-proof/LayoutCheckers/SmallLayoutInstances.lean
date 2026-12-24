import LayoutCheckers.DumpClosedTheorems
import LayoutCheckers.JoinedLayoutOnTab
/-! Two toy layouts, as bytes, whose relations hold for some public words and fail for others. Each has one
instance, four slots a, b, c, d shown as the public words, one AND gate, and one product d = a b in GF(2^64). -/
set_option autoImplicit false
set_option maxRecDepth 100000
namespace LayoutChecks.Small
open TowerField RowChecker CompiledCircuits SampledLists.BuiltInstances
/-- n little-endian words -/
@[irreducible] def ofWords (n : ℕ) (w : ℕ → ℕ) : ByteArray := ⟨Array.ofFn (n := 8 * n) fun i => (w (i.1 / 8) / 256 ^ (i.1 % 8)).toUInt8⟩
def cut64 (n : ℕ) (w : ℕ → ℕ) (i : ℕ) : ℕ := if i < n then w i % 256 ^ 8 else 0
lemma size_of (n w) : (ofWords n w).size = 8 * n := by unfold ofWords; exact Array.size_ofFn
lemma wd_of (n w i) : wd (ofWords n w) i = cut64 n w i := by
  rw [wd, cut64, size_of, Nat.mul_div_cancel_left _ (by omega)]
  split_ifs with h; swap; · rfl
  have : ∀ k j, j + k ≤ 8 → le (ofWords n w) (8 * i + j) k = w i / 256 ^ j % 256 ^ k := fun k => by
    induction k with
    | zero => intro j _; simp [le, Nat.mod_one]
    | succ k ih =>
      intro j e
      have g : (ofWords n w).get! (8 * i + j) = (w i / 256 ^ j).toUInt8 := by
        unfold ofWords
        rw [ByteArray.get!, getElem!_pos _ _ (by rw [Array.size_ofFn]; omega), Array.getElem_ofFn]
        simp only [show (8 * i + j) / 8 = i by omega, show (8 * i + j) % 8 = j by omega]
      rw [le, g, Nat.add_assoc, ih _ (by omega), pow_succ' 256 k, Nat.mod_mul, pow_succ 256 j, Nat.div_div_eq_div_mul]
      rfl
  simpa using this 8 0 le_rfl
/-- a row with one entry: kind, slot, column, row, three coefficients -/
abbrev R1 := ℕ × ℕ × ℕ × ℕ × List ℕ
def enc (q : R1) : List ℕ := [q.1 + 256 * q.2.1 + 2 ^ 44, 65536 * q.2.2.1 + 2 * q.2.2.2.1] ++ q.2.2.2.2
def dec (q : R1) : GR := ⟨q.1, q.2.1, false, 0, [(q.2.2.1, q.2.2.2.1, 0, q.2.2.2.2)]⟩
/-- header H, the wires in order, the rows R, and four gate tables with one gate: T_0[3783] = (bit 2816) (bit 2880) -/
def words (H : List ℕ) (R : List R1) (i : ℕ) : ℕ := let h := H.length; let g := h + 2800 + 5 * R.length
  if i < h then H.getD i 0 else if i < h + 2800 then (i - h) % 2768 else if i < g then (R.flatMap enc).getD (i - h - 2800) 0
  else if i = g + 7567 then 6913 + 6977 * 2 ^ 21 else 0
lemma step {b n o a} (h : wd b o >>> 44 = 1 ∧ 8 * (o + 5) ≤ b.size) :
    rowsF b (n + 1) o a = rowsF b n (o + 5) (a.push (rowAt b o)) := by
  simp only [rowsF, h.1]; exact if_neg (by omega)

/-- the wires lie below bit 2816, and the tables hold the one gate -/
structure OneGate (b : ByteArray) (d : Dp) : Prop where
  ord : ∀ i < 2768, wd b (d.o + i) < 2816
  gate : ∀ l < 4, ∀ k < 6, ∀ p < 4096, dg b d l k p = if l = 0 ∧ p = 3783 ∧ k < 2 then 6913 + 64 * k else 0
lemma tail {H R n g} (hg : g = H.length + 2800 + 5 * R.length) (hn : g + 7567 < n) (i) :
    cut64 n (words H R) (g + i) = if i = 7567 then 6913 + 6977 * 2 ^ 21 else 0 := by
  simp only [cut64, words, ← hg]; split_ifs <;> first | omega | rfl
lemma gate_of {b} {d : Dp} {g} (w : ∀ i, wd b (g + i) = if i = 7567 then 6913 + 6977 * 2 ^ 21 else 0)
    (D : ∀ l < 4, d.DG[l]! = g + 8193 * l) : ∀ l < 4, ∀ k < 6, ∀ p < 4096,
    dg b d l k p = if l = 0 ∧ p = 3783 ∧ k < 2 then 6913 + 64 * k else 0 := fun l h k h' p _ => by
  rw [dg, D l h, w, if_neg (by omega),
    show g + 8193 * l + 1 + 0 + 2 * p + k / 3 = g + (8193 * l + 1 + 2 * p + k / 3) by omega, w]
  by_cases a : 8193 * l + 1 + 2 * p + k / 3 = 7567
  · obtain ⟨rfl, rfl, c⟩ : l = 0 ∧ p = 3783 ∧ k < 3 := by
      clear w D
      obtain rfl : l = 0 := by omega
      have : 2 * p + k / 3 = 2 * 3783 := by omega
      generalize 3783 = n at *
      omega
    clear h' a; revert k; decide +kernel
  · rw [if_neg a, if_neg fun c => a (by rw [c.1, c.2.1, Nat.div_eq_of_lt (by omega)])]; simp [f3]
section
variable {b d} (g : OneGate b d) (W : ℕ → K)
include g
omit g in
lemma xr0 {f : ℕ → Bool} {n} (h : ∀ i < n, f i = false) : xr ((List.range n).map f) = false := by
  rw [← tz0, tz_xr]; exact Finset.sum_eq_zero fun i m => by rw [h i (Finset.mem_range.1 m)]; rfl
lemma low_eq {l p} (h : l < 4) (h' : p < 4096) :
    low b d false W (l + 1) p = (decide (l = 0 ∧ p = 3783) && ((W 56).getLsbD 0 && (W 57).getLsbD 0)) := by
  have z : ∀ T, node b d false W l T 0 = false := fun T => by rw [node]; rfl
  have o : ∀ j, 2816 ≤ j → xr ((List.range 2768).map fun i => wd b (d.o + i) = j && (W (i / 64)).getLsbD (i % 64)) = false :=
    fun j e => xr0 fun i m => by have := g.ord i m; simp; omega
  have a : ∀ T, node b d false W l T 6913 = (W 56).getLsbD 0 := fun T => by rw [node]; simp [bit, o, vwd]
  have c : ∀ T, node b d false W l T 6977 = (W 57).getLsbD 0 := fun T => by rw [node]; simp [bit, o, vwd]
  simp only [low, g.gate l h _ (_ : _ < 6) p h', Nat.lt_add_one, Nat.reduceLT]
  by_cases e : l = 0 ∧ p = 3783
  · simp [e.1, e.2, e.1 ▸ z, e.1 ▸ a, e.1 ▸ c]
  · simp [← and_assoc, e, z]
lemma gates : Gates b d false W := ⟨fun p h _ _ => by rw [low_eq g W (by omega) (by omega)]; rfl, fun l h p h' _ k => by
  rw [g.gate l (by omega) 5 (by omega) p h'] at k; simp at k⟩
lemma out_eq {t} (h : t < 8) : out b d false W t = if t = 4 then bitK ((W 56).getLsbD 0 && (W 57).getLsbD 0) else 0#64 := by
  refine BitVec.eq_of_getLsbD_eq fun z hz => ?_
  have k : ∀ t < 8, ∀ z < 64, OP t (z / 4) < 4096 := by decide +kernel
  rw [out, BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE]
  simp only [List.getD, List.getElem?_map, List.getElem?_range hz, Option.map_some, Option.getD_some]
  rw [low_eq g W (by omega) (k t h z hz), xr0 fun i m => by rw [low_eq g W (by omega) (by omega)]; simp]
  generalize ((W 56).getLsbD 0 && (W 57).getLsbD 0) = c
  revert c z t; decide +kernel
omit W in
lemma placed : gw1 b d = true := by
  simp only [gw1, List.all_eq_true, List.mem_range, decide_eq_true_eq]
  intro l h p h'
  simp only [g.gate l h _ (_ : _ < 6) p h', Nat.reduceLT]
  by_cases e : l = 0 ∧ p = 3783
  · rw [e.1, e.2]; decide
  · simp [← and_assoc, e]
end
def pubRows : List R1 := [(3, 0, 0, 4, [1, 0, 0]), (3, 1, 0, 5, [1, 0, 0]), (3, 2, 0, 6, [1, 0, 0]), (3, 3, 0, 7, [1, 0, 0]), (2, 37, 0, 6, [0, 1, 0])]
def wds (l : List K) (i : ℕ) : K := l.getD i 0#64

/-! Section 4.1: c = a_0 b_0. -/
def rowsA : List R1 := pubRows ++ [(0, 32, 0, 4, [1, 0, 0]), (1, 32, 0, 5, [1, 0, 0]), (2, 32, 0, 7, [1, 0, 0])]
def headA : List ℕ := [1, 0, 8, 0, 8, 2, 0, 56 * 2 ^ 16 + 4 * 2 ^ 40, 57 * 2 ^ 16 + 5 * 2 ^ 40]
def bA : ByteArray := ofWords 35621 (words headA rowsA)
def dA : Dp := ⟨1, 0, 8, 0, 9, headA.drop 7, [], rowsA.map dec, #[2849, 11042, 19235, 27428, 35621]⟩
lemma wA (i) : wd bA i = cut64 35621 (words headA rowsA) i := wd_of ..
lemma sA : bA.size = 8 * 35621 := size_of ..
lemma parseA : parse bA = dA := by
  have r : ∀ n o, n = 8 ∧ o = 2809 → rowsF bA n o #[] = ((rowsA.map dec).toArray, 2849) := by
    rintro _ _ ⟨rfl, rfl⟩
    iterate 8 rw [step]; swap; · rw [wA, sA]; decide +kernel
    simp only [rowsF, rowAt, wA]; rfl
  simp only [parse, wA, sA]
  rw [r]; exacts [rfl, by decide +kernel]
lemma oneA : OneGate bA dA := ⟨by simp only [wA]; decide +kernel,
  gate_of (g := 2849) (fun i => (wA _).trans (tail rfl (by decide) i)) (by decide +kernel)⟩
lemma extA (v) : ext bA dA false 2 v = fun j => if j < 2 ^ 40 then v j else if (j - 2 ^ 40) % 8 = 4 then
    bitK ((Wv dA 2 v ((j - 2 ^ 40) / 8) 56).getLsbD 0 && (Wv dA 2 v ((j - 2 ^ 40) / 8) 57).getLsbD 0) else 0#64 :=
  funext fun j => by rw [ext, out_eq oneA _ (by omega)]
def cellA (j : ℕ) : K := if j = 2048 then 1 else wds [3, 7, 1, 9] (j - 4)
/-- The layout is read whole and well formed. Rel holds at (3, 7, 1, 9), and for no slots at (3, 7, 0, 9). -/
theorem rel_small : exact bA = true ∧ wf (parse bA) 2 false = true ∧ gw1 bA (parse bA) = true ∧
    Rel bA (parse bA) false 2 cellA (wds [3, 7, 1, 9]) ∧ ∀ cell, ¬ Rel bA (parse bA) false 2 cell (wds [3, 7, 0, 9]) := by
  rw [exact, parseA]
  refine ⟨by simp only [wA, sA]; decide +kernel, by decide +kernel, placed oneA,
    ⟨rfl, fun _ _ => gates oneA _, ?_, by decide +kernel⟩, fun v R => ?_⟩
  · rw [extA]; decide +kernel
  have p : ∀ i < 4, v (4 + i) = wds [3, 7, 0, 9] i := fun i h => by
    have := R.pub i h
    rw [(by decide +kernel : ∀ i < 4, G dA 3 i 0 = var (4 + i)) i h, lcv_var] at this
    exact congrArg T.c0 this
  have := R.glue 0 (by decide) ⟨[([], [])], [(6, yT), (OV 0 3, one), (OV 0 4, yT), (OV 0 5, y2T)]⟩ (by decide +kernel)
  have w : Wl dA 2 0 56 = var 4 ∧ Wl dA 2 0 57 = var 5 := by decide +kernel
  have a : Wv dA 2 v 0 56 = 3 := by rw [Wv, w.1, lcv_var]; exact p 0 (by omega)
  have c : Wv dA 2 v 0 57 = 7 := by rw [Wv, w.2, lcv_var]; exact p 1 (by omega)
  have o : ∀ t < 8, ext bA dA false 2 v (OV 0 t) = if t = 4 then 1 else 0 := fun t h => by
    rw [ext, OV, if_neg (by omega), show (2 ^ 40 + 8 * 0 + t - 2 ^ 40) / 8 = 0 by omega,
      show (2 ^ 40 + 8 * 0 + t - 2 ^ 40) % 8 = t by omega, out_eq oneA _ h, a, c]; rfl
  have z : ext bA dA false 2 v 6 = 0 := (if_pos (by omega)).trans (p 2 (by omega))
  simp only [lcv, dotv, z, o 3 (by omega), o 4 (by omega), o 5 (by omega)] at this
  revert this; decide +kernel

/-! Section 4.2: c = a_0 b_1, with b_1 a bit variable (3072), and a b a gate variable (3073). -/
def rowsB : List R1 := pubRows ++ [(2, 39, 0, 7, [1, 0, 0]), (2, 39, 3, 1, [1, 0, 0])]
def gateB : List ℕ := [0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 2, 3073, 0, 0, 1, 0, 0]
def headB : List ℕ := [1, 0, 8, 0, 7, 1, 0, 1, 3, 1, 1, 0, 56 * 2 ^ 16 + 4 * 2 ^ 40] ++ gateB ++
  [1, 4, 1, 0, 0, 1, 5, 1, 0, 0, 0] ++ [0, 0, 0, 3072, 5, 1] ++ [0, 57, 1, 3072, 45, 0] ++ [0]
def bB : ByteArray := ofWords 35680 (words headB rowsB)
def dB : DB := ⟨⟨1, 0, 8, 0, 73, [56 * 2 ^ 16 + 4 * 2 ^ 40], [], rowsB.map dec, #[2908, 11101, 19294, 27487, 35680]⟩,
  [gateB], [[0, 0, 0, 3072, 5, 1]], [[0, 57, 1, 3072, 45, 0]], #[[(4, one)], [(5, one)], []], 72, false⟩
lemma wB (i) : wd bB i = cut64 35680 (words headB rowsB) i := wd_of ..
lemma sB : bB.size = 8 * 35680 := size_of ..
lemma parse_B : parseB bB = dB := by
  have r : ∀ n o, n = 7 ∧ o = 2873 → rowsF bB n o #[] = ((rowsB.map dec).toArray, 2908) := by
    rintro _ _ ⟨rfl, rfl⟩
    iterate 7 rw [step]; swap; · rw [wB, sB]; decide +kernel
    simp only [rowsF, rowAt, wB]; rfl
  simp only [parseB, recs, wB, sB]
  rw [r]; exacts [rfl, by decide +kernel]
lemma oneB : OneGate bB dB.d := ⟨by simp only [wB]; decide +kernel,
  gate_of (g := 2908) (fun i => (wB _).trans (tail rfl (by decide) i)) (by decide +kernel)⟩
lemma ext_B (v) : extB bB dB 2 v = fun j => if j < 2 ^ 30 then v j else if (j - 2 ^ 30) % 8 = 4 then
    bitK ((lcv v (WB dB 2 ((j - 2 ^ 30) / 8) 56)).c0.getLsbD 0 && (lcv v (WB dB 2 ((j - 2 ^ 30) / 8) 57)).c0.getLsbD 0) else 0#64 :=
  funext fun j => by rw [extB]; exact congrArg _ (out_eq oneB _ (by omega))
/-- The layout is read whole. RelB holds at (3, 6, 1, 10), and for no slots at (3, 6, 0, 10). -/
theorem relB_small : exactB bB = true ∧ gw1 bB (parseB bB).d = true ∧
    (∃ v, RelB bB (parseB bB) 2 v (wds [3, 6, 1, 10])) ∧ ∀ v, ¬ RelB bB (parseB bB) 2 v (wds [3, 6, 0, 10]) := by
  rw [exactB, parse_B]
  refine ⟨by simp only [wB, sB]; decide +kernel, placed oneB,
    ⟨fun j => if j = 2048 ∨ j = 3072 then 1 else if j = 3073 then 10 else wds [3, 6, 1, 10] (j - 4), rfl, by decide +kernel,
      by decide +kernel, fun _ _ => gates oneB _, ?_, by decide +kernel⟩, fun v R => ?_⟩
  · rw [ext_B]; unfold instB oB; simp only [wB]; decide +kernel
  have p : ∀ i < 4, v (4 + i) = wds [3, 6, 0, 10] i := fun i h => by
    have := R.pub i h
    rw [(by decide +kernel : ∀ i < 4, G dB.d 3 i 0 = var (4 + i)) i h, lcv_var] at this
    exact congrArg T.c0 this
  have bt : v 3072 = bitK ((v 5).getLsbD 1) := R.bits [0, 0, 0, 3072, 5, 1] (by decide)
  have := R.glue 0 (by decide) ⟨[([], [])], [(6, yT), (OB 0 3, one), (OB 0 4, yT), (OB 0 5, y2T)]⟩
    (by unfold instB oB; simp only [wB]; decide +kernel)
  have w : WB dB 2 0 56 = var 4 ∧ WB dB 2 0 57 = var 3072 := by decide +kernel
  have a : (lcv v (WB dB 2 0 56)).c0 = 3 := by rw [w.1, lcv_var]; exact p 0 (by omega)
  have c : (lcv v (WB dB 2 0 57)).c0 = 1 := by rw [w.2, lcv_var, bt, show v 5 = _ from p 1 (by omega)]; rfl
  have o : ∀ t < 8, extB bB dB 2 v (OB 0 t) = if t = 4 then 1 else 0 := fun t h => by
    rw [extB, OB, if_neg (by omega), show (2 ^ 30 + 8 * 0 + t - 2 ^ 30) / 8 = 0 by omega,
      show (2 ^ 30 + 8 * 0 + t - 2 ^ 30) % 8 = t by omega]
    refine (out_eq oneB _ h).trans ?_
    rw [a, c]; rfl
  have z : extB bB dB 2 v 6 = 0 := (if_pos (by omega)).trans (p 2 (by omega))
  simp only [lcv, dotv, z, o 3 (by omega), o 4 (by omega), o 5 (by omega)] at this
  revert this; decide +kernel
/-- the same slots meet RelC, for a shape with two columns and four public words -/
theorem relC_small : ∃ v, RelC bB (1 :: List.replicate 24 0 ++ [4]) v (wds [3, 6, 1, 10]) :=
  let ⟨v, R⟩ := relB_small.2.2.1; ⟨v, R, R.pub⟩

abbrev F32 := GaloisField 2 32
abbrev K128 := FiniteField.Extension F32 2 4
noncomputable instance : Fintype F32 := Fintype.ofFinite _
noncomputable instance : Fintype K128 := Fintype.ofFinite _
/-- For any layout, public words and placement cl of the bits, at the sizes of the test circuit: the data that a
layout leaves free exist, and so does a shape whose table is the layout's. -/
theorem table_shape {X : Type} (b : ByteArray) (sel : Bool) (Cn : ℕ) (xs : X → ℕ → K) (cl) :
    ∃ (a : Aux K128 (Fin 174 × Fin (2 ^ 5) × Fin 9) sel (parse b).NI 10)
      (S : Shape F32 K128 (GG sel) (Fin (parse b).RD) (Fin 64) (Fin 64) (Fin 174) X (Fin 128) (parse b).NI 10 5 9),
      S.cl = cl ∧ ∀ st, S.τ st = tabOf b _ a Cn (xs st) := by
  have hF : Module.finrank Z2 F32 = 32 := GaloisField.finrank 2 (by norm_num)
  have hK : Module.finrank F32 K128 = 4 := FiniteField.finrank_extension ..
  have : Module.Finite Z2 K128 := Module.Finite.of_finite
  obtain ⟨a⟩ := aux_ex (hc := 10) (sel := sel) (Pp := Fin 174 × Fin (2 ^ 5) × Fin 9) (rankK hF hK) (parse b).NI
  obtain ⟨et, het⟩ := et_ex hF hK
  exact ⟨a, shapeOf a xs ⟨hF, hK, Module.finBasisOfFinrankEq _ _ (rankK hF hK), et, het, by norm_num, 4, fun _ => (0, 0, 0),
    tabOf b _ a Cn 0, 0, cl⟩ Cn, rfl, shapeOf_τ _ _ _⟩
/-- On the first toy layout such a shape has a statement with a witness and a statement without one. -/
theorem table_rel : ∃ (a : Aux K128 (Fin 174 × Fin (2 ^ 5) × Fin 9) false (parse bA).NI 10)
    (S : Shape F32 K128 (GG false) (Fin (parse bA).RD) (Fin 64) (Fin 64) (Fin 174) Bool (Fin 128) (parse bA).NI 10 5 9),
    (∀ st, S.τ st = tabOf bA _ a 2 (wds [3, 7, if st then 1 else 0, 9])) ∧
    (∃ om, (S.τ true).Rel (S.bits om) om) ∧ ∀ om, ¬ (S.τ false).Rel (S.bits om) om := by
  have rd : (parse bA).RD = 8 := by rw [parseA]; rfl
  obtain ⟨p⟩ : Nonempty ((SampledLists.MaskedFront.Cube 10 × Fin (parse bA).RD) × Fin 64 ↪ (Fin 174 × Fin (2 ^ 5) × Fin 9) × Fin 128) :=
    Function.Embedding.nonempty_of_card_le (by simp [rd])
  obtain ⟨a, S, c, T⟩ := table_shape bA false 2 (fun st : Bool => wds [3, 7, if st then 1 else 0, 9]) fun c z => some (p (c, z))
  obtain ⟨-, w, g, y, n⟩ := rel_small
  refine ⟨a, S, T, ?_, fun om R => n _ ((rel_iff a _ _ om w g).1 (T false ▸ R))⟩
  let β := fun (q : (SampledLists.MaskedFront.Cube 10 × Fin (parse bA).RD) × Fin 64) =>
    tz ((cellA (1024 * a.nC q.1.1 + q.1.2)).getLsbD q.2)
  let om := fun q => S.e.equivFun.symm fun u => Function.extend p β 0 (q, u)
  have e : S.bits om = fun s z => β (s, z) := funext₂ fun s z => by
    simp only [Shape.bits, c, Option.elim_some, om, ← Module.Basis.equivFun_apply, LinearEquiv.apply_symm_apply,
      p.injective.extend_apply]
  have k : cells _ a 2 (S.bits om) = cellA := funext fun j => by
    rw [cells, e]
    split_ifs with h h'
    · rw [h]; rfl
    · refine BitVec.eq_of_getLsbD_eq fun z hz => (by decide : ∀ x y, tz x = tz y → x = y) _ _ ?_
      rw [mk64_bit _ ⟨z, hz⟩]
      simp only [β, Equiv.apply_symm_apply, Nat.div_add_mod]
    · rw [cellA, if_neg h, wds, List.getD_eq_default _ _ (by rw [rd] at h'; simp; omega)]
  exact ⟨om, T true ▸ (rel_iff a _ _ om w g).2 (k ▸ y)⟩
end LayoutChecks.Small
#print axioms LayoutChecks.Small.rel_small
#print axioms LayoutChecks.Small.relB_small
#print axioms LayoutChecks.Small.relC_small
#print axioms LayoutChecks.Small.table_shape
#print axioms LayoutChecks.Small.table_rel
