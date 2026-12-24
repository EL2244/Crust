import CommitFirst.ExecutableFront
import CircuitAlgebra.RowAlgebra
/-! The pull-back and the weight lists of the executable front are transposes of the dump's forms. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.deprecated false
namespace CommitFirst
open TowerField RowChecker CompiledCircuits LayoutChecks Finset
variable {E : Type} [CommRing E] (b : ByteArray) (B : DB) (Cn : ℕ)
def tE (a : Bool) : E := if a then 1 else 0
lemma lsum (n) (f : ℕ → E) : ((List.range n).map f).sum = ∑ i ∈ range n, f i := (sum_range_eq_list n f).symm
  where sum_range_eq_list (n) (f : ℕ → E) : ∑ i ∈ range n, f i = ((List.range n).map f).sum := rfl
lemma dotB_eq (f : ℕ → E) (x) : dotB f x = ∑ z ∈ range 64, f z * tE (x.getLsbD z) := by
  rw [dotB, lsum]; exact sum_congr rfl fun z _ => by cases x.getLsbD z <;> simp [tE]
lemma dotB_zero (f : ℕ → E) : dotB f 0#64 = 0 := by simp [dotB_eq, tE]
lemma sum_blk (f : ℕ → E) (m) : ∀ n, ∑ j ∈ range (m * n), f j = ∑ k ∈ range n, ∑ z ∈ range m, f (m * k + z)
  | 0 => by simp
  | n + 1 => by rw [Nat.mul_succ, sum_range_add, sum_range_succ, sum_blk f m n]
lemma tE_and (p q) : (tE (p && q) : E) = tE p * tE q := by cases p <;> simp [tE]
lemma tE_dec (P : Prop) [Decidable P] (q) : (tE (decide P && q) : E) = if P then tE q else 0 := by
  split_ifs <;> simp [*, tE]
def sumA (val : ℕ → E) (a : Array E) (m : ℕ) : E := ∑ c ∈ range m, a.getD c 0 * val c
lemma addA_get (a : Array E) {i} (h : i < a.size) (x c) : (addA a i x).getD c 0 = a.getD c 0 + if c = i then x else 0 := by
  simp only [addA, Array.getD_eq_getD_getElem?, Array.getElem?_modify]
  by_cases k : i = c
  · subst k; simp [h]
  · simp [k, Ne.symm k]
@[simp] lemma addA_size (a : Array E) (i x) : (addA a i x).size = a.size := Array.size_modify
lemma sumA_add (val : ℕ → E) (a : Array E) {i m} (h : i < m) (h' : m ≤ a.size) (x) :
    sumA val (addA a i x) m = sumA val a m + x * val i := by
  simp only [sumA, addA_get a (h.trans_le h'), add_mul, sum_add_distrib, ite_mul, zero_mul, sum_ite_eq', mem_range, h, if_true]
lemma apA_get (rw tt : ℕ → E) (T) (row) : (apA rw tt T).getD row 0 =
    (T.map fun e => if row = e.2.1 % 1024 then tt (e.2.1 / 1024) * (rw e.1 * e.2.2) else 0).sum := by
  have : ∀ (T : List (ℕ × ℕ × E)) (a : Array E), a.size = 1024 → (T.foldl (fun a e => addA a (e.2.1 % 1024)
      (tt (e.2.1 / 1024) * (rw e.1 * e.2.2))) a).getD row 0 = a.getD row 0 +
      (T.map fun e => if row = e.2.1 % 1024 then tt (e.2.1 / 1024) * (rw e.1 * e.2.2) else 0).sum := fun T => by
    induction T with
    | nil => simp
    | cons e T ih => intro a h; rw [List.foldl_cons, ih _ (by simpa), addA_get _ (by omega), add_assoc]; rfl
  rw [apA, this _ _ (by simp)]
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_replicate]
  split <;> simp
variable (h2 : (2 : E) = 0)
include h2
lemma tE_xor (p q) : (tE (p ^^ q) : E) = tE p + tE q := by
  cases p <;> cases q <;> simp [tE, one_add_one_eq_two, h2]
lemma tE_xr (f : ℕ → Bool) (n) : (tE (xr ((List.range n).map f)) : E) = ∑ i ∈ range n, tE (f i) := by
  have : ∀ l : List ℕ, (tE (xr (l.map f)) : E) = (l.map fun i => tE (f i)).sum := fun l => by
    induction l with
    | nil => rfl
    | cons x l ih => rw [List.map_cons, List.map_cons, List.sum_cons, ← ih, ← tE_xor h2]; rfl
  exact this _
lemma dotB_xor (f : ℕ → E) (x y) : dotB f (x ^^^ y) = dotB f x + dotB f y := by
  simp only [dotB_eq, BitVec.getLsbD_xor, tE_xor h2, mul_add, sum_add_distrib]
variable (W : ℕ → K)
lemma back_ok : ∀ i (a : Array E), 21249 + i ≤ a.size → sumA (fun c => tE (nodeF b B.d W c)) (back b B i a) 21249 =
    sumA (fun c => tE (nodeF b B.d W c)) a (21249 + i)
  | 0, _, _ => rfl
  | i + 1, a, h => by
    have g : ∀ (a : Array E) k s, 21249 + i ≤ a.size → 21249 + i ≤ (if k < 21249 + i then addA a k s else a).size ∧
        sumA (fun c => tE (nodeF b B.d W c)) (if k < 21249 + i then addA a k s else a) (21249 + i) =
        sumA (fun c => tE (nodeF b B.d W c)) a (21249 + i) + s * tE (if k < 21249 + i then nodeF b B.d W k else false) :=
      fun a k s h => by
        split_ifs with c
        exacts [⟨by simpa, sumA_add _ _ c h _⟩, ⟨h, by simp [tE]⟩]
    have h0 : 21249 + i ≤ a.size := by omega
    rw [back, back_ok i _ (g _ _ _ (g _ _ _ (g _ _ _ h0).1).1).1, (g _ _ _ (g _ _ _ (g _ _ _ h0).1).1).2,
      (g _ _ _ (g _ _ _ h0).1).2, (g _ _ _ h0).2, ← add_assoc 21249, sumA, sumA, sum_range_succ _ (21249 + i)]
    conv_rhs => rw [nodeF, if_neg (by omega), if_neg (by omega)]
    simp only [tE_xor h2]
    ring
/-- the share of row u -/
def dw (w : ℕ → ℕ → E) (u : ℕ) (x : K) : E := if u < 63 ∨ 128 ≤ u ∧ u < 247 then dotB (w u) x else 0
theorem pull_ok (hg : ∀ p < 12224, ∀ k < 4, dg b B.d 0 k p ≤ 21248 + nN b B) (wa wb wc thp : ℕ → E) :
    ∑ p ∈ range 12224, (wa p * tE (frm b B.d W 0 p) + wb p * tE (frm b B.d W 1 p) + wc p * tE (frm b B.d W 2 p)) =
    ∑ u ∈ range 256, dw (wN b B (pullA b B wa wb wc) thp) u (W u) := by
  have f : ∀ (l : List ℕ) (a : Array E), (∀ p ∈ l, p < 12224) → a.size = 21249 + nN b B →
      let a' := l.foldl (fun a p =>
        addA (addA (addA (addA a (dg b B.d 0 0 p) (wa p)) (dg b B.d 0 1 p) (wb p)) (dg b B.d 0 2 p) (wc p))
        (dg b B.d 0 3 p) (wa p + wb p + wc p)) a
      a'.size = 21249 + nN b B ∧ sumA (fun c => tE (nodeF b B.d W c)) a' (21249 + nN b B) =
        sumA (fun c => tE (nodeF b B.d W c)) a (21249 + nN b B) + (l.map fun p => wa p * tE (frm b B.d W 0 p) +
          wb p * tE (frm b B.d W 1 p) + wc p * tE (frm b B.d W 2 p)).sum := fun l => by
    induction l with
    | nil => intro a _ h; exact ⟨h, by simp⟩
    | cons p l ih =>
      intro a m h
      have := ih _ (fun q k => m q (by simp [k])) (show (addA (addA (addA (addA a (dg b B.d 0 0 p) (wa p)) (dg b B.d 0 1 p) (wb p)) (dg b B.d 0 2 p) (wc p))
        (dg b B.d 0 3 p) (wa p + wb p + wc p)).size = _ by simpa)
      have g : ∀ k < 4, dg b B.d 0 k p < 21249 + nN b B := fun k hk => by have := hg p (m p (by simp)) k hk; omega
      refine ⟨this.1, this.2.trans ?_⟩
      rw [sumA_add _ _ (g 3 (by omega)) (by simp [h]), sumA_add _ _ (g 2 (by omega)) (by simp [h]),
        sumA_add _ _ (g 1 (by omega)) (by simp [h]), sumA_add _ _ (g 0 (by omega)) h.ge]
      simp only [List.map_cons, List.sum_cons, frm, tE_xor h2]
      ring
  obtain ⟨f1, f2⟩ := f (List.range 12224) (Array.replicate _ 0) (fun p => List.mem_range.1) Array.size_replicate
  rw [← back_ok b B h2 W _ _ f1.ge, lsum, show sumA _ (Array.replicate _ (0 : E)) _ = 0 from sum_eq_zero fun c m => by
    simp [mem_range.1 m], zero_add] at f2
  rw [← f2, ← pullA]
  generalize pullA b B wa wb wc = a
  clear f f1 f2
  rw [sumA, show 21249 = 4097 + 17152 from rfl, sum_range_add, sum_eq_zero fun c m => by
    rw [nodeF, if_pos (by have := mem_range.1 m; omega)]; exact mul_zero _, zero_add,
    sum_congr rfl (g := fun j => bw a j * tE (bitF b B.d W j)) fun j m => by
      have := mem_range.1 m
      rw [nodeF, if_neg (by omega), if_pos (by omega), bw, if_pos this, Nat.add_sub_cancel_left]]
  simp only [bitF, tE_xor h2, tE_xr h2, tE_dec, mul_add, sum_add_distrib, mul_sum]
  rw [sum_comm, sum_congr rfl (g := fun i => bw a (6400 + wd b (B.d.o + i)) * tE ((W (cw (i / 64))).getLsbD (i % 64))) fun i _ => by
    simp only [mul_ite, mul_zero, sum_ite_eq, mem_range]
    split_ifs with c
    exacts [rfl, by rw [bw, if_neg c, zero_mul]], show 10432 = 64 * 163 from rfl, show 17152 = 64 * 268 from rfl, sum_blk, sum_blk,
    ← sum_filter_add_sum_filter_not (range 256) fun u => u < 44 ∨ 128 ≤ u ∧ u < 247]
  have e : ∀ k, ∀ z ∈ range 64, (64 * k + z) / 64 = k ∧ (64 * k + z) % 64 = z := fun k z m => by
    have := mem_range.1 m; omega
  congr 1
  · refine sum_nbij' cw icw (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) fun k m => ?_
    have : (cw k < 44 ∨ 128 ≤ cw k ∧ cw k < 247) ∧ icw (cw k) = k := by
      have := mem_range.1 m; unfold cw icw; split_ifs <;> omega
    rw [dw, if_pos (by omega), dotB_eq]
    exact sum_congr rfl fun z m => by rw [wN, if_pos this.1, this.2, (e k z m).1, (e k z m).2]
  · rw [← sum_filter_of_ne (p := fun k => 44 ≤ k ∧ k < 71 ∧ vwd k < 64) fun k _ n => by_contra fun c => n
      (sum_eq_zero fun z m => by rw [(e k z m).1, if_neg c, mul_zero]),
      ← sum_filter_of_ne (s := filter _ (range 256)) (p := (· < 63)) fun u m n => by_contra fun c => n
        (by rw [dw, if_neg (by have := (mem_filter.1 m).2; omega)])]
    refine sum_nbij' vwd ivw (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) fun k m => ?_
    have : (44 ≤ vwd k ∧ vwd k < 63) ∧ ivw (vwd k) = k := by revert k; decide +kernel
    rw [dw, if_pos (by omega), dotB_eq]
    exact sum_congr rfl fun z n => by
      rw [(e k z n).1, (e k z n).2, if_pos (mem_filter.1 m).2, wN, if_neg (by omega), if_pos this.1.2, this.2]

omit h2 in
/-- sums over a list sorted into (I, u) -/
lemma sum_key {α : Type} (v : ℕ → K) (φ : ℕ → ℕ → T → E) (z : ∀ I u, φ I u T.zero = 0)
    (ad : ∀ I u s t, φ I u (fadd s t) = φ I u s + φ I u t) (n m : ℕ) (f : ℕ → ℕ → α → Lc) (g : α → E) : ∀ l : List α,
    (∀ x ∈ l, ∑ I ∈ range n, ∑ u ∈ range m, φ I u (lcv v (f I u x)) = g x) →
    ∑ I ∈ range n, ∑ u ∈ range m, φ I u (lcv v (l.flatMap (f I u))) = (l.map g).sum
  | [], _ => by simp [z]
  | x :: l, h => by
    simp only [List.flatMap_cons, lcv_append, ad, sum_add_distrib, List.map_cons, List.sum_cons]
    rw [h x (by simp), sum_key v φ z ad n m f g l fun y k => h y (by simp [k])]
omit h2 in
lemma filt {α β : Type} (p : α → Bool) (f : α → β) : ∀ l : List α, (l.filter p).map f = l.flatMap fun x => if p x then [f x] else []
  | [] => rfl
  | x :: l => by rw [List.filter_cons, List.flatMap_cons, ← filt p f l]; split <;> rfl
lemma sum_filt {α : Type} (v : ℕ → K) (eq : ℕ → E) (w) {n} (he : ∀ I, n ≤ I → eq I = 0) (kI ku : α → ℕ) (f : α → ℕ × T) (l : List α) :
    ∑ I ∈ range n, ∑ u ∈ range 256, eq I * dw w u (lcv v ((l.filter fun x => kI x = I ∧ ku x = u).map f)).c0 =
    (l.map fun x => eq (kI x) * dw w (ku x) (kmul (f x).2.c0 (v (f x).1))).sum := by
  simp only [filt]
  refine sum_key v (fun I u t => eq I * dw w u t.c0) (by simp [dw, T.zero, dotB_zero]) (fun I u s t => ?_) _ _ _ _ _ fun x _ => ?_
  · unfold dw; split_ifs; exacts [by rw [← mul_add, ← dotB_xor h2]; rfl, by simp]
  rw [sum_congr rfl (g := fun I => if kI x = I then eq I * dw w (ku x) (kmul (f x).2.c0 (v (f x).1)) else 0) fun I _ => ?_]
  · rw [sum_ite_eq]; split_ifs with c
    exacts [rfl, by rw [he _ (by simpa using c), zero_mul]]
  have z : ∀ u, dw w u (lcv v []).c0 = 0 := by simp [dw, T.zero, dotB_zero]
  split_ifs with c
  · rw [sum_congr rfl (g := fun u => if ku x = u then eq I * dw w u (kmul (f x).2.c0 (v (f x).1)) else 0) fun u _ => ?_]
    · rw [sum_ite_eq]; split_ifs with c
      exacts [rfl, by rw [dw, if_neg (by rw [mem_range] at c; omega), mul_zero]]
    split_ifs with p r r
    · simp [lcv, fadd, fmul, T.zero]
    · simp [r] at p
    · simp [r, c] at p
    · rw [z, mul_zero]
  · exact sum_eq_zero fun u _ => by rw [if_neg (by simp [c]), z, mul_zero]
end CommitFirst
#print axioms CommitFirst.pull_ok
