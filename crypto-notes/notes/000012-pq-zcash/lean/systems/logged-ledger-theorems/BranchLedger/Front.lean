import BranchLedger.Steps
/-! The frontier at any depth D; a frontier of a tree that is not full serves every greater depth. -/
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
namespace BranchLedgers.Par
variable {W : Type} (P : Par W)

/-- Last written place n with its leaf x, left siblings br. -/
structure Front (W : Type) where
  n : ℕ
  x : W
  br : List W
def empty : ℕ → W
  | 0 => P.zero
  | d+1 => P.h (.nd 0 (d+1) (empty d) (empty d))
def rise (f : Front W) : ℕ → W
  | 0 => f.x
  | d+1 => if f.n / 2 ^ d % 2 = 1 then P.h (.nd 0 (d+1) (f.br.getD d P.zero) (rise f d))
      else P.h (.nd 0 (d+1) (rise f d) (P.empty d))
def front0 : Front W := ⟨0, P.zero, []⟩
def put (D : ℕ) (f : Front W) (p : ℕ) (w : W) : Front W :=
  ⟨p, w, (List.range D).map fun d =>
    if p / 2 ^ d = f.n / 2 ^ d then f.br.getD d P.zero else if p / 2 ^ d = f.n / 2 ^ d + 1 then P.rise f d else P.empty d⟩
def push (D : ℕ) (f : Front W) (p : ℕ) (w : W) : Front W := if p < 2 ^ D then P.put D f p w else f

variable {P} {D : ℕ}
theorem tn_congr (tr : Fin 3) {lf lf' : ℕ → W} (d : ℕ) : ∀ p, (∀ q, q / 2 ^ d = p → lf q = lf' q) →
    P.tn tr lf d p = P.tn tr lf' d p := by
  induction d with
  | zero => intro p h; exact h p (by simp)
  | succ d ih =>
    intro p h
    have : ∀ q, q / 2 ^ (d + 1) = q / 2 ^ d / 2 := fun q => by rw [Nat.div_div_eq_div_mul, pow_succ]
    simp only [tn]
    rw [ih (2 * p) fun q e => h q (by rw [this]; omega), ih (2 * p + 1) fun q e => h q (by rw [this]; omega)]
theorem tn_zero (d : ℕ) : ∀ p, P.tn 0 (fun _ => P.zero) d p = P.empty d := by
  induction d with
  | zero => intro p; rfl
  | succ d ih => intro p; simp only [tn, empty, ih]
structure Edge (P : Par W) (D : ℕ) (lf : ℕ → W) (f : Front W) : Prop where
  x : lf f.n = f.x
  beyond : ∀ q, f.n < q → lf q = P.zero
  br : ∀ d < D, f.n / 2 ^ d % 2 = 1 → f.br.getD d P.zero = P.tn 0 lf d (f.n / 2 ^ d - 1)
theorem Edge.right {lf f} (h : Edge P D lf f) {d p} (hp : f.n / 2 ^ d < p) : P.tn 0 lf d p = P.empty d := by
  rw [← tn_zero d p]
  refine tn_congr _ _ _ fun q e => h.beyond q ?_
  by_contra c
  have := Nat.div_le_div_right (c := 2 ^ d) (not_lt.mp c); omega
theorem Edge.rise {lf f} (h : Edge P D lf f) (d : ℕ) : d ≤ D → P.rise f d = P.tn 0 lf d (f.n / 2 ^ d) := by
  induction d with
  | zero => intro _; simp [Par.rise, tn, h.x]
  | succ d ih =>
    intro hd
    have e : f.n / 2 ^ (d + 1) = f.n / 2 ^ d / 2 := by rw [Nat.div_div_eq_div_mul, pow_succ]
    simp only [Par.rise, tn, e]
    split_ifs with c
    · rw [h.br d (by omega) c, ih (by omega), show 2 * (f.n / 2 ^ d / 2) = f.n / 2 ^ d - 1 by omega,
        Nat.sub_add_cancel (Nat.pos_of_ne_zero fun h0 => by rw [h0] at c; simp at c)]
    · rw [ih (by omega), show 2 * (f.n / 2 ^ d / 2) = f.n / 2 ^ d by omega, h.right (Nat.lt_succ_self _)]
theorem Edge.push {lf f} (h : Edge P D lf f) (p w) (le : f.n ≤ (P.put D f p w).n) :
    Edge P D (Function.update lf (P.put D f p w).n w) (P.put D f p w) := by
  refine ⟨Function.update_self .., fun q hq => ?_, fun d hd c => ?_⟩
  · rw [Function.update_of_ne (by omega)]; exact h.beyond q (by omega)
  · have e : (P.put D f p w).br.getD d P.zero = if (P.put D f p w).n / 2 ^ d = f.n / 2 ^ d then f.br.getD d P.zero
        else if (P.put D f p w).n / 2 ^ d = f.n / 2 ^ d + 1 then P.rise f d else P.empty d := by
      simp [Par.put, List.getD_eq_getElem?_getD, List.getElem?_range hd]
    have m := Nat.div_le_div_right (c := 2 ^ d) le
    rw [e, tn_congr 0 (lf' := lf) d _ fun q e => Function.update_of_ne (fun x => by rw [x] at e; omega) _ _]
    split_ifs with c1 c2
    · rw [c1] at c ⊢; exact h.br d hd c
    · rw [c2, h.rise d hd.le]; rfl
    · exact (h.right (by omega)).symm

variable (P) in
def trunc (g : ℕ → W) (n p : ℕ) : W := if p < n then g p else P.zero
/-- f stands for the first n leaves of g. -/
structure Keeps (D : ℕ) (g : ℕ → W) (n : ℕ) (f : Front W) : Prop where
  edge : Edge P D (P.trunc g (min n (2 ^ D))) f
  le : f.n ≤ n
  lt : f.n < 2 ^ D
theorem keeps0 (g) : Keeps (P := P) D g 0 P.front0 :=
  ⟨⟨by simp [trunc, front0], by simp [trunc], by simp [front0]⟩, le_rfl, by simp [front0]⟩
theorem Keeps.congr {g g' n f} (h : Keeps (P := P) D g n f) (e : ∀ p < n, g p = g' p) : Keeps (P := P) D g' n f :=
  ⟨(funext fun p => by unfold trunc; split_ifs; exacts [e p (by omega), rfl] :
    P.trunc g (min n (2 ^ D)) = P.trunc g' (min n (2 ^ D))) ▸ h.edge, h.le, h.lt⟩
theorem Keeps.push {g n f} (h : Keeps (P := P) D g n f) : Keeps (P := P) D g (n + 1) (P.push D f n (g n)) := by
  unfold Par.push; split_ifs with c
  · refine ⟨?_, Nat.le_succ _, c⟩
    convert h.edge.push n (g n) h.le using 1
    funext p
    by_cases e : p = n
    · subst e; simp [trunc, put, c]
    · rw [Function.update_of_ne (show p ≠ (P.put D f n (g n)).n from e)]; unfold trunc; congr 1; simp only [eq_iff_iff]; omega
  · exact ⟨(by omega : min n (2 ^ D) = min (n + 1) (2 ^ D)) ▸ h.edge, h.le.trans (Nat.le_succ _), h.lt⟩
theorem Keeps.many {g n f} (h : Keeps (P := P) D g n f) (w : ℕ → W) (k : ℕ) (e : ∀ i < k, w i = g (n + i)) :
    Keeps (P := P) D g (n + k) ((List.range k).foldl (fun f i => P.push D f (n + i) (w i)) f) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, e k (by omega)]
    exact (ih fun i hi => e i (by omega)).push
theorem Keeps.root {ch : List P.Mined} {ms l f} (h : Keeps (P := P) D (leafAt ch ms) (l * 2 ^ P.dP) f) :
    P.rise f D = P.tn 0 (nleaf ch ms l) D 0 := by
  rw [h.edge.rise _ le_rfl, Nat.div_eq_of_lt h.lt]
  refine tn_congr _ _ _ fun q e => ?_
  have := (Nat.div_eq_zero_iff_lt (by positivity)).mp e
  unfold trunc nleaf; congr 1; simp only [eq_iff_iff]; omega
/-- Heights count from leaves. -/
theorem Keeps.grow {g n f D'} (h : Keeps (P := P) D g n f) (le : D ≤ D') (fit : D < D' → n ≤ 2 ^ D) : Keeps (P := P) D' g n f := by
  rcases le.eq_or_lt with rfl | lt
  · exact h
  have p := Nat.pow_le_pow_right two_pos le
  have := h.edge
  rw [show min n (2 ^ D) = min n (2 ^ D') by have := fit lt; omega] at this
  refine ⟨⟨this.x, this.beyond, fun d _ c => this.br d (by_contra fun n => ?_) c⟩, h.le, h.lt.trans_le p⟩
  rw [Nat.div_eq_of_lt (h.lt.trans_le (Nat.pow_le_pow_right two_pos (not_lt.mp n)))] at c; cases c
theorem load_pre (ch : List P.Mined) (l t : ℕ) : load (pre ch l) t ≤ load ch t :=
  ((List.filter_sublist.filter _).map _).sum_le_sum fun _ _ => Nat.zero_le _
theorem pre_append {len l : ℕ} (ch B : List P.Mined) (hl : l ≤ len) (h : ∀ x ∈ B, x.t = len) : pre (ch ++ B) l = pre ch l := by
  rw [pre, List.filter_append, (List.filter_eq_nil_iff (l := B)).mpr, List.append_nil, pre]
  intro x hx; have := h x hx; simp; omega

/-- Two chains with the same blocks below l. -/
def Same (l : ℕ) (ch ch' : List P.Mined) (ms ms' : List P.Mint) : Prop := ∀ t < l,
  ch.filter (·.t = t) = ch'.filter (·.t = t) ∧ ms.filter (·.t + P.mat = t) = ms'.filter (·.t + P.mat = t)
theorem Same.leaf {l ch ch' ms ms'} (h : Same (P := P) l ch ch' ms ms') {l'} (le : l' ≤ l) :
    ∀ p < l' * 2 ^ P.dP, leafAt ch ms p = leafAt ch' ms' p := fun p hp => by
  have := h _ (((Nat.div_lt_iff_lt_mul (by positivity)).mpr hp).trans_le le)
  rw [leafAt, leafAt, born, born, this.1, this.2]
theorem Same.root {l ch ch' ms ms'} (h : Same (P := P) l ch ch' ms ms') {l'} (le : l' ≤ l) :
    P.tn 0 (nleaf ch ms l') D 0 = P.tn 0 (nleaf ch' ms' l') D 0 :=
  tn_congr _ _ _ fun p _ => by unfold nleaf; split_ifs with c; exacts [h.leaf le p c, rfl]
theorem same_pre (ch : List P.Mined) (ms : List P.Mint) (l) : Same l (pre ch l) ch (ms.filter (·.t < l)) ms := fun t ht => by
  rw [pre, List.filter_filter, List.filter_filter]
  constructor <;> exact List.filter_congr fun x _ => by simp; omega
theorem same_append (ch B : List P.Mined) (ms N : List P.Mint) {l} (h : ∀ x ∈ B, x.t = l) (h' : ∀ m ∈ N, m.t = l) :
    Same l (ch ++ B) ch (ms ++ N) ms := fun t ht => by
  rw [List.filter_append, List.filter_append, (List.filter_eq_nil_iff (l := B)).mpr fun x hx => by
    have := h x hx; simp; omega, (List.filter_eq_nil_iff (l := N)).mpr fun x hx => by have := h' x hx; simp; omega,
    List.append_nil, List.append_nil]
  exact ⟨rfl, rfl⟩
end BranchLedgers.Par
