import FlatLedger.HonestRelease
/-! The frontier of the note tree: dE + dN words, a leaf and three numbers give the root and take appends. -/
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
namespace FlatLedger.Par
variable {W : Type} (P : Par W)

/-- Last written place n with its leaf x, left siblings br, current era and its count. -/
structure Front (W : Type) where
  n : ℕ
  x : W
  br : List W
  (β cnt : ℕ)
def empty : ℕ → W
  | 0 => P.zero
  | d+1 => P.h (.nd false (d+1) (empty d) (empty d))
def rise (f : Front W) : ℕ → W
  | 0 => f.x
  | d+1 => if f.n / 2 ^ d % 2 = 1 then P.h (.nd false (d+1) (f.br.getD d P.zero) (rise f d))
      else P.h (.nd false (d+1) (rise f d) (P.empty d))
def froot (f : Front W) : W := P.rise f (P.dE + P.dN)
def front0 : Front W := ⟨0, P.zero, [], 0, 0⟩
def push (f : Front W) (z : ℕ × P.Cm) : Front W :=
  let c := if z.1 = f.β then f.cnt else 0
  let p := z.1 * 2 ^ P.dN + c
  ⟨p, P.leaf z.2 z.1, (List.range (P.dE + P.dN)).map fun d =>
    if p / 2 ^ d = f.n / 2 ^ d then f.br.getD d P.zero else if p / 2 ^ d = f.n / 2 ^ d + 1 then P.rise f d else P.empty d,
    z.1, c + 1⟩

variable {P}
theorem tn_congr (tr : Bool) {lf lf' : ℕ → W} (d : ℕ) : ∀ p, (∀ q, q / 2 ^ d = p → lf q = lf' q) →
    P.tn tr lf d p = P.tn tr lf' d p := by
  induction d with
  | zero => intro p h; exact h p (by simp)
  | succ d ih =>
    intro p h
    have : ∀ q, q / 2 ^ (d + 1) = q / 2 ^ d / 2 := fun q => by rw [Nat.div_div_eq_div_mul, pow_succ]
    simp only [tn]
    rw [ih (2 * p) fun q e => h q (by rw [this]; omega), ih (2 * p + 1) fun q e => h q (by rw [this]; omega)]
theorem tn_zero (d : ℕ) : ∀ p, P.tn false (fun _ => P.zero) d p = P.empty d := by
  induction d with
  | zero => intro p; rfl
  | succ d ih => intro p; simp only [tn, empty, ih]
structure Edge (P : Par W) (lf : ℕ → W) (f : Front W) : Prop where
  x : lf f.n = f.x
  beyond : ∀ q, f.n < q → lf q = P.zero
  br : ∀ d < P.dE + P.dN, f.n / 2 ^ d % 2 = 1 → f.br.getD d P.zero = P.tn false lf d (f.n / 2 ^ d - 1)
theorem Edge.right {lf f} (h : Edge P lf f) {d p} (hp : f.n / 2 ^ d < p) : P.tn false lf d p = P.empty d := by
  rw [← tn_zero d p]
  refine tn_congr _ _ _ fun q e => h.beyond q ?_
  by_contra c
  have := Nat.div_le_div_right (c := 2 ^ d) (not_lt.mp c); omega
theorem Edge.rise {lf f} (h : Edge P lf f) (d : ℕ) : d ≤ P.dE + P.dN → P.rise f d = P.tn false lf d (f.n / 2 ^ d) := by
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
theorem Edge.push {lf f} (h : Edge P lf f) (z : ℕ × P.Cm) (le : f.n ≤ (P.push f z).n) :
    Edge P (Function.update lf (P.push f z).n (P.leaf z.2 z.1)) (P.push f z) := by
  refine ⟨Function.update_self .., fun q hq => ?_, fun d hd c => ?_⟩
  · rw [Function.update_of_ne (by omega)]; exact h.beyond q (by omega)
  · have e : (P.push f z).br.getD d P.zero = if (P.push f z).n / 2 ^ d = f.n / 2 ^ d then f.br.getD d P.zero
        else if (P.push f z).n / 2 ^ d = f.n / 2 ^ d + 1 then P.rise f d else P.empty d := by
      simp [Par.push, List.getD_eq_getElem?_getD, List.getElem?_range hd]
    have m := Nat.div_le_div_right (c := 2 ^ d) le
    rw [e, tn_congr false (lf' := lf) d _ fun q e => Function.update_of_ne (by rintro rfl; omega) _ _]
    split_ifs with c1 c2
    · rw [c1] at c ⊢; exact h.br d hd c
    · rw [c2, h.rise d hd.le]; rfl
    · exact (h.right (by omega)).symm

/-- The appended commitments with their eras. -/
def dated (ch : List P.Mined) : List (ℕ × P.Cm) := ch.flatMap fun x => x.f.cms.map (P.era x.t, ·)
def ofEra (nl : List (ℕ × P.Cm)) (β : ℕ) : List P.Cm := (nl.filter (·.1 = β)).map (·.2)
def lfOf (nl : List (ℕ × P.Cm)) (p : ℕ) : W :=
  ((ofEra nl (p / 2 ^ P.dN))[p % 2 ^ P.dN]?).elim P.zero (P.leaf · (p / 2 ^ P.dN))
theorem notes_dated (ch : List P.Mined) (β : ℕ) : notes ch β = ofEra (dated ch) β := by
  induction ch with
  | nil => rfl
  | cons x ch ih =>
    simp only [notes, ofEra, dated, List.flatMap_cons, List.filter_append, List.map_append] at ih ⊢
    rw [← ih]
    by_cases c : P.era x.t = β <;> simp [c, List.filter_map, Function.comp_def]
structure Keeps (nl : List (ℕ × P.Cm)) (f : Front W) : Prop where
  edge : Edge P (lfOf nl) f
  last : ∀ z ∈ nl, z.1 ≤ f.β
  cnt : f.cnt = (ofEra nl f.β).length
  n : f.n ≤ f.β * 2 ^ P.dN + f.cnt
  fit : f.cnt ≤ 2 ^ P.dN
theorem keeps0 : Keeps ([] : List (ℕ × P.Cm)) P.front0 :=
  ⟨⟨by simp [lfOf, ofEra, front0], by simp [lfOf, ofEra], by simp [front0]⟩, by simp, rfl, by simp [front0], by simp [front0]⟩
theorem Keeps.push {nl : List (ℕ × P.Cm)} {f} (h : Keeps nl f) (z : ℕ × P.Cm) (mono : f.β ≤ z.1)
    (fit : (ofEra (nl ++ [z]) z.1).length ≤ 2 ^ P.dN) : Keeps (nl ++ [z]) (P.push f z) := by
  have ap : ∀ β, ofEra (nl ++ [z]) β = if z.1 = β then ofEra nl β ++ [z.2] else ofEra nl β := fun β => by
    by_cases c : z.1 = β <;> simp [ofEra, c]
  have hc : (if z.1 = f.β then f.cnt else 0) = (ofEra nl z.1).length := by
    split_ifs with c
    · rw [c, h.cnt]
    · simp only [ofEra, List.length_map]
      rw [List.filter_eq_nil_iff.mpr]; · rfl
      intro y hy; have := h.last y hy; simp; omega
  have hn : (P.push f z).n = z.1 * 2 ^ P.dN + (ofEra nl z.1).length := by simp only [Par.push, hc]
  rw [ap, if_pos rfl, List.length_append, List.length_singleton] at fit
  have p2 : 0 < 2 ^ P.dN := by positivity
  have d1 : (P.push f z).n / 2 ^ P.dN = z.1 := by
    rw [hn, add_comm, Nat.add_mul_div_right _ _ p2, Nat.div_eq_of_lt (by omega), zero_add]
  have d2 : (P.push f z).n % 2 ^ P.dN = (ofEra nl z.1).length := by
    rw [hn, add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  have le : f.n ≤ (P.push f z).n := by
    have := h.n; have := h.fit; have := h.cnt
    rw [hn]
    rcases Nat.eq_or_lt_of_le mono with e | e
    · rw [← e]; omega
    · have := Nat.mul_le_mul_right (2 ^ P.dN) (Nat.succ_le_of_lt e); rw [Nat.succ_mul] at this; omega
  have up : lfOf (nl ++ [z]) = Function.update (lfOf nl) (P.push f z).n (P.leaf z.2 z.1) := by
    funext q
    by_cases c : q = (P.push f z).n
    · subst c; simp [lfOf, d1, d2, ap]
    · rw [Function.update_of_ne c]
      simp only [lfOf, ap]
      split_ifs with e
      · have ne : q % 2 ^ P.dN ≠ (ofEra nl (q / 2 ^ P.dN)).length := fun x => c (by
          rw [hn, e, ← x, mul_comm]; exact (Nat.div_add_mod _ _).symm)
        rcases lt_or_gt_of_ne ne with lt | lt
        · rw [List.getElem?_append_left lt]
        · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by omega)]
      · rfl
  refine ⟨up ▸ h.edge.push z le, fun y hy => ?_, ?_, ?_, ?_⟩
  · rcases List.mem_append.mp hy with hy | hy
    · exact (h.last y hy).trans mono
    · rw [List.mem_singleton.mp hy]; exact le_rfl
  · simp only [Par.push, hc, ap, if_true, List.length_append, List.length_singleton]
  · simp only [Par.push]; omega
  · simp only [Par.push, hc]; exact fit
theorem Keeps.pushAll (β : ℕ) (cs : List (ℕ × P.Cm)) (hcs : ∀ z ∈ cs, z.1 = β) : ∀ {nl : List (ℕ × P.Cm)} {f}, Keeps nl f →
    f.β ≤ β → (ofEra (nl ++ cs) β).length ≤ 2 ^ P.dN →
    Keeps (nl ++ cs) (cs.foldl P.push f) ∧ ((cs.foldl P.push f).β = f.β ∨ cs ≠ [] ∧ (cs.foldl P.push f).β = β) := by
  induction cs with
  | nil => intro nl f h _ _; simpa using h
  | cons z cs ih =>
    intro nl f h mono fit
    have e := hcs z List.mem_cons_self
    rw [List.append_cons] at fit ⊢
    have := ih (fun y hy => hcs y (List.mem_cons_of_mem _ hy)) (h.push z (e ▸ mono) (le_trans (by
      rw [e]; simp only [ofEra, List.filter_append (l₂ := cs), List.map_append, List.length_append]; omega) fit)) e.le fit
    exact ⟨this.1, Or.inr ⟨by simp, this.2.elim (fun x => x.trans e) (·.2)⟩⟩
theorem Keeps.root {ch : List P.Mined} {f} (h : Keeps (dated ch) f) (hβ : f.β + 1 < 2 ^ P.dE ∨ f.n = 0) :
    P.froot f = root ch := by
  have : f.n < 2 ^ (P.dE + P.dN) := by
    rcases hβ with c | c
    · have := h.n; have := h.fit
      have p2 : 0 < 2 ^ P.dN := by positivity
      rw [pow_add]; nlinarith
    · rw [c]; positivity
  rw [froot, h.edge.rise _ le_rfl, Nat.div_eq_of_lt this, Par.root]
  congr 1; funext p; simp only [lfOf, nleaf, notes_dated]
end FlatLedger.Par
