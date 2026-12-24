import ForgeryReduction
import Mathlib.Tactic
open Finset Walk
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
namespace SkipHypertree
abbrev Dg := Fin 4

/-- running sum of the gaps e j + 1 in 1..4 -/
def ps (e : ℕ → Dg) (i : ℕ) : ℕ := ∑ j ∈ range i, ((e j).val + 1)
lemma ps_succ (e i) : ps e (i+1) = ps e i + (e i).val + 1 := by simp [ps, sum_range_succ, add_assoc]
lemma ps_mono (e) : StrictMono (ps e) := strictMono_nat_of_lt_succ fun i => by rw [ps_succ]; omega

/-- if every node of d is opened by e, the strings are equal -/
theorem skip_sets (v : ℕ) (d e : ℕ → Dg) (h : ∀ i ≤ v, ∃ j ≤ v, ps e j = ps d i) :
    ∀ i < v, d i = e i := by
  choose! g g1 g2 using h
  have lt : ∀ i < v, g i < g (i+1) := fun i hi => (ps_mono e).lt_iff_lt.1 (by
    rw [g2 i hi.le, g2 (i+1) hi]; exact ps_mono d (by omega))
  have a : ∀ k i, i + k ≤ v → g i + k ≤ g (i+k) := by
    intro k; induction k with
    | zero => simp
    | succ k ih => intro i h; have := ih i (by omega); have := lt (i+k) (by omega); rw [← add_assoc i]; omega
  have id : ∀ i ≤ v, g i = i := fun i hi => by
    have h1 := a i 0 (by omega); have h2 := a (v-i) i (by omega); have := g1 v le_rfl
    rw [show i + (v-i) = v by omega] at h2; rw [zero_add] at h1; omega
  intro i hi
  have h1 := g2 i hi.le; have h2 := g2 (i+1) hi
  rw [id i hi.le] at h1; rw [id (i+1) hi, ps_succ, ps_succ] at h2
  exact Fin.ext (by omega)

/-- node address = tweak -/
inductive Nd (n : ℕ)
  | sel (k : ℕ) (l : List Dg)
  | lad (k : ℕ) (l : List Dg) (p : ℕ)
  | bot (l : List Dg) (a : Addr Dg n)

structure Par (n : ℕ) (X Lab O : Type) where
  D : ℕ                -- upper segments
  s : ℕ → ℕ            -- selector levels
  v : ℕ
  N : ℕ
  w : ℕ
  ok : ℕ → Dg → Bool   -- index mask: digit d is used at selector position m
  H : Nd n → X → (Dg → Lab) → O
  lab : O → Lab
  c0 : Lab             -- padding label
  z : Dg → Lab         -- last block of the bottom
  dig : O → ℕ → Dg
  zero : O → Prop

variable {n : ℕ} {X Lab O : Type} (P : Par n X Lab O) (x : Nd n → X)

def ly (k : ℕ) (l : List Dg) (p : ℕ) : Lab :=
  if p ≤ P.N then P.lab (P.H (.lad k l p) (x (.lad k l p)) fun d => ly k l (p + d.val + 1)) else P.c0
termination_by P.N + 1 - p
decreasing_by omega

def sy (k : ℕ) : ℕ → List Dg → Lab
  | 0, l => ly P x k l 0
  | r+1, l => P.lab (P.H (.sel k l) (x (.sel k l)) fun d => if P.ok l.length d then sy k r (l ++ [d]) else P.c0)

def off (k : ℕ) : ℕ := ∑ j ∈ range k, P.s j
def pre (I : ℕ → Dg) (m : ℕ) : List Dg := (List.range m).map I

/-- honest block -/
def hB : Nd n → Dg → Lab
  | .sel k l => fun d => if P.ok l.length d then sy P x k (off P (k+1) - l.length - 1) (l ++ [d]) else P.c0
  | .lad k l p => fun d => ly P x k l (p + d.val + 1)
  | .bot l a => hblk (fun a y B => P.lab (P.H (.bot l a) y B)) (fun a => x (.bot l a)) P.z 0 P.w a
def hout (u : Nd n) : O := P.H u (x u) (hB P x u)

def head (k : ℕ) (l : List Dg) : Nd n := if k < P.D then .sel k l else .bot l (0, fun _ => none)

/-- routing data: index digits and bottom digits (from the digest), ladder digits -/
structure Rt (n : ℕ) where
  I : ℕ → Dg
  y : Fin n → Dg
  e : ℕ → ℕ → Dg

def nd (R : Rt n) (k r : ℕ) : Nd n :=
  if k < P.D then
    (if r < P.s k then .sel k (pre R.I (off P k + r))
     else .lad k (pre R.I (off P (k+1))) (ps (R.e k) (r - P.s k)))
  else .bot (pre R.I (off P k)) (addr 0 P.w r R.y)
def dg (R : Rt n) (k r : ℕ) : Dg :=
  if k < P.D then (if r < P.s k then R.I (off P k + r) else R.e k (r - P.s k))
  else if h : r < n then R.y ⟨r, h⟩ else 0
def len (k : ℕ) : ℕ := if k < P.D then P.s k + P.v else n

lemma nd_zero (hs : ∀ k, 0 < P.s k) (R k) : nd P R k 0 = head P k (pre R.I (off P k)) := by
  unfold nd head; split_ifs with a b
  · rfl
  · exact absurd (hs k) b
  · simp [addr]

lemma edge (R : Rt n) (k r) (hr : r < len P k) (hN : k < P.D → ps (R.e k) P.v ≤ P.N)
    (hI : k < P.D → r < P.s k → P.ok (off P k + r) (R.I (off P k + r))) :
    hB P x (nd P R k r) (dg P R k r) = P.lab (hout P x (nd P R k (r+1))) := by
  have o : off P (k+1) = off P k + P.s k := sum_range_succ _ _
  have pl : ∀ m, (pre R.I m).length = m := fun m => by simp [pre]
  have pp : ∀ m, pre R.I m ++ [R.I m] = pre R.I (m+1) := fun m => by simp [pre, List.range_succ]
  unfold len at hr; unfold nd dg
  by_cases a : k < P.D
  · simp only [if_pos a] at hr ⊢
    by_cases b : r < P.s k
    · simp only [if_pos b]
      by_cases c : r + 1 < P.s k
      · simp only [if_pos c, hout, hB, pl, pp, hI a b, if_true]
        rw [show off P (k+1) - (off P k + r) - 1 = (off P (k+1) - (off P k + (r+1)) - 1) + 1 by omega, sy, pl]
        rfl
      · simp only [if_neg c, hout, hB, pl, pp, hI a b, if_true]
        rw [show off P (k+1) - (off P k + r) - 1 = 0 by omega, sy, ly, if_pos (Nat.zero_le _),
          show r + 1 - P.s k = 0 by omega, show off P k + r + 1 = off P (k+1) by omega]
        rfl
    · have c : ¬ r + 1 < P.s k := by omega
      simp only [if_neg b, if_neg c, hout, hB]
      have := (ps_mono (R.e k)).monotone (show r - P.s k + 1 ≤ P.v by omega)
      rw [show r + 1 - P.s k = r - P.s k + 1 by omega, ← ps_succ, ly, if_pos (this.trans (hN a))]
  · simp only [if_neg a] at hr ⊢
    simp only [dif_pos hr, hout, hB]
    exact hblk_child _ _ _ _ _ R.y ⟨r, hr⟩

variable (R : Rt n) (sx : ℕ → ℕ → X) (sB : ℕ → ℕ → Dg → Lab)
def out (k r : ℕ) : O := P.H (nd P R k r) (sx k r) (sB k r)

def Accept (root : Lab) : Prop :=
  P.lab (out P R sx sB 0 0) = root ∧
  (∀ k ≤ P.D, ∀ r < len P k, P.lab (out P R sx sB k (r+1)) = sB k r (dg P R k r)) ∧
  (∀ k < P.D, P.zero (out P R sx sB (k+1) 0) ∧ ps (R.e k) P.v ≤ P.N ∧
    ∀ j < P.v, R.e k j = P.dig (out P R sx sB (k+1) 0) j) ∧
  ∀ k < P.D, ∀ r < P.s k, P.ok (off P k + r) (R.I (off P k + r))

def root : Lab := P.lab (hout P x (head P 0 []))
def Hon (k r : ℕ) : Prop := sx k r = x (nd P R k r) ∧ sB k r = hB P x (nd P R k r)
def SPre (k r : ℕ) : Prop :=
  ¬ Hon P x R sx sB k r ∧ P.lab (out P R sx sB k r) = P.lab (hout P x (nd P R k r))
def Valid (o : O) : Prop := P.zero o ∧ ps (P.dig o) P.v ≤ P.N
def LinkHit (k : ℕ) : Prop :=
  ¬ Hon P x R sx sB (k+1) 0 ∧ P.zero (out P R sx sB (k+1) 0) ∧ Valid P (hout P x (nd P R (k+1) 0)) ∧
  ∀ j < P.v, P.dig (out P R sx sB (k+1) 0) j = P.dig (hout P x (nd P R (k+1) 0)) j
/-- on the honest pattern of ladder (k, l), which is empty if the head below has no valid output -/
def OpenUp (k : ℕ) (l : List Dg) (p : ℕ) : Prop :=
  Valid P (hout P x (head P (k+1) l)) ∧ ∃ j ≤ P.v, ps (P.dig (hout P x (head P (k+1) l))) j = p

/-- whole-tree completeness, given that the honest counters make the heads valid -/
theorem correctness (hs : ∀ k, 0 < P.s k)
    (hk : ∀ k < P.D, ∀ r < P.s k, P.ok (off P k + r) (R.I (off P k + r)))
    (hv : ∀ k < P.D, P.zero (hout P x (nd P R (k+1) 0)) ∧ ps (R.e k) P.v ≤ P.N ∧
      ∀ j < P.v, R.e k j = P.dig (hout P x (nd P R (k+1) 0)) j) :
    Accept P R (fun k r => x (nd P R k r)) (fun k r => hB P x (nd P R k r)) (root P x) := by
  refine ⟨?_, fun k _ r hr => (edge P x R k r hr (fun a => (hv k a).2.1) fun a => hk k a r).symm, hv, hk⟩
  show P.lab (hout P x (nd P R 0 0)) = _
  rw [nd_zero P hs]; rfl

/-- extraction, per segment -/
theorem extract {rt} (hA : Accept P R sx sB rt) (k) (hk : k ≤ P.D) (h0 : Hon P x R sx sB k 0) :
    (∃ r ≤ len P k, 0 < r ∧ SPre P x R sx sB k r) ∨ ∀ r ≤ len P k, Hon P x R sx sB k r := by
  by_cases c : ∃ r ≤ len P k, 0 < r ∧ SPre P x R sx sB k r
  · exact Or.inl c
  refine Or.inr fun r => ?_
  induction r with
  | zero => exact fun _ => h0
  | succ r ih =>
    intro hr; by_contra m
    refine c ⟨r+1, hr, r.succ_pos, m, ?_⟩
    rw [hA.2.1 k hk r hr, (ih (by omega)).2]
    exact edge P x R k r hr (fun a => (hA.2.2.1 k a).2.1) fun a => hA.2.2.2 k a r

/-- assembled theorem: released runs i ∈ S have index digits rI i and bottom digits rD i -/
theorem forge {ι : Type} (hs : ∀ k, 0 < P.s k) (hv : 0 < P.v) (hn : 0 < n) (S : Set ι) (rI : ι → ℕ → Dg)
    (rD : ι → Fin n → Dg) (hA : Accept P R sx sB (root P x)) :
    (∃ k ≤ P.D, ∃ r ≤ len P k, (k = 0 ∨ 0 < r) ∧ SPre P x R sx sB k r) ∨
    (∃ k < P.D, LinkHit P x R sx sB k) ∨
    (∃ k < P.D, ∃ i, 0 < i ∧ i ≤ P.v ∧ Hon P x R sx sB k (P.s k + i) ∧
      nd P R k (P.s k + i) = .lad k (pre R.I (off P (k+1))) (ps (R.e k) i) ∧
      0 < ps (R.e k) i ∧ ps (R.e k) i ≤ P.N ∧ ¬ OpenUp P x k (pre R.I (off P (k+1))) (ps (R.e k) i)) ∨
    (∃ t, 0 < t ∧ t ≤ n ∧ Hon P x R sx sB P.D t ∧
      ∀ i ∈ S, ∀ t', nd P R P.D t ≠ .bot (pre (rI i) (off P P.D)) (addr 0 P.w t' (rD i))) ∨
    (∀ t ≤ n, ∃ i ∈ S, pre (rI i) (off P P.D) = pre R.I (off P P.D) ∧ Match R.y P.w t (rD i)) := by
  by_contra m
  simp only [not_or] at m
  obtain ⟨n1, n2, n3, n4, n5⟩ := m
  have all : ∀ k ≤ P.D, ∀ r ≤ len P k, Hon P x R sx sB k r := by
    intro k
    induction k with
    | zero =>
      intro hk
      refine (extract P x R sx sB hA 0 hk ?_).resolve_left fun ⟨r, a, b, c⟩ => n1 ⟨0, hk, r, a, .inr b, c⟩
      by_contra h0
      exact n1 ⟨0, hk, 0, Nat.zero_le _, .inl rfl, h0, by rw [hA.1, nd_zero P hs]; rfl⟩
    | succ k ih =>
      intro hk
      have hk' : k < P.D := hk
      refine (extract P x R sx sB hA _ hk ?_).resolve_left fun ⟨r, a, b, c⟩ => n1 ⟨_, hk, r, a, .inr b, c⟩
      by_contra h0
      obtain ⟨a1, a2, a3⟩ := hA.2.2.1 k hk
      have op : ∀ i, 0 < i → i ≤ P.v → OpenUp P x k (pre R.I (off P (k+1))) (ps (R.e k) i) := fun i i0 hi =>
        by_contra fun c => n3 ⟨k, hk, i, i0, hi, ih hk'.le _ (by simp [len, hk', hi]), by simp [nd, hk'],
          ps_mono _ i0, ((ps_mono _).monotone hi).trans a2, c⟩
      refine n2 ⟨k, hk, h0, a1, by rw [nd_zero P hs]; exact (op 1 one_pos hv).1, fun j hj => ?_⟩
      rw [← a3 j hj, nd_zero P hs]
      refine skip_sets P.v _ _ (fun i hi => ?_) j hj
      rcases Nat.eq_zero_or_pos i with rfl | h
      · exact ⟨0, Nat.zero_le _, rfl⟩
      · exact (op i h hi).2
  have pos : ∀ t, 0 < t → t ≤ n → ∃ i ∈ S, pre (rI i) (off P P.D) = pre R.I (off P P.D) ∧
      Match R.y P.w t (rD i) := by
    intro t t0 ht
    by_contra c
    refine n4 ⟨t, t0, ht, all _ le_rfl t (by simp [len, ht]), fun i hi t' e => c ⟨i, hi, ?_⟩⟩
    simp only [nd, lt_irrefl, if_false, Nd.bot.injEq] at e
    obtain ⟨e1, e2⟩ := e
    obtain rfl : t = t' := congrArg Prod.fst e2
    refine ⟨e1.symm, fun p p1 p2 => ?_⟩
    have := congrFun (congrArg Prod.snd e2) p
    simp only [addr, p2, p1, or_true, and_self, if_true, Option.some.injEq] at this
    exact this.symm
  refine n5 fun t ht => ?_
  rcases Nat.eq_zero_or_pos t with rfl | t0
  · obtain ⟨i, hi, e, _⟩ := pos 1 one_pos hn
    exact ⟨i, hi, e, fun p _ h => absurd h (Nat.not_lt_zero _)⟩
  · exact pos t t0 ht

/-- The skip set: heights (10, 7, 7, 6⁶), ladder (60, 146), window 4 and a walk of 74 layers, with the hash and the
decoder of P. The topmost selector node of a tree of height 7 has two children. -/
def skipSet (P : Par 74 X Lab O) : Par 74 X Lab O :=
  { P with
    D := 9, s := fun k => if k = 0 then 5 else if k ≤ 2 then 4 else 3, v := 60, N := 146, w := 4
    ok := fun m d => decide (m ≠ 5 ∧ m ≠ 9 ∨ d.val < 2) }
/-- it meets the hypotheses of forge, and takes 656 calls with the digest -/
theorem skip_shape (P : Par 74 X Lab O) : (∀ k, 0 < (skipSet P).s k) ∧ 0 < (skipSet P).v ∧
    1 + ∑ k ∈ range ((skipSet P).D + 1), (len (skipSet P) k + 1) = 656 := by
  refine ⟨fun k => ?_, (by decide : 0 < 60), by simp [skipSet, len, sum_range_succ]⟩
  simp only [skipSet]; split_ifs <;> omega

/-! acceptance count -/
def cnt (v m : ℕ) : ℕ := (univ.filter fun d : Fin v → Dg => ∑ i, ((d i).val + 1) ≤ m).card
def nx (f : ℕ → ℕ) (m : ℕ) : ℕ :=
  (if 1 ≤ m then f (m-1) else 0) + (if 2 ≤ m then f (m-2) else 0) +
  (if 3 ≤ m then f (m-3) else 0) + (if 4 ≤ m then f (m-4) else 0)
lemma cnt_succ (v m) : cnt (v+1) m = nx (cnt v) m := by
  have : cnt (v+1) m = ∑ a : Dg, if a.val + 1 ≤ m then cnt v (m - (a.val+1)) else 0 := by
    unfold cnt
    rw [card_filter, ← (Fin.consEquiv fun _ : Fin (v+1) => Dg).sum_comp, Fintype.sum_prod_type]
    refine sum_congr rfl fun a _ => ?_
    simp only [Fin.consEquiv_apply, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
    split_ifs with h
    · rw [card_filter]; refine sum_congr rfl fun d _ => if_congr (by omega) rfl rfl
    · exact sum_eq_zero fun d _ => if_neg (by omega)
  rw [this, Fin.sum_univ_four]; rfl
def row (N : ℕ) : ℕ → List ℕ
  | 0 => List.replicate (N+1) 1
  | v+1 => (List.range (N+1)).map (nx fun m => (row N v).getD m 0)
lemma row_eq (N v) : ∀ m ≤ N, (row N v).getD m 0 = cnt v m := by
  induction v with
  | zero => intro m hm; simp [row, cnt, List.getD_eq_getElem?_getD, List.getElem?_replicate, Nat.lt_succ_of_le hm]
  | succ v ih =>
    intro m hm
    rw [cnt_succ, row, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range (Nat.lt_succ_of_le hm)]
    simp only [Option.map_some, Option.getD_some, nx]
    rw [ih _ (by omega), ih _ (by omega), ih _ (by omega), ih _ (by omega)]
/-- 2^128 outputs (grinding value, digit string); mean tries 2^128 / cnt v N lies in (t-1, t] -/
def Cert (v N g t : ℕ) : Prop :=
  Fintype.card (Fin (2^g) × (Fin v → Dg)) = 2^128 ∧ (t-1) * cnt v N < 2^128 ∧ 2^128 ≤ t * cnt v N
theorem sk60 : Cert 60 146 8 746 := by
  refine ⟨by simp, ?_⟩; rw [← row_eq 146 60 146 le_rfl]; decide +kernel

#print axioms correctness
#print axioms forge
#print axioms skip_shape
#print axioms sk60
end SkipHypertree
