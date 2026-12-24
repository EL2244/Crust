import SkipLadders
import Interpolation
open Finset Walk Polynomial
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
namespace CodedHypertree
open SkipHypertree (Dg pre)
abbrev Pos := ℕ × Dg

/-- node address -/
inductive Nd (n : ℕ)
  | sel (k : ℕ) (l : List Dg)
  | lad (k : ℕ) (l : List Dg) (j : ℕ) (i : Pos)
  | bot (l : List Dg) (a : Addr Dg n)

structure Par (n : ℕ) (K L X O : Type) where
  D : ℕ
  s : ℕ → ℕ
  T : ℕ
  b : ℕ → ℕ            -- profile
  w : ℕ
  al : Pos → K
  be : ℕ → K
  ok : ℕ → Dg → Bool   -- index mask: digit d is used at selector position m
  H : Nd n → X → (Dg → L → K) → O
  lab : O → L → K
  c0 : L → K           -- padding label
  z : Dg → L → K       -- last blocks
  dig : O → ℕ → ℕ → Pos
  zero : O → Prop

variable {n : ℕ} {K L X O : Type} [Field K] (P : Par n K L X O) (x : Nd n → X)

open Classical in
noncomputable def pol (k : ℕ) (l : List Dg) : ℕ → ℕ → Dg → L → K[X]
  | 0, _ => fun s c => C (P.z s c)
  | m+1, j => fun s c => Lagrange.interpolate (range (P.b j)) P.be fun p =>
      P.lab (P.H (.lad k l (j+1) (p,s)) (x (.lad k l (j+1) (p,s)))
        (LadderHypertree.ev (P.al (p,s)) (pol k l m (j+1)))) c

noncomputable def sy (k : ℕ) : ℕ → List Dg → L → K
  | 0, l => P.lab (P.H (.lad k l 0 (0,0)) (x (.lad k l 0 (0,0))) (LadderHypertree.ev (P.al (0,0)) (pol P x k l (P.T - 0) 0)))
  | r+1, l => P.lab (P.H (.sel k l) (x (.sel k l))
      fun d => if P.ok l.length d then sy k r (l ++ [d]) else P.c0)

def off (k : ℕ) : ℕ := ∑ j ∈ range k, P.s j

noncomputable def hB : Nd n → Dg → L → K
  | .sel k l => fun d => if P.ok l.length d then sy P x k (off P (k+1) - l.length - 1) (l ++ [d]) else P.c0
  | .lad k l j i => LadderHypertree.ev (P.al i) (pol P x k l (P.T - j) j)
  | .bot l a => hblk (fun a y B => P.lab (P.H (.bot l a) y B)) (fun a => x (.bot l a)) P.z 0 P.w a
noncomputable def hout (u : Nd n) : O := P.H u (x u) (hB P x u)
def head (k : ℕ) (l : List Dg) : Nd n := if k < P.D then .sel k l else .bot l (0, fun _ => none)

def BeInj : Prop := ∀ j, Set.InjOn P.be (range (P.b j))

lemma pol_deg (hb : BeInj P) (k l) {j} (hj : j < P.T) (s c) :
    (pol P x k l (P.T - j) j s c).degree < P.b j := by
  rw [show P.T - j = (P.T - (j+1)) + 1 by omega, pol]
  classical
  have := Lagrange.degree_interpolate_lt (s := range (P.b j)) (v := P.be) (fun p =>
      P.lab (P.H (.lad k l (j+1) (p,s)) (x (.lad k l (j+1) (p,s)))
        (LadderHypertree.ev (P.al (p,s)) (pol P x k l (P.T - (j+1)) (j+1)))) c) (hb j)
  rw [card_range] at this
  convert this

lemma pol_eval (hb : BeInj P) (k l) {j} (hj : j < P.T) (i : Pos) (hi : i.1 < P.b j) (c) :
    (pol P x k l (P.T - j) j i.2 c).eval (P.be i.1) = P.lab (hout P x (.lad k l (j+1) i)) c := by
  rw [show P.T - j = (P.T - (j+1)) + 1 by omega, pol]
  classical
  simp only []
  convert Lagrange.eval_interpolate_at_node _ (hb j) (mem_range.2 hi)
  rfl

structure Rt (n : ℕ) where
  I : ℕ → Dg
  y : Fin n → Dg
  e : ℕ → ℕ → ℕ → Pos

/-- path rows (selectors, ladder root, bottom) and ladder rows -/
inductive Row | a (k r : ℕ) | l (k j t : ℕ) deriving DecidableEq

def nd (R : Rt n) : Row → Nd n
  | .a k r => if k < P.D then
      (if r < P.s k then .sel k (pre R.I (off P k + r)) else .lad k (pre R.I (off P (k+1))) 0 (0,0))
    else .bot (pre R.I (off P k)) (addr 0 P.w r R.y)
  | .l k j t => .lad k (pre R.I (off P (k+1))) j (R.e k j t)
def dg (R : Rt n) (k r : ℕ) : Dg :=
  if k < P.D then R.I (off P k + r) else if h : r < n then R.y ⟨r, h⟩ else 0
def len (k : ℕ) : ℕ := if k < P.D then P.s k else n
def lr (k : ℕ) : ℕ → ℕ → Row | 0, _ => .a k (P.s k) | j+1, t => .l k (j+1) t
def ep (R : Rt n) (k : ℕ) : ℕ → ℕ → Pos | 0, _ => (0,0) | j+1, t => R.e k (j+1) t
/-- rows of the verifier -/
def Used : Row → Prop
  | .a k r => k ≤ P.D ∧ r ≤ len P k
  | .l k j t => k < P.D ∧ 0 < j ∧ j ≤ P.T ∧ t < P.b j

lemma nd_lr (R k j t) (hk : k < P.D) :
    nd P R (lr P k j t) = .lad k (pre R.I (off P (k+1))) j (ep R k j t) := by
  cases j <;> simp [nd, lr, ep, hk]

lemma nd_zero (hs : ∀ k, 0 < P.s k) (R k) : nd P R (.a k 0) = head P k (pre R.I (off P k)) := by
  simp only [nd, head]; split_ifs with a b
  · rfl
  · exact absurd (hs k) b
  · simp [addr]

lemma edge (R : Rt n) (k r) (hr : r < len P k) (hN : k < P.D → P.ok (off P k + r) (R.I (off P k + r))) :
    hB P x (nd P R (.a k r)) (dg P R k r) = P.lab (hout P x (nd P R (.a k (r+1)))) := by
  have o : off P (k+1) = off P k + P.s k := sum_range_succ _ _
  have pl : ∀ m, (pre R.I m).length = m := fun m => by simp [SkipHypertree.pre]
  have pp : ∀ m, pre R.I m ++ [R.I m] = pre R.I (m+1) := fun m => by simp [SkipHypertree.pre, List.range_succ]
  unfold len at hr; simp only [nd, dg]
  by_cases a : k < P.D
  · simp only [if_pos a] at hr ⊢
    simp only [if_pos hr]
    by_cases c : r + 1 < P.s k
    · simp only [if_pos c, hout, hB, pl, pp, hN a, if_true]
      rw [show off P (k+1) - (off P k + r) - 1 = (off P (k+1) - (off P k + (r+1)) - 1) + 1 by omega, sy, pl]
      rfl
    · simp only [if_neg c, hout, hB, pl, pp, hN a, if_true]
      rw [show off P (k+1) - (off P k + r) - 1 = 0 by omega, sy,
        show off P k + r + 1 = off P (k+1) by omega]
  · simp only [if_neg a] at hr ⊢
    simp only [dif_pos hr, hout, hB]
    exact hblk_child _ _ _ _ _ R.y ⟨r, hr⟩

variable (R : Rt n) (sx : Row → X) (sB : Row → Dg → L → K)
def out (ρ : Row) : O := P.H (nd P R ρ) (sx ρ) (sB ρ)

def Accept (root : L → K) : Prop :=
  P.lab (out P R sx sB (.a 0 0)) = root ∧
  (∀ k ≤ P.D, ∀ r < len P k, P.lab (out P R sx sB (.a k (r+1))) = sB (.a k r) (dg P R k r)) ∧
  (∀ k < P.D, ∀ r < P.s k, P.ok (off P k + r) (R.I (off P k + r))) ∧
  ∀ k < P.D, P.zero (out P R sx sB (.a (k+1) 0)) ∧
    (∀ j, 0 < j → j ≤ P.T → (∀ t < P.b j, R.e k j t = P.dig (out P R sx sB (.a (k+1) 0)) j t) ∧
      Set.InjOn (fun t => P.al (R.e k j t)) (range (P.b j))) ∧
    ∀ j < P.T, ∃ g : Dg → L → K[X], (∀ s c, (g s c).degree < P.b j) ∧
      (∀ t < P.b j, LadderHypertree.ev (P.al (ep R k j t)) g = sB (lr P k j t)) ∧
      ∀ t < P.b (j+1), (R.e k (j+1) t).1 < P.b j ∧
        P.lab (out P R sx sB (.l k (j+1) t)) = LadderHypertree.ev (P.be (R.e k (j+1) t).1) g (R.e k (j+1) t).2

noncomputable def root : L → K := P.lab (hout P x (head P 0 []))
def Hon (ρ : Row) : Prop := sx ρ = x (nd P R ρ) ∧ sB ρ = hB P x (nd P R ρ)
/-- second preimage at a row other than a head k ≥ 1 -/
def SPre (ρ : Row) : Prop := Used P ρ ∧ (∀ k, ρ ≠ .a (k+1) 0) ∧
  ¬ Hon P x R sx sB ρ ∧ P.lab (out P R sx sB ρ) = P.lab (hout P x (nd P R ρ))
/-- zero bits, distinct digits in each layer, and digits in range -/
def Valid (o : O) : Prop := P.zero o ∧
  (∀ j, 0 < j → j ≤ P.T → Set.InjOn (fun t => P.al (P.dig o j t)) (range (P.b j))) ∧
  ∀ j < P.T, ∀ t < P.b (j+1), (P.dig o (j+1) t).1 < P.b j
def SamePattern (o o' : O) : Prop :=
  ∀ j, 0 < j → j ≤ P.T → (range (P.b j)).image (P.dig o j) = (range (P.b j)).image (P.dig o' j)
/-- another point at a head that has an honest point, valid and with the honest pattern -/
def LinkHit (k : ℕ) : Prop :=
  ¬ Hon P x R sx sB (.a (k+1) 0) ∧ Valid P (hout P x (nd P R (.a (k+1) 0))) ∧
  Valid P (out P R sx sB (.a (k+1) 0)) ∧
  SamePattern P (out P R sx sB (.a (k+1) 0)) (hout P x (nd P R (.a (k+1) 0)))
/-- on the honest pattern of ladder (k, l), which is empty if the head below has no valid output -/
def OpenUp (k : ℕ) (l : List Dg) (j : ℕ) (i : Pos) : Prop :=
  Valid P (hout P x (head P (k+1) l)) ∧ ∃ t < P.b j, P.dig (hout P x (head P (k+1) l)) j t = i

/-- whole-tree completeness, given valid honest heads and masked index digits -/
theorem correctness (hb : BeInj P) (hs : ∀ k, 0 < P.s k)
    (hk : ∀ k < P.D, ∀ r < P.s k, P.ok (off P k + r) (R.I (off P k + r)))
    (hv : ∀ k < P.D, Valid P (hout P x (nd P R (.a (k+1) 0))))
    (he : ∀ k j t, R.e k j t = P.dig (hout P x (nd P R (.a (k+1) 0))) j t) :
    Accept P R (fun ρ => x (nd P R ρ)) (fun ρ => hB P x (nd P R ρ)) (root P x) := by
  have rg : ∀ k < P.D, ∀ j < P.T, ∀ t < P.b (j+1), (R.e k (j+1) t).1 < P.b j := fun k a j hj t ht => by
    rw [he]; exact (hv k a).2.2 j hj t ht
  refine ⟨?_, fun k _ r hr => (edge P x R k r hr fun a => hk k a r (by simpa [len, a] using hr)).symm,
    hk, fun k a => ⟨(hv k a).1, fun j j1 j2 => ⟨fun t _ => he k j t, by simp only [he]; exact (hv k a).2.1 j j1 j2⟩,
      fun j hj => ⟨pol P x k (pre R.I (off P (k+1))) (P.T - j) j, pol_deg P x hb _ _ hj, fun t _ => ?_, fun t ht =>
        ⟨rg k a j hj t ht, funext fun c => (pol_eval P x hb _ _ hj _ (rg k a j hj t ht) c).symm⟩⟩⟩⟩
  · show P.lab (hout P x (nd P R (.a 0 0))) = _
    rw [nd_zero P hs]; rfl
  · simp only [nd_lr P R k j t a, hB]

lemma path {rt} (hA : Accept P R sx sB rt) (c : ¬ ∃ ρ, SPre P x R sx sB ρ) (k) (hk : k ≤ P.D)
    (h0 : Hon P x R sx sB (.a k 0)) : ∀ r ≤ len P k, Hon P x R sx sB (.a k r) := by
  intro r
  induction r with
  | zero => exact fun _ => h0
  | succ r ih =>
    intro hr; by_contra m
    refine c ⟨.a k (r+1), ⟨hk, hr⟩, by simp, m, ?_⟩
    rw [hA.2.1 k hk r hr, (ih (by omega)).2]
    exact edge P x R k r hr fun a => hA.2.2.1 k a r (by simpa [len, a] using Nat.lt_of_succ_le hr)

lemma ladder (hb : BeInj P) (h1 : P.b 0 = 1) {rt} (hA : Accept P R sx sB rt)
    (c : ¬ ∃ ρ, SPre P x R sx sB ρ) (k) (hk : k < P.D) (h0 : Hon P x R sx sB (.a k (P.s k))) :
    ∀ j ≤ P.T, ∀ t < P.b j, Hon P x R sx sB (lr P k j t) := by
  intro j
  induction j with
  | zero => exact fun _ _ _ => h0
  | succ j ih =>
    intro hj t ht; by_contra m
    have hj' : j < P.T := hj
    obtain ⟨_, a2, a3⟩ := hA.2.2.2 k hk
    obtain ⟨g, g1, g2, g3⟩ := a3 j hj
    have inj : Set.InjOn (fun t => P.al (ep R k j t)) (range (P.b j)) := by
      cases j with
      | zero => intro p hp q hq _; simp [h1] at hp hq; omega
      | succ j => exact (a2 (j+1) (by omega) (by omega)).2
    have e : ∀ s c, g s c = pol P x k (pre R.I (off P (k+1))) (P.T - j) j s c := by
      intro s c
      refine eq_of_degrees_lt_of_eval_index_eq (range (P.b j)) inj
        (by rw [card_range]; exact g1 s c) (by rw [card_range]; exact pol_deg P x hb _ _ hj' _ _) ?_
      intro i hi
      have hi := mem_range.1 hi
      have := (g2 i hi).trans (ih hj'.le i hi).2
      rw [nd_lr P R k j i hk, hB] at this
      exact congrFun (congrFun this s) c
    refine c ⟨.l k (j+1) t, ⟨hk, by omega, hj, ht⟩, by simp, m, ?_⟩
    rw [(g3 t ht).2]
    funext c
    simp only [nd]
    rw [← pol_eval P x hb _ _ hj' _ (g3 t ht).1 c, ← e]; rfl

/-- the shapes that the theorems cover -/
structure Shape : Prop where
  be : BeInj P
  b0 : P.b 0 = 1
  b1 : 0 < P.b 1
  T : 0 < P.T
  s : ∀ k, 0 < P.s k
  n : 0 < n

/-- the cases of Lemma 5; released signatures i ∈ S have index digits rI i and bottom digits rD i -/
theorem forge {ι : Type} (hP : Shape P)
    (S : Set ι) (rI : ι → ℕ → Dg) (rD : ι → Fin n → Dg) (hA : Accept P R sx sB (root P x)) :
    (∃ ρ, SPre P x R sx sB ρ) ∨
    (∃ k < P.D, LinkHit P x R sx sB k) ∨
    (∃ k j t, Used P (.l k j t) ∧ (R.e k j t).1 < P.b (j-1) ∧ Hon P x R sx sB (.l k j t) ∧
      ¬ OpenUp P x k (pre R.I (off P (k+1))) j (R.e k j t)) ∨
    (∃ t, 0 < t ∧ t ≤ n ∧ Hon P x R sx sB (.a P.D t) ∧
      ∀ i ∈ S, ∀ t', nd P R (.a P.D t) ≠ .bot (pre (rI i) (off P P.D)) (addr 0 P.w t' (rD i))) ∨
    (∀ t ≤ n, ∃ i ∈ S, pre (rI i) (off P P.D) = pre R.I (off P P.D) ∧ Match R.y P.w t (rD i)) := by
  obtain ⟨hb, h1, hb1, hT, hs, hn⟩ := hP
  by_contra m
  simp only [not_or] at m
  obtain ⟨n1, n2, n3, n4, n5⟩ := m
  have all : ∀ k ≤ P.D, ∀ r ≤ len P k, Hon P x R sx sB (.a k r) := by
    intro k
    induction k with
    | zero =>
      intro hk
      refine path P x R sx sB hA n1 0 hk ?_
      by_contra h0
      exact n1 ⟨.a 0 0, ⟨hk, Nat.zero_le _⟩, by simp, h0, by rw [hA.1, nd_zero P hs]; rfl⟩
    | succ k ih =>
      intro hk
      have hk' : k < P.D := hk
      refine path P x R sx sB hA n1 _ hk ?_
      by_contra h0
      have lad := ladder P x R sx sB hb h1 hA n1 k hk' (ih hk'.le _ (by simp [len, hk']))
      obtain ⟨a1, a2, a3⟩ := hA.2.2.2 k hk
      have rg : ∀ j < P.T, ∀ t < P.b (j+1), (R.e k (j+1) t).1 < P.b j := fun j hj t ht => by
        obtain ⟨_, _, _, g⟩ := a3 j hj; exact (g t ht).1
      have op : ∀ j < P.T, ∀ t < P.b (j+1), OpenUp P x k (pre R.I (off P (k+1))) (j+1) (R.e k (j+1) t) :=
        fun j hj t ht => by_contra fun c =>
          n3 ⟨k, j+1, t, ⟨hk', j.succ_pos, hj, ht⟩, rg j hj t ht, lad _ hj t ht, c⟩
      refine n2 ⟨k, hk, h0, by rw [nd_zero P hs]; exact (op 0 hT 0 hb1).1,
        ⟨a1, fun j j1 j2 p hp q hq e => (a2 j j1 j2).2 hp hq ?_, fun j hj t ht => ?_⟩, fun j j1 j2 => ?_⟩
      · simpa only [(a2 j j1 j2).1 p (mem_range.1 hp), (a2 j j1 j2).1 q (mem_range.1 hq)] using e
      · rw [← (a2 (j+1) j.succ_pos hj).1 t ht]; exact rg j hj t ht
      obtain ⟨e2, e3⟩ := a2 j j1 j2
      have inj : Set.InjOn (R.e k j) (range (P.b j)) := fun p hp q hq e => e3 hp hq (by simp only [e])
      rw [← image_congr (f := R.e k j) (fun r hr => e2 r (mem_range.1 hr)), nd_zero P hs]
      refine (LadderHypertree.same_or_unopened _ _ _ inj).resolve_right ?_
      rintro ⟨t, ht, c⟩
      obtain ⟨j, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
      obtain ⟨_, t', ht', e⟩ := op j j2 t ht
      exact c t' ht' e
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

/-- the rows that the verifier hashes -/
def rows : List Row := (List.range (P.D + 1)).flatMap (fun k => (List.range (len P k + 1)).map (.a k)) ++
  (List.range P.D).flatMap fun k => (List.range P.T).flatMap fun j => (List.range (P.b (j+1))).map (.l k (j+1))

lemma mem_rows (ρ) : ρ ∈ rows P ↔ Used P ρ := by
  cases ρ with
  | a k r => simp [rows, Used, Nat.lt_succ_iff]
  | l k j t =>
    cases j with
    | zero => simp [rows, Used]
    | succ j => simp [rows, Used, Nat.succ_le_iff]

/-- the verifier reads no other row -/
theorem accept_congr {sx' sB' rt} (e : ∀ ρ, Used P ρ → sx' ρ = sx ρ ∧ sB' ρ = sB ρ) (hA : Accept P R sx sB rt) :
    Accept P R sx' sB' rt := by
  have o : ∀ ρ, Used P ρ → out P R sx' sB' ρ = out P R sx sB ρ := fun ρ h => by
    simp only [out, (e ρ h).1, (e ρ h).2]
  obtain ⟨a1, a2, a3, a4⟩ := hA
  refine ⟨by rwa [o (.a 0 0) ⟨Nat.zero_le _, Nat.zero_le _⟩], fun k hk r hr => ?_, a3, fun k hk => ?_⟩
  · rw [o (.a k (r+1)) ⟨hk, hr⟩, (e (.a k r) ⟨hk, hr.le⟩).2]; exact a2 k hk r hr
  rw [o (.a (k+1) 0) ⟨hk, Nat.zero_le _⟩]
  refine ⟨(a4 k hk).1, (a4 k hk).2.1, fun j hj => ?_⟩
  obtain ⟨g, g1, g2, g3⟩ := (a4 k hk).2.2 j hj
  refine ⟨g, g1, fun t ht => ?_, fun t ht => ?_⟩
  · rw [(e _ ?_).2]; exact g2 t ht
    cases j with
    | zero => exact ⟨hk.le, by simp [len, hk]⟩
    | succ j => exact ⟨hk, j.succ_pos, hj.le, ht⟩
  · rw [o (.l k (j+1) t) ⟨hk, j.succ_pos, hj, ht⟩]; exact g3 t ht

#print axioms correctness
#print axioms forge
end CodedHypertree
