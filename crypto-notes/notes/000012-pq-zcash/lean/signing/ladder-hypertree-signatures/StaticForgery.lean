import CodedLadders
import Unforgeability
import Mathlib.Data.Set.Finite.List
open Finset Walk SiblingCounting
set_option linter.unusedSectionVars false
namespace CodedHypertree
open SkipHypertree (Dg pre)
variable {n : ℕ} {K L X O : Type} [Field K]

section nodes
variable (P : Par n K L X O)

def Secret : Nd n → Prop
  | .sel _ _ => False
  | .lad k l j i => k < P.D ∧ l.length = off P (k+1) ∧ 0 < j ∧ j ≤ P.T ∧ i.1 < P.b (j-1)
  | .bot l a => l.length = off P P.D ∧ 0 < a.1 ∧ a.1 ≤ n
def IsHead : Nd n → Prop
  | .sel k l => 0 < k ∧ l.length = off P k
  | .lad .. => False
  | .bot _ a => a.1 = 0

instance : Finite {v // Secret P v} := by
  refine Set.Finite.subset (s := (fun p : ℕ × List Dg × ℕ × Pos => Nd.lad p.1 p.2.1 p.2.2.1 p.2.2.2) ''
      (Set.Iio P.D ×ˢ {l | l.length ≤ off P P.D} ×ˢ Set.Iic P.T ×ˢ Set.Iio (∑ j ∈ range P.T, P.b j) ×ˢ Set.univ) ∪
    (fun p : List Dg × Addr Dg n => Nd.bot p.1 p.2) '' ({l | l.length ≤ off P P.D} ×ˢ Set.Iic n ×ˢ Set.univ))
    ((((Set.finite_Iio _).prod ((List.finite_length_le _ _).prod ((Set.finite_Iic _).prod
      ((Set.finite_Iio _).prod Set.finite_univ)))).image _).union
      (((List.finite_length_le _ _).prod ((Set.finite_Iic _).prod Set.finite_univ)).image _)) ?_
  rintro (_ | ⟨k, l, j, i⟩ | ⟨l, a⟩) h
  · exact h.elim
  · obtain ⟨a, b, c, d, e⟩ := h
    refine Or.inl ⟨(k, l, j, i), ⟨a, ?_, d, ?_, trivial⟩, rfl⟩
    · exact b.le.trans (sum_le_sum_of_subset (range_mono a))
    · exact e.trans_le (single_le_sum (f := P.b) (fun _ _ => Nat.zero_le _) (mem_range.2 (by omega)))
  · exact Or.inr ⟨(l, a), ⟨h.1.le, h.2.2, trivial⟩, rfl⟩
noncomputable instance : Fintype {v // Secret P v} := Fintype.ofFinite _
noncomputable instance : DecidableEq {v // Secret P v} := Classical.decEq _

lemma Secret.not_head {v} (h : Secret P v) : ¬ IsHead P v := by
  cases v with
  | sel => exact h.elim
  | lad => exact id
  | bot l a => exact h.2.1.ne'

variable (x x' : Nd n → X)

/-- no block depends on the counter of a head -/
lemma hB_heads (e : ∀ v, ¬ IsHead P v → x' v = x v) (v) (hv : ∀ k l, v = .sel k l → off P k ≤ l.length) :
    hB P x' v = hB P x v := by
  have pl : ∀ k l m j, pol P x' k l m j = pol P x k l m j := fun k l m => by
    induction m with
    | zero => intro j; rfl
    | succ m ih => intro j; simp only [pol, ih, e (.lad _ _ _ _) id]
  have sl : ∀ k r l, off P k < List.length l → sy P x' k r l = sy P x k r l := fun k r => by
    induction r with
    | zero => intro l _; simp only [sy, pl, e (.lad _ _ _ _) id]
    | succ r ih =>
      intro l h
      have : ∀ d, sy P x' k r (l ++ [d]) = sy P x k r (l ++ [d]) := fun d => ih _ (by simp; omega)
      simp only [sy, this, e (.sel k l) fun c => h.ne' c.2]
  cases v with
  | sel k l =>
    have : ∀ r d, sy P x' k r (l ++ [d]) = sy P x k r (l ++ [d]) := fun r d =>
      sl _ _ _ (by have := hv k l rfl; simp; omega)
    simp only [hB, this]
  | lad k l j i => simp only [hB, pl]
  | bot l a => exact hblk_below _ _ _ _ _ _ _ fun b hb => e _ (show ¬ b.1 = 0 by omega)

/-- other secrets that give each node its label give the same blocks throughout -/
lemma hB_sibling (e : ∀ v, ¬ Secret P v → x' v = x v)
    (f : ∀ v, Secret P v → P.lab (P.H v (x' v) (hB P x v)) = P.lab (hout P x v)) : hB P x' = hB P x := by
  have f' : ∀ v, P.lab (P.H v (x' v) (hB P x v)) = P.lab (hout P x v) := fun v => by
    by_cases c : Secret P v
    · exact f v c
    · rw [e v c]; rfl
  have pl : ∀ k l m j, P.T - j = m → pol P x' k l m j = pol P x k l m j := fun k l m => by
    induction m with
    | zero => intro j _; rfl
    | succ m ih =>
      intro j h
      have := fun i => f' (.lad k l (j+1) i)
      simp only [hout, hB, show P.T - (j+1) = m by omega] at this
      simp only [pol, ih (j+1) (by omega), this]
  have sl : ∀ k r l, sy P x' k r l = sy P x k r l := fun k r => by
    induction r with
    | zero => intro l; simp only [sy, pl _ _ _ _ rfl, e (.lad k l 0 (0,0)) fun c => c.2.2.1.ne rfl]
    | succ r ih => intro l; simp only [sy, ih, e (.sel k l) id]
  funext v
  cases v with
  | sel k l => simp only [hB, sl]
  | lad k l j i => simp only [hB, pl _ _ _ _ rfl]
  | bot l a => exact congrFun (hblk_sibling _ _ _ _ _ _ fun b => f' (.bot l b)) a
end nodes

/-- index digits and digits of the bottom walk -/
abbrev Digits (n : ℕ) := (ℕ → Dg) × (Fin n → Dg)

/-- Fixed functions. F u and G u are F and G under the identifier of key u. G returns the digits of an accepted
digest and nothing otherwise. ctr c is the counter c as an element of X, and ctr 0 is 0. -/
structure Scheme (n : ℕ) (K L X O Rnd Msg : Type) (C U : ℕ) where
  P : Par n K L X O
  F : Fin U → Nd n → X → (Dg → L → K) → O
  G : Fin U → (L → K) → Rnd → Fin C → Msg → Option (Digits n)
  ctr : Fin C → X

/-- e holds the ladder digits, which the verifier compares with the outputs of the heads -/
structure Sig (K L X Rnd : Type) (C : ℕ) where
  R : Rnd
  c : Fin C
  e : ℕ → ℕ → ℕ → Pos
  sx : Row → X
  sB : Row → Dg → L → K

namespace Scheme
variable {Rnd Msg : Type} {C U : ℕ} [NeZero C] (S : Scheme n K L X O Rnd Msg C U)
  (coin : Fin U × Msg → Rnd) (ω : Fin U × {v // Secret S.P v} → X)
open Classical

/-! Keys, signing and verification (Section B), with K replaced by the tables coin and ω. -/

def par (u : Fin U) : Par n K L X O := { S.P with H := S.F u }
noncomputable def base (u : Fin U) (v : Nd n) : X := if h : Secret S.P v then ω (u, ⟨v, h⟩) else S.ctr 0
/-- a head has the least valid counter -/
noncomputable def key (u : Fin U) (v : Nd n) : X :=
  if IsHead S.P v then S.ctr (((List.finRange C).find? fun c =>
    Valid S.P (S.F u v (S.ctr c) (hB (S.par u) (S.base ω u) v))).getD 0) else S.base ω u v
noncomputable def blk (u : Fin U) : Nd n → Dg → L → K := hB (S.par u) (S.key ω u)
noncomputable def val (u : Fin U) : Nd n → O := hout (S.par u) (S.key ω u)
noncomputable def ak (u : Fin U) : L → K := root (S.par u) (S.key ω u)
noncomputable def digest (p : Fin U × Msg) (R : Rnd) : Option (Fin C × Digits n) :=
  (List.finRange C).findSome? fun c => (S.G p.1 (S.ak ω p.1) R c p.2).map fun D => (c, D)
noncomputable def headVal (u : Fin U) (k : ℕ) (l : List Dg) : O := S.val ω u (head S.P k l)
noncomputable def route (u : Fin U) (D : Digits n) : Rt n :=
  ⟨D.1, D.2, fun k => S.P.dig (S.headVal ω u (k+1) (pre D.1 (off S.P (k+1))))⟩
def Signs (u : Fin U) (D : Digits n) : Prop :=
  ∀ k < S.P.D, Valid S.P (S.headVal ω u (k+1) (pre D.1 (off S.P (k+1))))
noncomputable def rowsOf (u : Fin U) (R : Rnd) (d : Fin C × Digits n) : Sig K L X Rnd C :=
  ⟨R, d.1, (S.route ω u d.2).e, fun ρ => if Used S.P ρ then S.key ω u (nd S.P (S.route ω u d.2) ρ) else S.ctr 0,
    fun ρ => S.blk ω u (nd S.P (S.route ω u d.2) ρ)⟩
noncomputable def sign (p : Fin U × Msg) (R : Rnd) : Option (Sig K L X Rnd C) :=
  (S.digest ω p R).bind fun d => if S.Signs ω p.1 d.2 then some (S.rowsOf ω p.1 R d) else none
def Vf (u : Fin U) (rt : L → K) (m : Msg) (σ : Sig K L X Rnd C) : Prop :=
  ∃ D, S.G u rt σ.R σ.c m = some D ∧ Accept (S.par u) ⟨D.1, D.2, σ.e⟩ σ.sx σ.sB rt

/-! The static game. The forger has all Up data. A call (false, p) is Run, and (true, p) is Release. -/

/-- public, or on an honest pattern -/
def Known (u : Fin U) (v : Nd n) : Prop :=
  ¬ Secret S.P v ∨ ∃ k l j i, v = .lad k l j i ∧ OpenUp (S.par u) (S.key ω u) k l j i
noncomputable def up (u : Fin U) (v : Nd n) : (L → K) × (Dg → L → K) × Option X :=
  (S.P.lab (S.val ω u v), S.blk ω u v, if S.Known ω u v then some (S.key ω u v) else none)
abbrev Call (U : ℕ) (Msg : Type) := Bool × Fin U × Msg
abbrev Play (n : ℕ) (K L X Rnd Msg : Type) (C U : ℕ) :=
  Strat (Call U Msg) (Option (Fin C × Digits n) × Option (Sig K L X Rnd C)) ((Fin U × Msg) × Sig K L X Rnd C)
abbrev Forger (n : ℕ) (K L X Rnd Msg : Type) (C U : ℕ) :=
  (Fin U → Nd n → (L → K) × (Dg → L → K) × Option X) → Play n K L X Rnd Msg C U
noncomputable def device (c : Call U Msg) : Option (Fin C × Digits n) × Option (Sig K L X Rnd C) :=
  (S.digest ω c.2 (coin c.2), if c.1 then S.sign ω c.2 (coin c.2) else none)
def Released (Q : List (Call U Msg)) (p : Fin U × Msg) : Prop := (true, p) ∈ Q ∧ (S.sign ω p (coin p)).isSome
variable (q : ℕ) (A : Forger n K L X Rnd Msg C U)

noncomputable def play := (A (S.up ω)).run (S.device coin ω)
def Forge : Prop :=
  let r := S.play coin ω A
  Within q (r.1.map Prod.snd) ∧ ¬ S.Released coin ω r.1 r.2.1 ∧ S.Vf r.2.1.1 (S.ak ω r.2.1.1) r.2.1.2 r.2.2

/-! The cover game. The adversary has all secrets. A call (false, p) is Draw, and (true, p) is Open. -/

def bottom (D : Digits n) (t : ℕ) : Nd n := .bot (pre D.1 (off S.P S.P.D)) (addr 0 S.P.w t D.2)
abbrev Draws (n : ℕ) (Rnd Msg : Type) (C U : ℕ) :=
  Strat (Call U Msg) (Option (Fin C × Digits n) × Option Rnd) ((Fin U × Msg) × Rnd × Fin C)
noncomputable def draw (c : Call U Msg) : Option (Fin C × Digits n) × Option Rnd :=
  (S.digest ω c.2 (coin c.2), if c.1 then some (coin c.2) else none)
def Cover (B : (Fin U × {v // Secret S.P v} → X) → Draws n Rnd Msg C U) : Prop :=
  let r := (B ω).run (S.draw coin ω)
  Within q (r.1.map Prod.snd) ∧ (true, r.2.1) ∉ r.1 ∧
    ∃ D, S.G r.2.1.1 (S.ak ω r.2.1.1) r.2.2.1 r.2.2.2 r.2.1.2 = some D ∧ ∀ t, 0 < t → t ≤ n → ∃ m d t',
      (true, r.2.1.1, m) ∈ r.1 ∧ S.digest ω (r.2.1.1, m) (coin (r.2.1.1, m)) = some d ∧ S.bottom d.2 t' = S.bottom D t
/-- each call is answered by Draw, and by Open if it is a Release that the device would sign -/
noncomputable def relay : Play n K L X Rnd Msg C U → Draws n Rnd Msg C U
  | .ask c k => .ask (false, c.2) fun a =>
    if c.1 ∧ ∃ d, a.1 = some d ∧ S.Signs ω c.2.1 d.2 then
      .ask (true, c.2) fun b => relay (k (a.1, b.2.bind (S.sign ω c.2)))
    else relay (k (a.1, none))
  | .done o => .done (o.1, o.2.R, o.2.c)
noncomputable def toCover (ω : Fin U × {v // Secret S.P v} → X) := S.relay ω (A (S.up ω))

/-! The second-preimage game. The adversary has all secrets and its own coins, and names a node and a point. -/

def Masked (I : ℕ → Dg) : Prop := ∀ k < S.P.D, ∀ r < S.P.s k, S.P.ok (off S.P k + r) (I (off S.P k + r))
/-- a key, the node at row ρ of a route, and a point -/
structure Point (n : ℕ) (K L X : Type) (U : ℕ) where
  u : Fin U
  R : Rt n
  ρ : Row
  x : X
  B : Dg → L → K
/-- another point with the label of the node or, at a head with an honest point, valid and with the honest pattern -/
def Hits (p : Point n K L X U) : Prop :=
  let v := nd S.P p.R p.ρ
  S.Masked p.R.I ∧ Used S.P p.ρ ∧ (∀ k j t, p.ρ = .l k (j+1) t → (p.R.e k (j+1) t).1 < S.P.b j) ∧
    ¬ (p.x = S.key ω p.u v ∧ p.B = S.blk ω p.u v) ∧
    if ∃ k, p.ρ = .a (k+1) 0 then
      Valid S.P (S.val ω p.u v) ∧ Valid S.P (S.F p.u v p.x p.B) ∧ SamePattern S.P (S.F p.u v p.x p.B) (S.val ω p.u v)
    else S.P.lab (S.F p.u v p.x p.B) = S.P.lab (S.val ω p.u v)
abbrev Finder := (Fin U × {v // Secret S.P v} → X) → (Fin U × Msg → Rnd) → Option (Point n K L X U)
def Found (B : S.Finder) : Prop := ∃ p, B ω coin = some p ∧ S.Hits ω p
/-- the reduction runs the forger once, and outputs the first row of the forger's output that wins -/
noncomputable def toFinder : S.Finder := fun ω coin =>
  let o := (S.play coin ω A).2
  (S.G o.1.1 (S.ak ω o.1.1) o.2.R o.2.c o.1.2).bind fun D =>
    ((rows S.P).map fun ρ => ⟨o.1.1, ⟨D.1, D.2, o.2.e⟩, ρ, o.2.sx ρ, o.2.sB ρ⟩).find? (S.Hits ω)

/-! The sibling game. -/

def Lonely (u : Fin U) (v : Nd n) : Prop :=
  ∃! s : X, S.P.lab (S.F u v s (S.blk ω u v)) = S.P.lab (S.val ω u v)
/-- a lonely secret node of some key -/
def HasLonely : Prop :=
  ∃ u R ρ, S.Masked R.I ∧ Used S.P ρ ∧ Secret S.P (nd S.P R ρ) ∧ S.Lonely ω u (nd S.P R ρ)

/-! Correctness. -/

lemma pre_length (I : ℕ → Dg) (m) : (pre I m).length = m := by simp [SkipHypertree.pre]

lemma shape_par (h : Shape S.P) (u) : Shape (S.par u) := ⟨h.be, h.b0, h.b1, h.T, h.s, h.n⟩

lemma blk_base (u v) (hv : ∀ k l, v = .sel k l → off S.P k ≤ l.length) :
    S.blk ω u v = hB (S.par u) (S.base ω u) v :=
  hB_heads (S.par u) _ _ (fun _ c => if_neg c) v hv

/-- the device signs if every head on the index has a valid counter -/
theorem signs (u) (D : Digits n) (h : ∀ k < S.P.D, ∃ c, Valid S.P (S.F u (head S.P (k+1) (pre D.1 (off S.P (k+1))))
    (S.ctr c) (S.blk ω u (head S.P (k+1) (pre D.1 (off S.P (k+1))))))) : S.Signs ω u D := by
  intro k hk
  obtain ⟨c, hc⟩ := h k hk
  set v := head S.P (k+1) (pre D.1 (off S.P (k+1))) with hv
  have hd : IsHead S.P v := by
    rw [hv, head]; split_ifs
    · exact ⟨k.succ_pos, pre_length _ _⟩
    · rfl
  have e := S.blk_base ω u v fun k' l e => by
    rw [e] at hd; exact hd.2.ge
  show Valid S.P (S.F u v (S.key ω u v) (S.blk ω u v))
  rw [key, if_pos hd, ← e]
  cases f : (List.finRange C).find? fun c => decide (Valid S.P (S.F u v (S.ctr c) (S.blk ω u v))) with
  | none => exact absurd (decide_eq_true hc) (List.find?_eq_none.1 f c (List.mem_finRange c))
  | some c' => simpa using List.find?_some f

lemma rows_accept (hP : Shape S.P) (u R) (d : Fin C × Digits n) (hm : S.Masked d.2.1) (hs : S.Signs ω u d.2) :
    Accept (S.par u) (S.route ω u d.2) (S.rowsOf ω u R d).sx (S.rowsOf ω u R d).sB (S.ak ω u) := by
  refine accept_congr _ _ _ _ (fun ρ h => ⟨if_pos h, rfl⟩) (correctness (S.par u) (S.key ω u) (S.route ω u d.2)
    hP.be hP.s hm (fun k hk => ?_) fun k j t => ?_) <;> rw [nd_zero (S.par u) hP.s]
  · exact hs k hk
  · rfl

lemma digest_some {p R d} (h : S.digest ω p R = some d) : S.G p.1 (S.ak ω p.1) R d.1 p.2 = some d.2 := by
  obtain ⟨c, _, hc⟩ := List.exists_of_findSome?_eq_some h
  obtain ⟨D, hD, rfl⟩ := Option.map_eq_some_iff.1 hc
  exact hD

lemma sign_some {p R σ} : S.sign ω p R = some σ ↔
    ∃ d, S.digest ω p R = some d ∧ S.Signs ω p.1 d.2 ∧ S.rowsOf ω p.1 R d = σ := by
  simp [sign, Option.bind_eq_some_iff]

theorem sign_verifies (hP : Shape S.P) (hG : ∀ u k R c m D, S.G u k R c m = some D → S.Masked D.1)
    (p : Fin U × Msg) (R σ) (h : S.sign ω p R = some σ) : S.Vf p.1 (S.ak ω p.1) p.2 σ := by
  obtain ⟨d, hd, hs, rfl⟩ := (S.sign_some ω).1 h
  exact ⟨d.2, S.digest_some ω hd, S.rows_accept ω hP _ _ d (hG _ _ _ _ _ _ (S.digest_some ω hd)) hs⟩

/-! Proof of Theorem 7. -/

lemma relay_run (T : Play n K L X Rnd Msg C U) :
    let r := T.run (S.device coin ω)
    let r' := (S.relay ω T).run (S.draw coin ω)
    r'.2 = (r.2.1, r.2.2.R, r.2.2.c) ∧ (∀ p, (true, p) ∈ r'.1 ↔ S.Released coin ω r.1 p) ∧
      ∀ p, p ∈ r'.1.map Prod.snd → p ∈ r.1.map Prod.snd := by
  induction T with
  | done o => simp [relay, Strat.run, Released]
  | ask c k ih =>
    obtain ⟨b, p⟩ := c
    have sg : (S.sign ω p (coin p)).isSome ↔ ∃ d, S.digest ω p (coin p) = some d ∧ S.Signs ω p.1 d.2 := by
      simp only [Option.isSome_iff_exists, S.sign_some]
      exact ⟨fun ⟨_, d, h⟩ => ⟨d, h.1, h.2.1⟩, fun ⟨d, h⟩ => ⟨_, d, h.1, h.2, rfl⟩⟩
    obtain ⟨i1, i2, i3⟩ := ih (S.device coin ω (b, p))
    by_cases c : b ∧ ∃ d, S.digest ω p (coin p) = some d ∧ S.Signs ω p.1 d.2
    · obtain rfl : b = true := c.1
      simp only [relay, Strat.run, draw, c.2, and_self, if_true, Option.bind_some]
      refine ⟨i1, fun p' => ?_, fun p' h => ?_⟩
      · simp only [Released, List.mem_cons, Prod.mk.injEq, Bool.true_eq_false, false_and, false_or, true_and]
        refine (or_congr_right (i2 p')).trans ⟨?_, fun h => h.1.imp_right fun a => ⟨a, h.2⟩⟩
        rintro (rfl | h)
        · exact ⟨Or.inl rfl, sg.2 c.2⟩
        · exact ⟨Or.inr h.1, h.2⟩
      · simp only [List.map_cons, List.mem_cons] at h ⊢
        rcases h with h | h | h
        exacts [Or.inl h, Or.inl h, Or.inr (i3 _ h)]
    · have e : S.device coin ω (b, p) = (S.digest ω p (coin p), none) := by
        unfold device
        cases b with
        | false => rfl
        | true => rw [if_pos rfl, Option.not_isSome_iff_eq_none.1 fun h => c ⟨rfl, sg.1 h⟩]
      simp only [relay, Strat.run, draw, if_neg c, ← e]
      refine ⟨i1, fun p' => ?_, fun p' h => ?_⟩
      · simp only [Released, List.mem_cons, Prod.mk.injEq, Bool.true_eq_false, false_and, false_or]
        refine (i2 p').trans ⟨fun h => ⟨Or.inr h.1, h.2⟩, fun h => ⟨h.1.resolve_left ?_, h.2⟩⟩
        rintro ⟨rfl, rfl⟩
        exact c ⟨rfl, sg.1 h.2⟩
      · simp only [List.map_cons, List.mem_cons] at h ⊢
        exact h.imp_right (i3 _)

/-- the forger's output is accepted, and has a second preimage of a label or of a pattern -/
def RowHit : Prop :=
  let o := (S.play coin ω A).2
  ∃ D, S.G o.1.1 (S.ak ω o.1.1) o.2.R o.2.c o.1.2 = some D ∧
    Accept (S.par o.1.1) ⟨D.1, D.2, o.2.e⟩ o.2.sx o.2.sB (S.ak ω o.1.1) ∧
    ((∃ ρ, SPre (S.par o.1.1) (S.key ω o.1.1) ⟨D.1, D.2, o.2.e⟩ o.2.sx o.2.sB ρ) ∨
      ∃ k < S.P.D, LinkHit (S.par o.1.1) (S.key ω o.1.1) ⟨D.1, D.2, o.2.e⟩ o.2.sx o.2.sB k)

lemma RowHit.found (h : S.RowHit coin ω A) : S.Found coin ω (S.toFinder A) := by
  obtain ⟨D, g, acc, c⟩ := h
  set o := (S.play coin ω A).2 with ho
  obtain ⟨ρ, us, hit⟩ : ∃ ρ, Used S.P ρ ∧ S.Hits ω ⟨o.1.1, ⟨D.1, D.2, o.2.e⟩, ρ, o.2.sx ρ, o.2.sB ρ⟩ := by
    rcases c with ⟨ρ, us, nh, n, e⟩ | ⟨k, hk, n, e⟩
    · refine ⟨ρ, us, acc.2.2.1, us, ?_, n, (if_neg fun ⟨k, c⟩ => nh k c).mpr e⟩
      rintro k j t (rfl : ρ = _)
      obtain ⟨_, _, _, c⟩ := (acc.2.2.2 k us.1).2.2 j us.2.2.1
      exact (c t us.2.2.2).1
    · exact ⟨.a (k+1) 0, ⟨hk, Nat.zero_le _⟩, acc.2.2.1, ⟨hk, Nat.zero_le _⟩, nofun, n, (if_pos ⟨k, rfl⟩).mpr e⟩
  unfold Found toFinder
  simp only [← ho, g, Option.bind_some]
  obtain ⟨p, e⟩ := Option.isSome_iff_exists.1 (List.find?_isSome.2
    ⟨_, List.mem_map.2 ⟨ρ, (mem_rows _ _).2 us, rfl⟩, decide_eq_true hit⟩ : (((rows S.P).map fun ρ =>
      (⟨o.1.1, ⟨D.1, D.2, o.2.e⟩, ρ, o.2.sx ρ, o.2.sB ρ⟩ : Point n K L X U)).find? (S.Hits ω)).isSome)
  exact ⟨p, e, by simpa using List.find?_some e⟩

/-- what the forger's view fixes -/
noncomputable def pub := (S.blk ω, fun u v => S.P.lab (S.val ω u v), S.headVal ω)

/-- the forger's output has a row that fits the label of a secret node v, neither opened nor lonely -/
def Guess (p : (Fin U × {v // Secret S.P v}) × X) : Prop :=
  let r := S.play coin ω A
  ∃ D ρ, S.G r.2.1.1 (S.ak ω r.2.1.1) r.2.2.R r.2.2.c r.2.1.2 = some D ∧
    Accept (S.par r.2.1.1) ⟨D.1, D.2, r.2.2.e⟩ r.2.2.sx r.2.2.sB (S.ak ω r.2.1.1) ∧ Used S.P ρ ∧ p.1.1 = r.2.1.1 ∧
    p.1.2.1 = nd S.P ⟨D.1, D.2, r.2.2.e⟩ ρ ∧ p.2 = r.2.2.sx ρ ∧ ¬ S.Known ω p.1.1 p.1.2 ∧ ¬ S.Lonely ω p.1.1 p.1.2 ∧
    (∀ m d t, S.Released coin ω r.1 (p.1.1, m) → S.digest ω (p.1.1, m) (coin (p.1.1, m)) = some d →
      S.bottom d.2 t ≠ p.1.2) ∧
    S.P.lab (S.F p.1.1 p.1.2 p.2 (r.2.2.sB ρ)) = S.P.lab (S.val ω p.1.1 p.1.2)

lemma pub_congr {ω ω' : Fin U × {v // Secret S.P v} → X} (e : S.pub ω' = S.pub ω) :
    S.ak ω' = S.ak ω ∧ S.digest ω' = S.digest ω ∧ S.route ω' = S.route ω ∧ S.Signs ω' = S.Signs ω ∧
      S.Known ω' = S.Known ω ∧ S.Lonely ω' = S.Lonely ω ∧ S.Released coin ω' = S.Released coin ω := by
  simp only [pub, Prod.mk.injEq] at e
  obtain ⟨e1, e2, e3⟩ := e
  have a : S.ak ω' = S.ak ω := funext fun u => congrFun (congrFun e2 u) _
  have d : S.digest ω' = S.digest ω := by funext p R; simp only [digest, a]
  have s : S.Signs ω' = S.Signs ω := by funext u D; simp only [Signs, e3]
  refine ⟨a, d, by funext u D; simp only [route, e3], s, ?_, ?_, ?_⟩
  · funext u v
    have : ∀ ω k l, hout (S.par u) (S.key ω u) (head (S.par u) k l) = S.headVal ω u k l := fun _ _ _ => rfl
    simp only [Known, OpenUp, this, e3]
  · funext u v; simp only [Lonely, e1, congrFun (congrFun e2 u) v]
  · funext Q p
    simp only [Released, Option.isSome_iff_exists, S.sign_some, d, s]
    exact propext (and_congr_right fun _ => ⟨fun ⟨_, d, h⟩ => ⟨_, d, h.1, h.2.1, rfl⟩, fun ⟨_, d, h⟩ => ⟨_, d, h.1, h.2.1, rfl⟩⟩)

lemma key_secret (u) (v : {v // Secret S.P v}) : S.key ω u v = ω (u, v) := by
  rw [key, if_neg (v.2.not_head _), base, dif_pos v.2]

/-- a second secret that fits node v changes the key only at v, and no label, block or head -/
lemma sibling (u) (v : {v // Secret S.P v}) (s : X)
    (hs : S.P.lab (S.F u v s (S.blk ω u v)) = S.P.lab (S.val ω u v)) :
    (∀ u' v', (u', v') ≠ (u, v.1) → S.key (Function.update ω (u, v) s) u' v' = S.key ω u' v') ∧
      S.pub (Function.update ω (u, v) s) = S.pub ω := by
  set ω' := Function.update ω (u, v) s
  have b : ∀ u' v', (u', v') ≠ (u, v.1) → S.base ω' u' v' = S.base ω u' v' := fun u' v' h => by
    unfold base
    split_ifs with c
    · exact Function.update_of_ne (by rintro ⟨⟩; exact h rfl) _ _
    · rfl
  have ns : ∀ u' v', ¬ Secret S.P v' → (u', v') ≠ (u, v.1) := fun u' v' c e => c ((Prod.mk.inj e).2 ▸ v.2)
  have nsel : ∀ k l, v.1 = .sel k l → off S.P k ≤ l.length := fun k l e => by
    have := v.2; rw [e] at this; exact this.elim
  have hb : ∀ u', hB (S.par u') (S.base ω' u') = hB (S.par u') (S.base ω u') := fun u' =>
    hB_sibling _ _ _ (fun v' c => b _ _ (ns _ _ c)) fun v' _ => by
      by_cases c : (u', v') = (u, v.1)
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj c
        rw [hout, ← S.blk_base ω _ _ nsel, base, base, dif_pos v.2, dif_pos v.2, ← S.key_secret ω, show ω' (u', v) = s from Function.update_self ..]
        exact hs
      · rw [b _ _ c]; rfl
  have k : ∀ u' v', (u', v') ≠ (u, v.1) → S.key ω' u' v' = S.key ω u' v' := fun u' v' h => by
    simp only [key, hb, b _ _ h]
  have fit : ∀ u' v', S.P.lab (S.F u' v' (S.key ω' u' v') (S.blk ω u' v')) = S.P.lab (S.val ω u' v') := fun u' v' => by
    by_cases c : (u', v') = (u, v.1)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj c
      rw [S.key_secret]; simpa [ω'] using hs
    · rw [k _ _ c]; rfl
  have bl : S.blk ω' = S.blk ω := funext fun u' =>
    hB_sibling _ _ _ (fun v' c => k _ _ (ns _ _ c)) fun v' _ => fit u' v'
  refine ⟨k, Prod.ext bl (Prod.ext (funext fun u' => funext fun v' => ?_) ?_)⟩
  · show S.P.lab (S.val ω' u' v') = S.P.lab (S.val ω u' v')
    rw [← fit u' v', ← bl]; rfl
  · funext u' j l
    show S.F u' _ (S.key ω' u' _) (S.blk ω' u' _) = _
    rw [bl, k _ _ (ns _ _ ?_)]; · rfl
    unfold head; split_ifs
    · exact id
    · exact fun c => c.2.1.ne rfl

variable [Fintype X]

lemma guess_half [Nonempty X] : cnt (fun ω => ∃ p, S.Guess coin ω A p)
    ≤ 2 * cnt fun ω => S.RowHit coin ω A ∧ ∃ p, S.Guess coin ω A p := by
  rcases isEmpty_or_nonempty (Fin U × {v // Secret S.P v}) with _ | _
  · exact (cnt_mono (q := fun _ => False) fun _ ⟨p, _⟩ => IsEmpty.false p.1).trans (by simp [cnt])
  have inv : ∀ x y p, (S.pub y, S.play coin y A) = (S.pub x, S.play coin x A) → S.Guess coin x A p →
      S.Guess coin y A p := fun x y p e h => by
    obtain ⟨e1, e2⟩ := Prod.mk.inj e
    obtain ⟨a1, a2, _, _, a5, a6, a7⟩ := S.pub_congr coin e1
    have a8 : ∀ u v, S.P.lab (S.val y u v) = S.P.lab (S.val x u v) := fun u v =>
      congrFun (congrFun (congrArg (·.2.1) e1) u) v
    simpa only [Guess, e2, a1, a2, a5, a6, a7, a8] using h
  refine (half (fun ω => (S.pub ω, S.play coin ω A)) _ (fun ω p => S.Guess coin ω A p)
    (fun x y e h => h.imp fun p => inv x y p e) inv (fun _ h => h) ?_).trans
    (Nat.mul_le_mul_left _ (cnt_mono ?_))
  · rintro x ⟨⟨u, v⟩, g⟩ _ ⟨D, ρ, _, _, _, _, _, _, nk, nl, nr, _⟩
    obtain ⟨s, s1, s2⟩ : ∃ s, s ≠ x (u, v) ∧ S.P.lab (S.F u v s (S.blk x u v)) = S.P.lab (S.val x u v) := by
      by_contra c
      refine nl ⟨x (u, v), ?_, fun s h => by_contra fun n => c ⟨s, n, h⟩⟩
      rw [← S.key_secret x u v]; rfl
    obtain ⟨k, e⟩ := S.sibling x u v s s2
    obtain ⟨_, a2, a3, a4, a5, _, _⟩ := S.pub_congr coin e
    have a8 := congrArg (·.1) e
    refine ⟨s, s1, Prod.ext e ?_⟩
    have up : S.up (Function.update x (u, v) s) = S.up x := by
      funext u' v'
      refine Prod.ext (congrFun (congrFun (congrArg (·.2.1) e) u') v') (Prod.ext (congrFun (congrFun a8 u') v') ?_)
      simp only [Scheme.up, a5]
      split_ifs with c
      · rw [k]; rintro ⟨⟩; exact nk c
      · rfl
    show S.play _ _ _ = _
    unfold play
    rw [up]
    refine Strat.run_congr _ fun c hc => ?_
    obtain ⟨b, p⟩ := c
    simp only [device, a2]
    cases b with
    | false => rfl
    | true =>
      simp only [if_true, sign, a2, a4]
      cases hd : S.digest x p (coin p) with
      | none => rfl
      | some d =>
        simp only [Option.bind_some]
        split_ifs with sg
        swap; · rfl
        simp only [rowsOf, a3, show S.blk (Function.update x (u, v) s) = S.blk x from a8]
        congr 3
        funext ρ'
        split_ifs with us
        swap; · rfl
        refine k _ _ fun c => ?_
        obtain ⟨rfl, c2⟩ := Prod.mk.inj c
        cases ρ' with
        | l k' j t => exact nk (Or.inr ⟨_, _, _, _, c2.symm, sg k' us.1, t, us.2.2.2, rfl⟩)
        | a k' r =>
          have hv := v.2
          rw [← c2] at hv
          simp only [nd] at hv c2
          split_ifs at hv c2 with h1 h2
          · exact hv
          · exact hv.2.2.1.ne rfl
          · obtain rfl : k' = S.P.D := le_antisymm us.1 (not_lt.1 h1)
            exact nr p.2 d r ⟨hc, Option.isSome_iff_exists.2 ⟨_, (S.sign_some x).2 ⟨d, hd, sg, rfl⟩⟩⟩ hd c2
  · rintro x ⟨h, ⟨⟨u, v⟩, g⟩, ⟨D, ρ, g1, acc, us, rfl, e, rfl, _, _, _, fit⟩, ne⟩
    refine ⟨⟨D, g1, acc, Or.inl ⟨ρ, us, ?_, fun h => ne ?_, ?_⟩⟩, h⟩
    · rintro k rfl
      have hv := v.2
      simp only at e
      rw [e] at hv
      simp only [nd] at hv
      split_ifs at hv
      exacts [hv, hv.2.2.1.ne rfl, hv.2.1.ne rfl]
    · exact h.1.trans ((congrArg _ e.symm).trans (S.key_secret x _ v))
    · simp only at e fit
      rw [e] at fit; exact fit

lemma forge_cases (hP : Shape S.P) (h : S.Forge coin ω q A) : S.Cover coin ω q (S.toCover A) ∨ S.HasLonely ω ∨
    S.RowHit coin ω A ∨ ∃ p, S.Guess coin ω A p := by
  obtain ⟨f1, f2, D, f3, acc⟩ := h
  set r := S.play coin ω A with hr
  obtain ⟨r1, r2, r3⟩ := S.relay_run coin ω (A (S.up ω))
  by_contra m
  simp only [not_or] at m
  obtain ⟨m1, m2, m3, m4⟩ := m
  have guess : ∀ ρ, Used S.P ρ → Secret S.P (nd S.P ⟨D.1, D.2, r.2.2.e⟩ ρ) →
      Hon (S.par r.2.1.1) (S.key ω r.2.1.1) ⟨D.1, D.2, r.2.2.e⟩ r.2.2.sx r.2.2.sB ρ →
      ¬ S.Known ω r.2.1.1 (nd S.P ⟨D.1, D.2, r.2.2.e⟩ ρ) →
      ∃ m d t, S.Released coin ω r.1 (r.2.1.1, m) ∧ S.digest ω (r.2.1.1, m) (coin (r.2.1.1, m)) = some d ∧
        S.bottom d.2 t = nd S.P ⟨D.1, D.2, r.2.2.e⟩ ρ := fun ρ us sc hon nk => by
    by_contra c
    refine m4 ⟨((_, ⟨_, sc⟩), _), D, ρ, f3, acc, us, rfl, rfl, rfl, nk, fun l => m2 ⟨_, _, ρ, acc.2.2.1, us, sc, l⟩,
      fun m d t a b e => c ⟨m, d, t, a, b, e⟩, ?_⟩
    show S.P.lab (S.F _ _ (r.2.2.sx ρ) _) = _
    rw [hon.1, hon.2]; rfl
  rcases forge (S.par r.2.1.1) (S.key ω r.2.1.1) _ _ _ (S.shape_par hP _)
    {p : Msg × Fin C × Digits n | S.Released coin ω r.1 (r.2.1.1, p.1) ∧
      S.digest ω (r.2.1.1, p.1) (coin (r.2.1.1, p.1)) = some p.2} (·.2.2.1) (·.2.2.2) acc with
    c | c | ⟨k, j, t, us, rg, hon, no⟩ | ⟨t, t0, tn, hon, no⟩ | c
  · exact m3 ⟨D, f3, acc, Or.inl c⟩
  · exact m3 ⟨D, f3, acc, Or.inr c⟩
  · have sc : Secret S.P (nd S.P ⟨D.1, D.2, r.2.2.e⟩ (.l k j t)) := ⟨us.1, pre_length _ _, us.2.1, us.2.2.1, rg⟩
    obtain ⟨_, _, _, _, _, e⟩ := guess (.l k j t) us sc hon (by
      rintro (c | ⟨_, _, _, _, ⟨⟩, c⟩)
      exacts [c sc, no c])
    cases e
  · have e : nd S.P ⟨D.1, D.2, r.2.2.e⟩ (.a S.P.D t) = S.bottom D t := by simp [nd, bottom]
    have sc : Secret S.P (nd S.P ⟨D.1, D.2, r.2.2.e⟩ (.a S.P.D t)) := by rw [e]; exact ⟨pre_length _ _, t0, tn⟩
    obtain ⟨m, d, t', a, b, c⟩ := guess (.a S.P.D t) ⟨le_rfl, by simp [len, tn]⟩ sc hon (by
      rintro (c | ⟨_, _, _, _, c, _⟩)
      · exact c sc
      · rw [e] at c; cases c)
    exact no (m, d) ⟨a, b⟩ t' c.symm
  · refine m1 ?_
    unfold Cover toCover
    simp only [r1]
    refine ⟨fun u T hT => f1 u T fun m hm => r3 _ (hT m hm), fun c => f2 ((r2 _).1 c), D, f3, fun t _ tn => ?_⟩
    obtain ⟨⟨m, d⟩, ⟨a, b⟩, e, mt⟩ := c t tn
    refine ⟨m, d, t, (r2 _).2 a, b, ?_⟩
    unfold bottom
    congr 1
    refine Prod.ext rfl (funext fun p => ?_)
    simp only [addr]
    split_ifs with y
    · exact congrArg some (mt p (y.2.resolve_left (Nat.not_lt_zero _)) y.1)
    · rfl

variable [Fintype Rnd] [Fintype Msg] [DecidableEq Msg]

/-- randomizers and secrets -/
abbrev Tables := (Fin U × Msg → Rnd) × (Fin U × {v // Secret S.P v} → X)

/-- Theorem 7 once K is replaced by random tables and foreign keys are refused, for classical forgers. -/
theorem forge_le (hP : Shape S.P) :
    pr (fun s : S.Tables => S.Forge s.1 s.2 q A) ≤ pr (fun s : S.Tables => S.Cover s.1 s.2 q (S.toCover A))
      + 2 * pr (fun s : S.Tables => S.Found s.1 s.2 (S.toFinder A)) + pr fun s : S.Tables => S.HasLonely s.2 := by
  haveI : Nonempty X := ⟨S.ctr 0⟩
  have h1 : cnt (fun s : S.Tables => ∃ p, S.Guess s.1 s.2 A p)
      ≤ 2 * cnt fun s : S.Tables => S.RowHit s.1 s.2 A ∧ ∃ p, S.Guess s.1 s.2 A p := by
    rw [cnt_prod, cnt_prod, mul_sum]
    exact sum_le_sum fun a _ => S.guess_half a A
  have h2 := cnt_split (fun s : S.Tables => S.RowHit s.1 s.2 A) fun s => ∃ p, S.Guess s.1 s.2 A p
  have h3 : cnt (fun s : S.Tables => S.Forge s.1 s.2 q A) ≤ _ :=
    (cnt_mono fun s hs => ?_).trans ((cnt_or (fun s : S.Tables => S.Cover s.1 s.2 q (S.toCover A)) _).trans
      (Nat.add_le_add_left ((cnt_or (fun s : S.Tables => S.HasLonely s.2) _).trans (Nat.add_le_add_left
        (cnt_or (fun s : S.Tables => S.RowHit s.1 s.2 A ∧ ¬ ∃ p, S.Guess s.1 s.2 A p)
          fun s => ∃ p, S.Guess s.1 s.2 A p) _)) _))
  swap
  · refine (S.forge_cases s.1 s.2 q A hP hs).imp_right (Or.imp_right ?_)
    tauto
  have h4 : cnt (fun s : S.Tables => S.RowHit s.1 s.2 A) ≤ cnt fun s : S.Tables => S.Found s.1 s.2 (S.toFinder A) :=
    cnt_mono fun s => RowHit.found S s.1 s.2 A
  unfold pr
  rw [← mul_div_assoc, ← add_div, ← add_div]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  exact_mod_cast (by omega : cnt (fun s : S.Tables => S.Forge s.1 s.2 q A)
    ≤ cnt (fun s : S.Tables => S.Cover s.1 s.2 q (S.toCover A))
      + 2 * cnt (fun s : S.Tables => S.Found s.1 s.2 (S.toFinder A)) + cnt fun s : S.Tables => S.HasLonely s.2)

#print axioms signs
#print axioms sign_verifies
#print axioms forge_le
end Scheme
end CodedHypertree
