import Words
import Fold
import SignatureVerifier
/-! The trees, the layout of the chains and the numbers of the line signature, and Theorem 9 for its verifiers. -/
open Finset BigOperators
namespace AesLineSignature
open Line Line.Par OracleChains
set_option linter.unusedSectionVars false
set_option exponentiation.threshold 4000
set_option maxRecDepth 4000

section tree
variable {Pay Dt Lb Y : Type} [DecidableEq Dt] (D0 D1 : Finset Dt)
def lists : ℕ → Finset (List Dt)
  | 0 => D0.image ([·])
  | j + 1 => image₂ List.cons D1 (lists j)
lemma lists_len (j w) (h : w ∈ lists D0 D1 j) : w.length = j + 1 := by
  induction j generalizing w with
  | zero => obtain ⟨_, _, rfl⟩ := mem_image.1 h; rfl
  | succ j ih => obtain ⟨_, _, _, h', rfl⟩ := mem_image₂.1 h; simp [ih _ h']
lemma lists_card (j) : (lists D0 D1 j).card ≤ D1.card ^ j * D0.card := by
  induction j with
  | zero => simpa [lists] using card_image_le
  | succ j ih => exact (card_image₂_le ..).trans (by rw [pow_succ', mul_assoc]; gcongr)

/-- 15 trees of N+1 leaves; c+1 chained leaf calls, then a-ary nodes; h+1 levels -/
def tr (h c a N k : ℕ) (ch : c ≤ h) (a0 : 0 < a) (k1 : 1 ≤ k)
    (slot : Pay → Fin (h + 1) × Fin 15 × Fin (N + 1) → Lb) (dt : ℕ → Pay → Dt)
    (d0 : ∀ p, dt 0 p ∈ D0) (d1 : ∀ l p, dt (l + 1) p ∈ D1) (lab : Y → Lb) :
    Tr (Fin (h + 1) × Fin 15 × Fin (N + 1)) Pay Dt Lb (Fin 15 × Fin (N + 1)) Y where
  h := h + 1
  c := c + 1
  c0 := by omega
  ch := by omega
  ad p l := (⟨min l h, by omega⟩, p.1, ⟨p.2 / a ^ (l - c), (Nat.div_le_self _ _).trans_lt p.2.2⟩)
  lvl a := a.1
  hl p l hl := by simp only; omega
  up := by
    intro p p' l e
    simp only [Prod.mk.injEq, Fin.mk.injEq, true_and] at e ⊢
    refine ⟨e.1, ?_⟩
    rw [show l + 1 - c = (l - c) + (l + 1 - c - (l - c)) by omega, pow_add, ← Nat.div_div_eq_div_mul,
      ← Nat.div_div_eq_div_mul, e.2]
  slot := slot
  dt := dt
  lab _ := lab
  k _ := k
  k1 _ := k1
  Ar l := a ^ (l - c)
  hAr l b := ⟨(range (a ^ (l - c))).image fun i => (b.2.1, Fin.ofNat _ (a ^ (l - c) * b.2.2 + i)),
    card_image_le.trans (by simp), by
      rintro ⟨e, x⟩ rfl
      exact mem_image.2 ⟨x % a ^ (l - c), mem_range.2 (Nat.mod_lt _ (by positivity)), by
        simp [Nat.div_add_mod]⟩⟩
  WW := univ ×ˢ (range (c + 1)).biUnion (lists D0 D1)
  hWW := by
    rintro p w pay (rfl | h) hl <;> simp only [mem_product, mem_univ, true_and, mem_biUnion, mem_range] at *
    · exact ⟨0, by omega, mem_image.2 ⟨_, d0 _, rfl⟩⟩
    · obtain ⟨j, _, h⟩ := h
      rw [lists_len _ _ _ _ h] at hl ⊢
      exact ⟨j + 1, hl, mem_image₂_of_mem (d1 _ _) h⟩
end tree

lemma thr {M b a s : ℕ} {x : ℝ} (hM : M ≤ 2 ^ b) (hx : x * (3 * 2 ^ a) ≤ s) (hs : b + 200 ≤ a * s) :
    Sys.Thr (1 / 2 ^ 200) M x s := by
  have s0 : (0 : ℝ) < s := by have : 0 < s := Nat.pos_of_ne_zero (by rintro rfl; omega); positivity
  have p1 : (1 : ℝ) ≤ 2 ^ a := one_le_pow₀ one_le_two
  refine ⟨s / (3 * 2 ^ a), by positivity, (le_div_iff₀ (by positivity)).2 hx,
    div_le_self s0.le (by linarith), ?_⟩
  have e : Real.exp 1 * (s / (3 * 2 ^ a)) / s ≤ 1 / 2 ^ a := by
    have := Real.exp_one_lt_three.le
    rw [show Real.exp 1 * (s / (3 * 2 ^ a)) / s = (Real.exp 1 / 3) / 2 ^ a by field_simp]
    gcongr; linarith
  calc _ ≤ (2 : ℝ) ^ b * (1 / 2 ^ a) ^ s := by gcongr; exact_mod_cast hM
    _ ≤ 2 ^ b * (1 / 2) ^ (b + 200) := by
        rw [← one_div_pow, ← pow_mul]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) hs) (by positivity)
    _ = _ := by rw [one_div_pow, pow_add]; field_simp

variable {E Wd : Type} [Field E] [Field Wd] [Algebra B E] [CharP E 2] [CharP Wd 2] [Fintype E] [Fintype Wd]
  [DecidableEq Wd]
/-- the four output words of a hash call -/
abbrev Out (Wd : Type) := (Wd × Wd) × Wd × Wd
/-- address salts and nonces -/
abbrev Fs := Fin (2 ^ 36)
/-- what a chain call reads besides its state: the address salt and eight words -/
abbrev Dat (Wd : Type) := Fs × (Fin 8 → Wd)
/-- a tree call (salt, level, tree, index, twelve words) or a chain call (class, state, data) -/
abbrev Pt (Wd : Type) := (Fs × (Fin 10 × Fin 15 × Fin 256) × (Fin 12 → Wd)) ⊕ (ℕ × Out Wd × Dat Wd)
/-- word n of the data of a round, whose calls are listed newest first -/
def wd (l : List (Dat Wd)) (n : ℕ) : Wd := (l.reverse[n / 8]?).elim 0 (·.2 (Fin.ofNat _ n))
variable (Wd) in
/-- six leaf calls (salt or label, then nine words), then four levels of 4-ary nodes, with labels of three words -/
noncomputable def tree192 := tr (Pay := Fin 12 → Wd) (Dt := Fin 9 → Wd) (Lb := (Wd × Wd) × Wd) univ univ
  9 5 4 255 2 (by omega) (by omega) (by omega)
  (fun w a => let c := if a.1.1 < 5 then 0 else 3 * (a.2.2.1 % 4)
    ((w (Fin.ofNat _ c), w (Fin.ofNat _ (c + 1))), w (Fin.ofNat _ (c + 2))))
  (fun _ w i => w (Fin.ofNat _ (3 + i))) (fun _ => mem_univ _) (fun _ _ => mem_univ _)
  fun y : Out Wd => (y.1, y.2.1)

namespace Env
variable (η : Env E Wd)
include η in
lemma hY : (Fintype.card (Out Wd) : ℝ) = 2 ^ 256 := by simp only [Fintype.card_prod, η.card]; norm_num
include η in
lemma hW' : (Set.univ : Set Wd).ncard = 2 ^ 64 := by rw [Set.ncard_univ, η.hW]
/-- the element of E in words n and n + 1 of a round -/
def el (l : List (Dat Wd)) (n : ℕ) : E := η.pr (wd l n, wd l (n + 1))
/-- unpacking the words of a content -/
def cont (wd : ℕ → Wd) : Cont B E I (Fin 4) :=
  let get : ℕ → E := fun n => η.pr (wd (2 * n), wd (2 * n + 1))
  let off : ℕ → ℕ := fun j => if j = 0 then 0 else 1 + 5 * j
  ((fun j => η.un (get (if j.1 then off (j.2.1 / 2) + 2 * (j.2.1 % 2)
      else off ((j.2.1 - 1).1 / 2) + 1 + 2 * ((j.2.1 - 1).1 % 2))) j.2.2,
    fun m => get (off (m + 1) + 4)), get 4, get 5)
/-- the content held by the six blocks of a leaf -/
def asm (w : List (Fin 9 → Wd)) := η.cont fun n => (w.reverse[n / 9]?).elim 0 (· (Fin.ofNat _ n))

include η in
lemma lab_prob192 (a b) : Pr ((tree192 Wd).lab a · = b) ≤ 1 / 2 ^ 192 := by
  rw [Pr_eq, η.hY]
  have := (Set.ncard_le_ncard_of_injOn (s := {y | (tree192 Wd).lab a y = b}) (t := Set.univ) (·.2.2)
    (fun _ _ => trivial) (by rintro ⟨_, _, _⟩ rfl ⟨_, _, _⟩ ⟨⟩ ⟨⟩; rfl)).trans η.hW'.le
  refine le_trans (div_le_div_of_nonneg_right (Nat.cast_le.2 this) (by positivity)) (by norm_num)
lemma chal {n k : ℕ} (hn : n ≤ 64) {φ : Wd × Wd → E} (hφ : Function.Injective φ) {p : E → Prop}
    (h : {a | p a}.ncard ≤ k) : Pr (fun y : Out Wd => y.2.2 ∈ η.low n ∧ p (φ y.1)) ≤ k / 2 ^ (128 + n) := by
  refine (nc_fib (c := fun y : Out Wd => φ y.1) (f := 2 ^ 64 * 2 ^ (64 - n)) (fun a =>
    (Set.ncard_le_ncard_of_injOn (t := Set.univ ×ˢ η.low n) (·.2) (fun _ h => ⟨trivial, h.1⟩)
    fun _ h _ h' e => Prod.ext (hφ (h.2.trans h'.2.symm)) e).trans (by
      rw [Set.ncard_prod, η.hW']; exact Nat.mul_le_mul_left _ (η.hlow n hn).le)) p h).trans_eq ?_
  rw [η.hY, show 256 = 64 + (64 - n) + (128 + n) by omega, pow_add, pow_add]; push_cast; field_simp; norm_num

section host
variable (κ : Fin 10 → E) (ψ Δ t : E) (v : Fin 15 → Cont B E I (Fin 4)) (y0 : Out Wd)
/-- after round 4 (one call), the event B_4; after round 5 (five more calls), the check of V' -/
def Host (l : List (Dat Wd × Out Wd)) : Prop := ∃ l5, ∃ e : Dat Wd × Out Wd, l = l5 ++ [e] ∧ e.2.2.2 ∈ η.low 5 ∧
  ((l5 = [] ∧ Fold4 η.be κ ψ Δ (η.S.mB v) (η.S.mM v) t (fun i => η.el [e.1] (2 * i)) (η.pr e.2.1)) ∨
   (l5.length = 5 ∧ (top y0 l5).2.2 ∈ η.low 7 ∧ Fold5 η.be κ ψ Δ (η.S.mB v) (η.S.mM v) t
      (fun i => η.el [e.1] (2 * i)) (η.pr e.2.1) (fun k => η.el (l5.map (·.1)) (2 * (k - 1)))
      (η.pr (top y0 l5).1 ^ 2 ^ 32)))
/-- **Lemma 5, round 4** -/
theorem host4 (hψ : ψ ≠ 0) (hΔ : Δ ≠ 0) (h : Z (rel _ _ η.G' η.hG' κ : Rel η.S) (ψ ^ 2 ^ 4) (η.S.mB v) (η.S.mM v) Δ ≠ t) (d) :
    Pr (fun y => η.Host κ ψ Δ t v y0 [(d, y)]) ≤ 4 / 2 ^ 133 := by
  refine (Pr_mono ?_).trans ((η.chal (n := 5) (by omega) η.pr.injective
    (round4 η.be κ ψ Δ _ _ _ _ _ t (fun i => η.el [d] (2 * i)) hψ hΔ h)).trans_eq (by norm_num))
  rintro y ⟨l5, e, q, z, ⟨rfl, b⟩ | ⟨n, -⟩⟩
  · cases q; exact ⟨z, b⟩
  · have := congrArg List.length q; rw [List.length_append, n] at this; simp at this
/-- **Lemma 5, round 5** -/
theorem host5 (hψ : ψ ≠ 0) (hΔ : Δ ≠ 0) (l e) (h : ¬ η.Host κ ψ Δ t v y0 [e]) (d) :
    Pr (fun y => η.Host κ ψ Δ t v y0 ((d, y) :: (l ++ [e]))) ≤ 18 / 2 ^ 135 := by
  have k : ∀ y l5 e', (d, y) :: (l ++ [e]) = l5 ++ [e'] → l5 = (d, y) :: l ∧ e' = e := fun y l5 e' q => by
    simpa [eq_comm] using List.append_inj' (s₁ := (d, y) :: l) q rfl
  by_cases z : e.2.2.2 ∈ η.low 5
  swap
  · refine (Pr_false ?_).trans_le (by positivity)
    rintro y ⟨l5, e', q, z', -⟩
    exact z ((k _ _ _ q).2 ▸ z')
  refine (Pr_mono ?_).trans ((η.chal (n := 7) (by omega) ((frob_inj 32).comp η.pr.injective)
    (round5 η.be κ ψ Δ _ _ t _ hψ hΔ _ (fun k => η.el (d :: l.map (·.1)) (2 * (k - 1)))
      fun b => h ⟨[], e, rfl, z, .inl ⟨rfl, b⟩⟩)).trans_eq (by norm_num))
  rintro y ⟨l5, e', q, -, b⟩
  obtain ⟨rfl, rfl⟩ := k _ _ _ q
  exact (b.resolve_left fun b => by simp at b).2
end host

/-- the layout of Section B; kap is the table of key data -/
noncomputable def wire (kap : Out Wd → Fin 10 → E) : Wire η.S (tree192 Wd) Fs (Dat Wd) ((Wd × Wd) × Wd) where
  n1 := 6
  n2 := 0
  n3 := 6
  salt l := l.getLast?.elim 0 (·.1)
  root l a := ((wd l (4 + 3 * a.2.1), wd l (5 + 3 * a.2.1)), wd l (6 + 3 * a.2.1))
  rel ak _ := rel _ _ _ _ (kap ak)
  R l := (η.el l 0, η.el l 2)
  P l e := ((wd l (3 * e), wd l (3 * e + 1)), wd l (3 * e + 2))
  A l j := η.el l (45 + 2 * j.log2)
  xs := id
  asm := η.asm
  p0 := LinearMap.pi fun j => .proj (false, 1, j.2.2) ∘ₗ .fst _ _ _ ∘ₗ .fst _ _ _
  hp0 w w' h := by
    funext j
    simp only [← List.head?_reverse, List.head?_eq_getElem?] at h
    simp [asm, cont, h, -List.getElem?_reverse]
  g y := (η.pr y.1, η.pr y.2)
  hg := η.pr.injective.prodMap η.pr.injective
  z2 y := y.2.2 ∈ η.low 6 ∧ η.pr y.1 ≠ 0
  c2 y := (y.1, y.2.1)
  f2 := 2 ^ 58
  h2 a := (Set.ncard_le_ncard_of_injOn (·.2.2) (fun _ h => h.1.1) (by
    rintro ⟨_, _, _⟩ ⟨_, rfl⟩ ⟨_, _, _⟩ ⟨_, ⟨⟩⟩ ⟨⟩; rfl)).trans (η.hlow 6 (by omega)).le
  γ := id
  hγ := Function.injective_id
  al c := η.pr c.1 ^ 2 ^ 4
  fa := 2 ^ 64
  hal a := (Set.ncard_le_ncard_of_injOn (t := Set.univ) (·.2) (fun _ _ => trivial) (fun _ h _ h' e =>
    Prod.ext (η.pr.injective (frob_inj 4 (h.trans h'.symm))) e)).trans η.hW'.le
  z3 y := ((η.raw y.1).2 = 0 ∧ y.2.1 ∈ η.low 4) ∧ (η.raw y.1).1 ≠ 0
  x y := (η.raw y.1).1
  f3 := 2 ^ 60 * 2 ^ 64
  h3 a := (Set.ncard_le_ncard_of_injOn (t := η.low 4 ×ˢ Set.univ) (·.2) (fun _ h => ⟨h.1.1.2, trivial⟩)
    (fun _ h _ h' e => Prod.ext (η.raw_bij.1 (Prod.ext (h.2.trans h'.2.symm)
      (h.1.1.1.trans h'.1.1.1.symm))) e)).trans (by
        rw [Set.ncard_prod, η.hW']; exact Nat.mul_le_mul_right _ (η.hlow 4 (by omega)).le)
  q _ := 1 / 2 ^ 192
  q0 _ := by positivity
  hq := η.lab_prob192
  Hst ak _ l2 l3 v := η.Host (kap ak) (η.pr (top ak l2).1) (η.S.Dx (η.raw (top ak l3).1).1)
    (∑ j ∈ η.S.J, η.el (l3.map (·.1)) (45 + 2 * j.log2) * η.S.Dx (η.raw (top ak l3).1).1 ^ (16 - j)) v ak
  hH ak l1 l2 l3 v l4 d z2 z3 h h' := by
    have hΔ : η.S.Dx (η.raw (top ak l3).1).1 ≠ 0 := fun e => z3.2 (η.S.Dx_inj (e.trans (by simp [Dx])))
    rw [η.hY, show η.S.d = 16 from rfl]
    rcases l4.eq_nil_or_concat' with rfl | ⟨l, e, rfl⟩
    · exact (η.host4 _ _ _ _ _ _ z2.2 hΔ h d).trans (by norm_num)
    · exact (η.host5 _ _ _ _ _ _ z2.2 hΔ l e (h' _ (List.suffix_append _ _) (by simp)) d).trans (by norm_num)

include η in
lemma wild_count192 : (tree192 Wd).WW.card + 1 ≤ 2 ^ 3471 := by
  have : (tree192 Wd).WW.card ≤ 3840 * (6 * 2 ^ 3456) := by
    refine (card_product _ _).trans_le (Nat.mul_le_mul (by simp) ((card_biUnion_le_card_mul _ _
      (2 ^ 3456) fun j hj => (lists_card _ _ j).trans ?_).trans_eq (by rw [card_range])))
    rw [card_univ, Fintype.card_fun, η.card, ← pow_succ, ← pow_mul, ← pow_mul, Fintype.card_fin]
    exact Nat.pow_le_pow_right two_pos (by have := mem_range.1 hj; omega)
  exact (Nat.succ_le_succ this).trans (by decide +kernel)

def c2 (n : ℕ) : ℕ := n * (n - 1) / 2
def enN (P : ℕ) : ℕ := max (c2 (P + 1) * 24 ^ 2) (max ((P + 19 * 2 ^ 64) * 2 ^ 58) (16 * (2 ^ 60 * 2 ^ 64)))
def en192 (c : ℕ × ℕ) : ℕ := enN (15 * c2 (256 * 2 ^ 10 + c.1 + c.2 * 2 ^ 9))
def nx192 (l : ℕ) (c : ℕ × ℕ) : ℕ × ℕ :=
  if 6 ≤ l + 1 then (c.1 + (4 ^ (l - 5) * 2 ^ l + c.2 * 2 ^ (l - 1)), c.2)
  else (c.1, c.2 + (4 ^ (l - 5) * 2 ^ l + c.2 * 2 ^ (l - 1)))
def s0_192 (c : ℕ × ℕ) : ℕ := max ((3471 * (c.1 + c.2) + 200) / 8 + 1) (768 * (en192 c / 2 ^ 128 + 1))
def s1_192 (c : ℕ × ℕ) : ℕ := (3471 * (c.1 + c.2) + 200) / 56 + 6
lemma thr192 (c : ℕ × ℕ) : 3471 * (c.1 + c.2) + 200 ≤ 8 * s0_192 c ∧ 3471 * (c.1 + c.2) + 200 ≤ 56 * s1_192 c ∧
    en192 c * 768 ≤ s0_192 c * 2 ^ 128 ∧ 6 ≤ s1_192 c := by
  unfold s0_192 s1_192; generalize en192 c = e; omega
def grp192 (g : Bool) := nx192 (if g then 9 else 4)
lemma gB_le (l) (hl : l < 10) (c) : nx192 l c ≤ grp192 (decide (5 ≤ l)) c := by
  interval_cases l <;> simp [grp192, nx192, Prod.le_def] <;> omega
lemma reach_bound192 : ∀ l < 10, 2 ^ (10 - (l + 1)) * Sys.K grp192 s0_192 s1_192 2 (nx192 l (0, 0)) ≤ 2 ^ 58 := by decide +kernel

variable (kap : Out Wd → Fin 10 → E) (D0 : List (Pt Wd × Out Wd))
lemma lost_lazy (A : List (Pt Wd × Out Wd) → Pt Wd) (Q : ℕ) (hQ : Q ≤ 2 ^ 128) :
    Ex (step A) Q (fun D => χ (((tree192 Wd).Spread (D ++ D0) ∧ NoLong D) ∧ ∃ ρ, (η.wire kap).proto.bad D0 D ρ ∅)) [] ≤
      Q / 2 ^ 128 + Q.choose 4 / 2 ^ 549 + 90 / 2 ^ 200 := by
  set ω := η.wire kap
  have kk : ∀ i j, (tree192 Wd).kk i j = 2 ^ (j - i) := fun i j => by simp [Tr.kk, tree192, tr]
  have en : ∀ c, ω.en c = en192 c := fun c => by
    simp only [Wire.en, Wire.PP, kk, Nat.choose_two_right, Fintype.card_fin, en192, enN, c2,
      show ω.fa = 2 ^ 64 from rfl, show ω.f2 = 2 ^ 58 from rfl, show ω.f3 = 2 ^ 60 * 2 ^ 64 from rfl,
      show η.S.s - 1 = 19 from rfl, show η.S.n = 24 from rfl, show η.S.d = 16 from rfl,
      show (tree192 Wd).h - 0 = 10 from rfl, show (tree192 Wd).h - 1 = 9 from rfl,
      show 255 + 1 = 256 from rfl]
  have hn : ∀ (l : Fin (tree192 Wd).h) c, (tree192 Wd).nx l.1 c ≤ nx192 l.1 c := fun l c => by
    simp only [Tr.nx, kk]; exact le_rfl
  have Qr : (Q : ℝ) ≤ 2 ^ 128 := by exact_mod_cast hQ
  have cert : ∀ j c, (ω.proto.sys D0 _ hn).Cert grp192 s0_192 s1_192 (1 / 2 ^ 200) (1 / 2 ^ 183) Q j c := fun j => by
    induction j with
    | zero => exact fun _ => trivial
    | succ j ih =>
      intro c
      have m : ((tree192 Wd).cls c).card ≤ 2 ^ (3471 * (c.1 + c.2)) :=
        (Tr.cls_card c).trans (by rw [pow_mul]; exact Nat.pow_le_pow_left η.wild_count192 _)
      refine ⟨thr (a := 8) m ?_ (thr192 c).1, thr (a := 56) m ?_ (thr192 c).2.1,
        fun _ => ih _⟩
      · show (Q : ℝ) * (ω.en c / Fintype.card (Out Wd)) * _ ≤ _
        have h1 : (en192 c : ℝ) * 768 ≤ s0_192 c * 2 ^ 128 := by
          exact_mod_cast (thr192 c).2.2.1
        rw [en, η.hY]
        refine le_trans (b := (2 : ℝ) ^ 128 * ((en192 c : ℝ) / 2 ^ 256) * (3 * 2 ^ 8)) (by gcongr) (by linarith)
      · have : (6 : ℝ) ≤ s1_192 c := by exact_mod_cast (thr192 c).2.2.2
        linarith
  have q : ∀ l, ω.proto.q l = 1 / 2 ^ 192 := fun _ => rfl
  refine (ω.proto.list_binding D0 _ hn (fun l => decide (5 ≤ l.1)) grp192 ?_ s0_192 s1_192 (a := 1 / 2 ^ 128) 2
    (by positivity) (fun l => ?_) (fun l => cert _ _) ?_ (fun l => ?_) A).trans_eq ?_
  · exact fun l => gB_le l l.2
  · have : ((2 ^ (10 - (l.1 + 1)) : ℕ) : ℝ) ≤ (2 ^ 9 : ℕ) :=
      Nat.cast_le.2 (Nat.pow_le_pow_right two_pos (by omega))
    rw [kk, q]; exact (mul_le_mul_of_nonneg_right this (by positivity)).trans (by norm_num)
  · show (ω.en (0, 0) : ℝ) / Fintype.card (Out Wd) ≤ _
    rw [en, η.hY, show en192 (0, 0) = 2 ^ 128 by decide +kernel]; norm_num
  · have := (Nat.cast_le (α := ℝ)).2 (reach_bound192 l l.2)
    rw [kk, q, mul_right_comm, ← Nat.cast_mul]
    exact (mul_le_mul_of_nonneg_right this (by positivity)).trans (by norm_num)
  · rw [show (tree192 Wd).h = 10 from rfl]; simp [Sys.φ]; ring

variable {In : Type} [Fintype In] [DecidableEq In] [Nonempty In] (dec : In → Pt Wd)
/-- the probability, over a uniform function on In, that the log of Q queries by A has the property p;
dec reads a point as a tree call or a chain call -/
noncomputable def prob (A : List (In × Out Wd) → In) (Q : ℕ) (p : List (Pt Wd × Out Wd) → Prop) : ℝ :=
  𝔼 H : In → Out Wd, χ (p ((run A H Q []).map (Prod.map dec id)))

/-- **Theorem 9**: for every table of keys and every D0 -/
theorem list_binding (hd : Function.Injective dec) (A) (Q : ℕ) (hQ : Q ≤ 2 ^ 128) :
    prob dec A Q (fun D => ((tree192 Wd).Spread (D ++ D0) ∧ NoLong D) ∧ ∃ ρ, (η.wire kap).proto.bad D0 D ρ ∅) ≤
      Q / 2 ^ 128 + Q.choose 4 / 2 ^ 549 + 90 / 2 ^ 200 :=
  real dec hd (fun D => χ _) Q _ (fun A' => η.lost_lazy kap D0 A' Q hQ) A

lemma win_lazy (A : List (Pt Wd × Out Wd) → Pt Wd) (Q : ℕ) (hQ : Q ≤ 2 ^ 128) :
    Ex (step A) Q (fun D => χ ((tree192 Wd).Spread (D ++ D0) ∧ (η.wire kap).Win D0 D)) [] ≤
      Q / 2 ^ 128 + Q.choose 2 / 2 ^ 256 + Q.choose 4 / 2 ^ 549 + 90 / 2 ^ 200 := by
  have := add_le_add (η.lost_lazy kap D0 A Q hQ) (long A Q)
  rw [← Ex_add, η.hY] at this
  refine ((Ex_mono Q (fun D => χ_or fun h => ?_) _).trans this).trans_eq (by ring)
  have := (η.wire kap).win_bad h.2
  tauto
/-- an accepting run of V or V' without extraction, on top of any D0, unless there is a Triple -/
theorem sound_over (hd : Function.Injective dec) (A) (Q : ℕ) (hQ : Q ≤ 2 ^ 128) :
    prob dec A Q (fun D => (tree192 Wd).Spread (D ++ D0) ∧ (η.wire kap).Win D0 D) ≤
      Q / 2 ^ 128 + Q.choose 2 / 2 ^ 256 + Q.choose 4 / 2 ^ 549 + 90 / 2 ^ 200 :=
  real dec hd (fun D => χ _) Q _ (fun A' => η.win_lazy kap D0 A' Q hQ) A
include η in
/-- the probability of Triple -/
theorem triple192 (hd : Function.Injective dec) (A) (Q : ℕ) :
    prob dec A Q (fun D => ¬ (tree192 Wd).Spread D) ≤ Q.choose 3 / 2 ^ 384 := by
  refine real dec hd (fun D => χ (¬ (tree192 Wd).Spread D)) Q _ (fun A' => ?_) A
  obtain ⟨P, hP⟩ : ∃ P : Finset (Fs × (Fin 10 × Fin 15 × Fin 256)), ∀ a, a ∈ P := ⟨univ, mem_univ⟩
  refine ((Ex_mono Q (fun D => χ_mono fun s => ?_) _).trans (triple (tree192 Wd) A' P (q := 1 / 2 ^ 192)
    (by positivity) (fun a _ => η.lab_prob192 a.2) Q 2)).trans_eq (by ring)
  simp only [Tr.Spread, Tr.NoTriple, not_forall, not_le] at s
  obtain ⟨f, a, b, s⟩ := s
  exact ⟨(f, a), hP _, b, by rwa [Tr.cnt]⟩
include η in
/-- the probability of Long -/
theorem long256 (hd : Function.Injective dec) (A) (Q : ℕ) :
    prob dec A Q (fun D => ¬ NoLong D) ≤ Q.choose 2 / 2 ^ 256 :=
  real dec hd (fun D => χ _) Q _ (fun A' => (long A' Q).trans_eq (by rw [η.hY]; ring)) A
#print axioms list_binding
#print axioms sound_over
#print axioms triple192
#print axioms long256
-- The exact link counts of the 192-bit set by level, in whole bits.
#eval (List.range 10).map fun l => Nat.log2 (2 ^ (10 - (l + 1)) * Sys.K grp192 s0_192 s1_192 2 (nx192 l (0, 0)))
end Env
end AesLineSignature
