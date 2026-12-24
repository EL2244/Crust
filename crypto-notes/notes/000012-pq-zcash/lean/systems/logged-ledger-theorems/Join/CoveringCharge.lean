import Join.CoverBound
/-! The maximum of the covering charge, type by type, from certificates of numbers. Any system. -/
open Finset Classical
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
namespace LoggedLedger
open TapeTheorems TapeTheorems.CompiledLine TapeTheorems.CompiledLine.Car TapeTheorems.CompiledLine.Sys
/-- Bounds for one type. pL, pN bound T/W_d for leaves and nodes, p and ps bound T/W and T/W*. r, ℓ, ε, b, io, cb are the type's
own; rL, tL, wh, v bound leaves, rN, tN, F nodes among the children. (nL, ζL), bands (n, ζ, P) and (nH, ζH) bound Read. -/
structure Cert where
  (pL pN p ps wh vs xL F nL ζL nH ζH sw Pm M G m : ℝ)
  (r ℓ io cb nk v rL tL rN tN : ℕ)
  ε : ℕ → ℝ
  b : ℕ → ℕ
  bands : List (ℝ × ℝ × ℝ)
namespace Cert
variable (c : Cert)
noncomputable def gL : ℝ := (c.rL + 2) * c.pL + (c.tL + 2) * c.wh * c.p
noncomputable def gN : ℝ := (c.rN + 2) * c.pN + (c.tN + 2) * c.p
noncomputable def HL : ℝ := c.ζL + c.nL * (c.nk * c.pL + c.xL + (1 + c.vs) * c.ps)
noncomputable def H0 (n ζ : ℝ) : ℝ := ζ + n * (c.F * c.gN)
noncomputable def H1 (n ζ : ℝ) : ℝ := ζ + n * c.gN
def Leaf : Prop := ∀ i ≤ c.r, (1 / 2) ^ c.b i * (c.cb * (c.ε i + c.pL + (if i = 0 then c.wh * c.ℓ * c.p else 0) +
    if i = c.r then (c.v + 1) * c.ps else 0)) ≤ c.m
structure Node : Prop where
  pos : 0 ≤ c.pL ∧ 0 ≤ c.F ∧ 0 ≤ c.nH ∧ 0 ≤ c.ζH ∧ 0 ≤ c.Pm
  M : c.HL ≤ c.M ∧ c.H0 c.nH c.ζH ≤ c.M ∧ c.cb * c.M ≤ c.G ∧ (c.cb - 1) * c.M + c.H0 c.nH c.ζH + c.H1 c.nH c.ζH * c.Pm ≤ c.G
  bands : ∀ t ∈ c.bands, c.H0 t.1 t.2.1 + c.H1 t.1 t.2.1 * t.2.2 ≤ c.M
  node : ∀ i ≤ c.r, (1 / 2) ^ c.b i * (c.sw * (c.ε i + c.pN + if i = 0 then c.ℓ * c.p else 0) + if i = c.io then c.G else 0) ≤ c.m
end Cert
theorem mul_fold {T g : ℝ} (T0 : 0 ≤ T) (g0 : 0 ≤ g) (l : List ℝ) (h : ∀ x ∈ l, T * x ≤ g) : T * l.foldr max 0 ≤ g := by
  induction l with
  | nil => simpa
  | cons a l ih => rw [List.foldr_cons, mul_max_of_nonneg _ _ T0]
                   exact max_le (h a List.mem_cons_self) (ih fun x hx => h x (List.mem_cons_of_mem _ hx))

variable {S : Sys} (B : Heads S) (Ψ : S.Ty → S.Hd → S.Sl → ℝ) (T Ws : ℝ) (Wd : B.Kd → ℝ) (c : Cert) (id : S.Ty)
/-- A leaf within the bounds that c sets for leaves. -/
def Cert.Kid : Prop := S.leaf id ∧ S.last id ≤ c.rL ∧ S.t id ≤ c.tL ∧ S.v id ≤ c.v ∧ 1 + (S.v id : ℝ) / (S.e id + 1) ≤ c.wh ∧
  T / Wd (B.cls id) ≤ c.pL
/-- The type has the rounds, columns and errors of c, and grinds g bits more. -/
def Cert.Own (g : ℕ) : Prop := S.last id = c.r ∧ #(S.slots id) ≤ c.cb ∧ S.ℓ id ≤ c.ℓ ∧ T / S.W ≤ c.p ∧ T / Ws ≤ c.ps ∧
  ∀ i ≤ c.r, S.ε id i ≤ c.ε i ∧ c.b i + g ≤ S.b id i
/-- A slot holds leaves and hides nothing, or holds no leaf. -/
def Cert.Slot (hd : S.Hd) (s : S.Sl) : Prop := let l := S.types id hd s; let r := S.rp id hd s
  (Ψ id hd s = 0 ∧ (l.map fun j => T * xi B Wd j).sum ≤ c.xL ∧ #(l.map B.cls).toFinset ≤ c.nk ∧ S.vs id hd s ≤ c.vs ∧
    (∀ j ∈ l, S.leaf j ∧ T / Wd (B.cls j) ≤ c.pL) ∧ r.n ≤ c.nL ∧ r.ζ ≤ c.ζL) ∨
  (S.F id hd s ≤ c.F ∧ (∀ j ∈ l, ¬ S.leaf j ∧ S.last j ≤ c.rN ∧ S.t j ≤ c.tN ∧ T / Wd (B.cls j) ≤ c.pN) ∧
    ((∃ t ∈ c.bands, r.n ≤ t.1 ∧ r.ζ ≤ t.2.1 ∧ Ψ id hd s ≤ t.2.2) ∨ (r.n ≤ c.nH ∧ r.ζ ≤ c.ζH)))
/-- A node type of grade g. -/
structure Cert.At (g : ℕ) : Prop where
  node : ¬ S.leaf id
  own : c.Own T Ws id g
  (io : S.io id = c.io) (pN : T / Wd (B.cls id) ≤ c.pN)
  hd : ∀ hd, S.allowed id hd → ∑ s ∈ S.slots id, S.wn id hd s ≤ 2 ^ g * c.sw ∧ ∑ s ∈ S.slots id, Ψ id hd s ≤ 2 ^ g * c.Pm ∧
    ∀ s ∈ S.slots id, c.Slot B Ψ T Wd id hd s
variable {B Ψ T Ws Wd c id} (ok : S.OK) (Ψ0 : ∀ id hd s, 0 ≤ Ψ id hd s) (T0 : 0 ≤ T) (W0 : 0 < Ws) (Wd0 : ∀ k, 0 < Wd k)
include ok Ψ0 T0 W0 Wd0
omit Ψ0 W0 in
theorem Cert.Kid.xi (z : c.Kid B T Wd id) (h2 : T / S.W ≤ c.p) : T * xi B Wd id ≤ c.gL := by
  obtain ⟨l, y0, y1, -, y2, y3⟩ := z
  have := div_nonneg T0 (Wd0 (B.cls id)).le; have := div_nonneg T0 ok.W0.le; have : 0 ≤ c.wh := le_trans (by positivity) y2
  rw [LoggedLedger.xi, if_pos l]
  refine le_trans (le_of_eq (?_ : _ = (S.last id + 2) * (T / Wd (B.cls id)) +
    (S.t id + 2) * (1 + (S.v id : ℝ) / (S.e id + 1)) * (T / S.W))) ?_
  · ring
  · unfold Cert.gL; gcongr
theorem Cert.leaf_le (k : c.Leaf) (z : c.Kid B T Wd id) (o : c.Own T Ws id 0) (hd i) (hi : i ≤ S.last id) :
    (1 / 2) ^ S.b id i * ∑ s ∈ S.slots id, charge B Ψ T Ws Wd id hd s i ≤ c.m := by
  obtain ⟨l, -, -, y0, y1, h1⟩ := z
  obtain ⟨e, cb, y3, h2, h3, y4⟩ := o
  have p1 := div_nonneg T0 (Wd0 (B.cls id)).le; have p2 := div_nonneg T0 ok.W0.le; have p3 := div_nonneg T0 W0.le
  have := ok.ε0 id i; have := (y4 i (e ▸ hi)).1; have : 0 ≤ c.wh := le_trans (by positivity) y1
  simp only [sum_const, nsmul_eq_mul, charge, Sys.ΛL, Sys.w, Sys.wh, ind, l, not_true, false_and, true_and, e,
    if_true, if_false, one_mul, zero_mul, add_zero, zero_add, ite_mul, mul_ite, mul_zero, mul_div_assoc, mul_comm (T / Ws), mul_one, ite_add_ite]
  refine le_trans (mul_le_mul (pow_le_pow_of_le_one (by norm_num) (by norm_num) (y4 i (e ▸ hi)).2) ?_
    (by split_ifs <;> positivity) (by positivity)) (k i (e ▸ hi))
  gcongr <;> split_ifs <;> first | rfl | gcongr
/-- The charge of round i° at one slot. -/
theorem Cert.slot_le (k : c.Node) {g} (z : c.At B Ψ T Ws Wd id g) {hd s} (sl : c.Slot B Ψ T Wd id hd s) :
    let r := S.rp id hd s
    let x := (1 + Ψ id hd s) * r.ζ + r.n * T * (∑ k, ind (Holds B k id hd s) / Wd k + Xi B Wd (Ψ id hd s) (S.types id hd s) +
      ind (∃ k, Holds B k id hd s) / Ws) + T / Ws * (r.n * S.vs id hd s)
    x ≤ c.M ∨ x ≤ c.H0 c.nH c.ζH + c.H1 c.nH c.ζH * Ψ id hd s := by
  intro r g
  obtain ⟨-, -, -, h2, h3, -⟩ := z.own
  have p1 := fun k => div_nonneg T0 (Wd0 k).le; have p2 := div_nonneg T0 ok.W0.le; have p3 := div_nonneg T0 W0.le
  have q1 := (p1 _).trans z.pN; have q2 := p2.trans h2; have q3 := p3.trans h3
  obtain ⟨q0, cF, -⟩ := k.pos
  have n0 := r.n0; have ζ0 := r.ζ0; have P0 := Ψ0 id hd s
  have F0 := Main.F0 id hd s
  have X0 : 0 ≤ T * ((S.types id hd s).map (xi B Wd)).foldr max 0 := mul_nonneg T0 (Main.le_fold _).1
  have c0 : ∀ j, 0 ≤ S.cnt j := fun j => by unfold Sys.cnt; split_ifs <;> positivity
  have Y0 : 0 ≤ ((S.types id hd s).map fun j => S.cnt j * (T * xi B Wd j)).sum := List.sum_nonneg (List.forall_mem_map.mpr
    fun j _ => by have := c0 j; have := Wd0 (B.cls j); have := ok.W0; unfold xi; split_ifs <;> positivity)
  have i0 := ind_nonneg (∃ k, Holds B k id hd s); have i1 := ind_le_one (∃ k, Holds B k id hd s)
  have e : g = (1 + Ψ id hd s) * r.ζ + r.n * (∑ k, ind (Holds B k id hd s) * (T / Wd k) +
      (((S.types id hd s).map fun j => S.cnt j * (T * xi B Wd j)).sum + Ψ id hd s * (T * ((S.types id hd s).map (xi B Wd)).foldr max 0)) +
      (ind (∃ k, Holds B k id hd s) + S.vs id hd s) * (T / Ws)) := by
    have : ∑ k, ind (Holds B k id hd s) * (T / Wd k) = T * ∑ k, ind (Holds B k id hd s) / Wd k := by
      rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
    simp only [g, this, Xi, mul_left_comm (S.cnt _) T, List.sum_map_mul_left]; ring
  rcases sl with ⟨P, len, nk, v, all, a, b⟩ | ⟨f, all, band⟩
  · rw [List.map_congr_left (g := fun j => S.cnt j * (T * xi B Wd j)) fun j hj => by rw [Sys.cnt, if_pos (all j hj).1, one_mul]] at len
    have u : ∑ k, ind (Holds B k id hd s) * (T / Wd k) ≤ c.nk * c.pL := by
      refine (sum_le_sum (g := fun k => ind (k ∈ ((S.types id hd s).map B.cls).toFinset) * c.pL) fun k _ => ?_).trans ?_
      · by_cases h : Holds B k id hd s
        · obtain ⟨j, hj, l, rfl⟩ := h
          rw [ind_pos ⟨j, hj, l, rfl⟩, ind_pos (List.mem_toFinset.mpr (List.mem_map_of_mem hj))]
          exact mul_le_mul_of_nonneg_left (all j hj).2 zero_le_one
        · rw [ind_neg h, zero_mul]; exact mul_nonneg (ind_nonneg _) q0
      · rw [← sum_mul, sum_ind, filter_mem_eq_inter, univ_inter]
        gcongr
    have : 0 ≤ S.vs id hd s := List.sum_nonneg (List.forall_mem_map.mpr fun _ _ => mul_nonneg (ind_nonneg _) (Nat.cast_nonneg _))
    have := sum_nonneg (s := univ) fun k _ => mul_nonneg (ind_nonneg (Holds B k id hd s)) (p1 k)
    have := n0.trans a; have := v.trans' ‹0 ≤ S.vs id hd s›
    refine .inl (le_trans ?_ k.M.1); rw [e, P, add_zero, zero_mul, add_zero, one_mul, Cert.HL]
    gcongr
  · have g0 : 0 ≤ c.gN := by unfold Cert.gN; positivity
    have v : S.vs id hd s = 0 := List.sum_eq_zero (List.forall_mem_map.mpr fun j hj => by
      simp only [ind_neg (all j hj).1, zero_mul])
    have u : ∑ k, ind (Holds B k id hd s) * (T / Wd k) = 0 := sum_eq_zero fun k _ => by
      rw [ind_neg fun ⟨j, hj, l, _⟩ => (all j hj).1 l, zero_mul]
    have x1 : ∀ j ∈ S.types id hd s, T * xi B Wd j ≤ c.gN := fun j hj => by
      obtain ⟨l, y0, y1, y2⟩ := all j hj
      have := p1 (B.cls j)
      rw [xi, if_neg l]
      refine le_trans (le_of_eq (?_ : _ = (S.last j + 2) * (T / Wd (B.cls j)) + (S.t j + 2) * (T / S.W))) ?_
      · ring
      · unfold Cert.gN; gcongr
    have x := mul_fold T0 g0 _ (List.forall_mem_map.mpr x1)
    have x2 : ((S.types id hd s).map fun j => S.cnt j * (T * xi B Wd j)).sum ≤ c.F * c.gN := (List.sum_le_sum fun j hj =>
      mul_le_mul_of_nonneg_left (x1 j hj) (c0 j)).trans ((List.sum_map_mul_right ..).trans_le (mul_le_mul_of_nonneg_right f g0))
    have gen : ∀ n ζ P, r.n ≤ n → r.ζ ≤ ζ → Ψ id hd s ≤ P → g ≤ c.H0 n ζ + c.H1 n ζ * P := fun n ζ P a b d => by
      have := n0.trans a; have := P0.trans d
      rw [e, v, u, ind_neg fun ⟨_, j, hj, l, _⟩ => (all j hj).1 l, add_zero, zero_add, zero_mul, add_zero]
      refine le_trans (b := (1 + P) * ζ + n * (c.F * c.gN + P * c.gN)) (by gcongr) (le_of_eq ?_)
      unfold Cert.H0 Cert.H1; ring
    rcases band with ⟨t, ht, a, b, d⟩ | ⟨a, b⟩
    exacts [.inl ((gen _ _ _ a b d).trans (k.bands t ht)), .inr (gen _ _ _ a b le_rfl)]
theorem Cert.node_le (k : c.Node) {γ} (z : c.At B Ψ T Ws Wd id γ) (hd) (al : S.allowed id hd) (i) (hi : i ≤ S.last id) :
    (1 / 2) ^ S.b id i * ∑ s ∈ S.slots id, charge B Ψ T Ws Wd id hd s i ≤ c.m := by
  obtain ⟨e, cb', y3, h2, h3, y4⟩ := z.own
  obtain ⟨sw, sP, sl⟩ := z.hd hd al
  have h1 := z.pN; have n := z.node
  rw [e] at hi
  have p1 := div_nonneg T0 (Wd0 (B.cls id)).le; have p2 := div_nonneg T0 ok.W0.le; have p3 := div_nonneg T0 W0.le
  have q1 := p1.trans h1; have q2 := p2.trans h2; have q3 := p3.trans h3
  have ε0 := ok.ε0 id i
  have cb : (#(S.slots id) : ℝ) ≤ c.cb := by exact_mod_cast cb'
  obtain ⟨g, hg⟩ : ∃ g : S.Sl → ℝ, g = fun s => let r := S.rp id hd s
    (1 + Ψ id hd s) * r.ζ + r.n * T * (∑ k, ind (Holds B k id hd s) / Wd k + Xi B Wd (Ψ id hd s) (S.types id hd s) +
      ind (∃ k, Holds B k id hd s) / Ws) + T / Ws * (r.n * S.vs id hd s) := ⟨_, rfl⟩
  replace sl : ∀ s ∈ S.slots id, g s ≤ c.M ∨ g s ≤ c.H0 c.nH c.ζH + c.H1 c.nH c.ζH * Ψ id hd s :=
    fun s hs => hg ▸ Cert.slot_le ok Ψ0 T0 W0 Wd0 k z (sl s hs)
  obtain ⟨-, cF, r1, r2, Pm⟩ := k.pos
  have H1 : 0 ≤ c.H1 c.nH c.ζH := by unfold Cert.H1 Cert.gN; positivity
  have H0 : 0 ≤ c.H0 c.nH c.ζH := by unfold Cert.H0 Cert.gN; positivity
  have M0 := H0.trans k.M.2.1
  have G0 : 0 ≤ c.G := le_trans (by positivity) k.M.2.2.1
  have one : (1 : ℝ) ≤ 2 ^ γ := one_le_pow₀ one_le_two
  have sg : ∑ s ∈ S.slots id, g s ≤ 2 ^ γ * c.G := by
    by_cases ex : ∀ s ∈ S.slots id, g s ≤ c.M
    · refine (sum_le_card_nsmul _ _ _ ex).trans ((nsmul_eq_mul _ _).trans_le ?_)
      exact ((mul_le_mul_of_nonneg_right cb M0).trans k.M.2.2.1).trans (le_mul_of_one_le_left G0 one)
    · push Not at ex
      obtain ⟨s, hs, lt⟩ := ex
      have a := (sl s hs).resolve_left (not_le.mpr lt)
      have b : ∑ s ∈ (S.slots id).erase s, g s ≤ ∑ s ∈ (S.slots id).erase s, (c.M + c.H1 c.nH c.ζH * Ψ id hd s) :=
        sum_le_sum fun s hs => (sl s (mem_of_mem_erase hs)).elim (fun x => by
          linarith [mul_nonneg H1 (Ψ0 id hd s)]) fun x => by linarith [k.M.2.1]
      rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, cast_card_erase_of_mem hs] at b
      rw [← add_sum_erase _ _ hs] at sP ⊢
      have c1 : (1 : ℝ) ≤ c.cb := le_trans (by exact_mod_cast card_pos.mpr ⟨s, hs⟩) cb
      have d := le_mul_of_one_le_left (add_nonneg (mul_nonneg (sub_nonneg.mpr c1) M0) H0) one
      nlinarith [mul_le_mul_of_nonneg_left k.M.2.2.2 (zero_le_one.trans one), mul_le_mul_of_nonneg_left sP H1,
        mul_le_mul_of_nonneg_right cb M0]
  have A : S.ε id i + T / Wd (B.cls id) + (if i = 0 then S.ℓ id * (T / S.W) else 0) ≤ c.ε i + c.pN + if i = 0 then c.ℓ * c.p else 0 := by
    have := (y4 i hi).1
    gcongr; split_ifs; exacts [by gcongr, le_rfl]
  have A0 : 0 ≤ S.ε id i + T / Wd (B.cls id) + (if i = 0 then S.ℓ id * (T / S.W) else 0) := by split_ifs <;> positivity
  have w0 := (sum_nonneg fun s _ => zero_le_one.trans (ok.wn1 id hd s)).trans sw
  have all : ∑ s ∈ S.slots id, charge B Ψ T Ws Wd id hd s i ≤
      2 ^ γ * c.sw * (c.ε i + c.pN + if i = 0 then c.ℓ * c.p else 0) + 2 ^ γ * if i = c.io then c.G else 0 := by
    rw [sum_congr rfl (g := fun s => S.wn id hd s * (S.ε id i + T / Wd (B.cls id) + if i = 0 then S.ℓ id * (T / S.W) else 0) +
      if i = c.io then g s else 0) fun s _ => ?_]
    · rw [sum_add_distrib, ← sum_mul]
      refine add_le_add (by gcongr) ?_
      split_ifs; exacts [sg, by simp]
    · simp only [hg, charge, Sys.ΛL, Sys.w, Sys.wh, n, not_false_iff, false_and, true_and, if_false, z.io,
        ind_neg not_false]
      generalize ∑ k, ind (Holds B k id hd s) / Wd k = u, ind (∃ k, Holds B k id hd s) = u'
      unfold ind; split_ifs <;> ring
  have := A0.trans A
  refine (mul_le_mul_of_nonneg_left all (by positivity)).trans ((mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one
    (by norm_num) (by norm_num) (y4 i hi).2) (by split_ifs at * <;> positivity)).trans (le_trans (le_of_eq ?_) (k.node i hi)))
  rw [pow_add, one_div_pow 2 γ]; field_simp
/-- Each type has a certificate: the maximum is at most m. -/
theorem max_le_of {m : ℝ} (m0 : 0 ≤ m) (h : ∀ id, ∃ c : Cert, c.m ≤ m ∧ ((c.Leaf ∧ c.Kid B T Wd id ∧ c.Own T Ws id 0) ∨
    (c.Node ∧ ∃ g, c.At B Ψ T Ws Wd id g))) : S.Max (charge B Ψ T Ws Wd) m := by
  refine ⟨m0, fun id hd al i hi => ?_⟩
  obtain ⟨c, le, ⟨a, b, d⟩ | ⟨a, g, b⟩⟩ := h id
  exacts [(Cert.leaf_le ok Ψ0 T0 W0 Wd0 a b d hd i hi).trans le, (Cert.node_le ok Ψ0 T0 W0 Wd0 a b hd al i hi).trans le]
end LoggedLedger
