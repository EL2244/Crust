import Soundness
/-! Honest signatures are accepted by V, and with the honest hints by V', for every hash function. -/
open Finset BigOperators
namespace AesLineSignature
open Line Line.Par OracleChains
set_option linter.unusedSectionVars false
variable {E Wd : Type} [Field E] [Field Wd] [Algebra B E] [CharP E 2] [CharP Wd 2] [Fintype E] [Fintype Wd]
  [DecidableEq Wd] (h : Point Wd → Out Wd)

section tree
variable (f : Fs) (e : Fin 15) (v : Fin 256 → Fin 52 → Wd) (s : Fin 256 → Fin 3 → Wd)
/-- the label of node i, j levels above the last call of a leaf -/
def node : ℕ → ℕ → Lbl Wd
  | 0, i => let x := Fin.ofNat _ i; lab (h (adr f e x 5, pin h f e x (v x) (s x) 0 5))
  | j + 1, i => lab (h (((15, e.castSucc, Fin.ofNat _ (4 ^ (3 - j) + i)), f), fun k => lw (node j (4 * i + k / 3)) (k % 3)))
def sibs (x : Fin 256) (j : Fin 4) (k : Fin 3) : Lbl Wd :=
  node h f e v s j (4 * (x / 4 ^ (j.1 + 1)) + if k.1 < x.1 / 4 ^ j.1 % 4 then k.1 else k.1 + 1)
lemma pin_leaf (x v s sib sib') : ∀ l ≤ 5, pin h f e x v s sib l = pin h f e x v s sib' l := fun l => by
  induction l with
  | zero => exact fun _ => rfl
  | succ l ih => intro hl; funext j; simp only [pin, ih (by omega), if_pos (show l < 5 by omega)]
lemma path_node (x : Fin 256) : ∀ j ≤ 4, lab (h (adr f e x (5 + j), pin h f e x (v x) (s x) (sibs h f e v s x) (5 + j))) =
    node h f e v s j (x / 4 ^ j) := fun j => by
  induction j with
  | zero => intro _; simp [node, pin_leaf h f e x _ _ _ 0 5 le_rfl]
  | succ j ih =>
    intro hj
    have := x.2
    rw [node, ← add_assoc]
    congr 3
    · simp only [adr, if_neg (show ¬ 5 + j + 1 ≤ 5 by omega)]
      congr 4
      have : j ≤ 3 := by omega
      interval_cases j <;> simp <;> omega
    · funext k
      have := k.2
      simp only [pin, ih (by omega), if_neg (show ¬ 5 + j < 5 by omega), Nat.add_sub_cancel_left, sibs, Fin.ofNat,
        Nat.mod_eq_of_lt (show j < 4 by omega), pow_succ, ← Nat.div_div_eq_div_mul]
      generalize x.1 / 4 ^ j = t
      congr 1
      split_ifs <;> congr 1 <;> omega
lemma root_node (x : Fin 256) : rootOf h f e x (v x) (s x) (sibs h f e v s x) = node h f e v s 4 0 :=
  (path_node h f e v s x 4 le_rfl).trans (by rw [Nat.div_eq_of_lt (show x.1 < 4 ^ 4 from x.2)])
end tree

/-- the signing randomness, with the witness written into the slope, and the two counters -/
structure Coins (Wd : Type) where
  Θ : Fin 52 → Wd
  ζ : Fin 3 → Wd
  r : Fin 15 → Fin 52 → Wd
  s : Fin 15 → Fin 3 → Wd
  f : Fs
  n2 : Wd
  n3 : Wd

namespace Env
variable (η : Env E Wd) (κ : Fin 10 → E) (ak : Out Wd) (m : Fin 4 → Wd) (c : Coins Wd)
def leafV (e : Fin 15) (x : B) (k : Fin 52) : Wd := c.r e k + η.ι x * c.Θ k
def leafS (e : Fin 15) (x : B) (k : Fin 3) : Wd := c.s e k + η.ι x * c.ζ k
/-- the words of a sequence of elements of E -/
def unp (a : ℕ → E) (k : ℕ) : Wd := if k % 2 = 0 then (η.pr.symm (a (k / 2))).1 else (η.pr.symm (a (k / 2))).2
lemma pair_unp {n} (a : ℕ → E) (i) (hi : 2 * i + 1 < n) : η.pair (pad fun k : Fin n => η.unp a k) (2 * i) = a i := by
  have : (2 * i + 1) / 2 = i := by omega
  simp [pair, pad, unp, hi, show 2 * i < n by omega, this]
lemma cont_line (e x) : η.cont (pad (η.leafV c e x)) = η.cont (pad (c.r e)) + x • η.cont (pad c.Θ) := by
  have a : ∀ n, pad (η.leafV c e x) n = pad (c.r e) n + η.ι x * pad c.Θ n := fun n => by
    unfold pad; split_ifs <;> simp [leafV]
  have b : ∀ n k, η.pr (pad (η.leafV c e x) n, pad (η.leafV c e x) k) =
      η.pr (pad (c.r e) n, pad (c.r e) k) + x • η.pr (pad c.Θ n, pad c.Θ k) := fun n k => by
    rw [a, a, ← η.pr_smul, ← map_add]; rfl
  simp only [cont, b, η.un_line]
  ext <;> simp

def sc1 : Out Wd := top ak (chain h 1 c.f ak (fun n => if n < 4 then pad m n else if q : (n - 4) / 3 < 15 then
  lw (node h c.f ⟨_, q⟩ (η.leafV c ⟨_, q⟩) (η.leafS c ⟨_, q⟩) 4 0) ((n - 4) % 3) else 0) 7)
noncomputable def sG (v : Fin 52 → Wd) : E × E :=
  η.S.G (η.pr (η.sc1 h ak m c).1, η.pr (η.sc1 h ak m c).2) (η.cont (pad v))
noncomputable def sR (k : Fin 4) : Wd := η.unp (fun i => if i = 0 then (η.sG h ak m c c.Θ).1 else (η.sG h ak m c c.Θ).2) k
noncomputable def sc2 : Out Wd :=
  top ak (chain h 2 0 (η.sc1 h ak m c) (fun n => if n = 4 then c.n2 else pad (η.sR h ak m c) n) 1)
/-- A_i, the coefficient of Lemma 3 -/
noncomputable def sA (i : ℕ) : E := A (rel _ _ η.G' η.hG' κ : Rel η.S) (η.pr (η.sc2 h ak m c).1 ^ 2 ^ 4)
  (η.S.mB fun e => η.cont (pad (c.r e))) (η.S.mM fun e => η.cont (pad (c.r e)))
  (η.cont (pad c.Θ)).1.1 (η.cont (pad c.Θ)).1.2 (2 ^ i)
noncomputable def sc3 : Out Wd := top ak (chain h 3 0 (η.sc2 h ak m c) (fun n =>
  if q : n / 3 < 15 then lw (η.G' (lab (η.sc2 h ak m c)) (η.sG h ak m c (c.r ⟨_, q⟩))) (n % 3)
  else if n < 53 then pad (fun k : Fin 8 => η.unp (η.sA h κ ak m c) k) (n - 45)
  else if n = 53 then (η.pr.symm (η.sA h κ ak m c 4)).1 else if n = 54 then (η.pr.symm (η.sA h κ ak m c 4)).2
  else if n = 55 then c.n3 else 0) 7)
/-- the signature that opens the trees at x -/
noncomputable def opened (x : Fin 15 → B) : Sig Wd where
  v e := η.leafV c e (x e)
  salt e := η.leafS c e (x e)
  sib e := sibs h c.f e (η.leafV c e) (η.leafS c e) (x e)
  R := η.sR h ak m c
  A k := η.unp (η.sA h κ ak m c) k
  n2 := c.n2
  n3 := c.n3
  x := x
  f := c.f
/-- Sign, for counters that make ch_2 and ch_3 good -/
noncomputable def sign : Sig Wd := η.opened h κ ak m c (η.raw (η.sc3 h κ ak m c).1).1

/-- **Completeness of V** -/
theorem sign_accepted (hW : Valid (rel _ _ η.G' η.hG' κ : Rel η.S) (η.cont (pad c.Θ)).1.1)
    (g2 : (η.sc2 h ak m c).2.2 ∈ η.low 6 ∧ η.pr (η.sc2 h ak m c).1 ≠ 0)
    (g3 : (η.raw (η.sc3 h κ ak m c).1).2 = 0 ∧ (η.sc3 h κ ak m c).2.1 ∈ η.low 4 ∧
      (η.raw (η.sc3 h κ ak m c).1).1 ≠ 0) : η.V h κ ak m (η.sign h κ ak m c) := by
  have key : ∀ x, ch2 h ak m (η.opened h κ ak m c x) = η.sc2 h ak m c ∧ η.ch3 h ak m (η.opened h κ ak m c x)
      (η.Zv h κ ak m (η.opened h κ ak m c x)) = η.sc3 h κ ak m c := fun x => by
    set σ := η.opened h κ ak m c x
    have e1 : ch1 h ak m σ = η.sc1 h ak m c := by
      refine congrArg (fun w => top ak (chain h 1 c.f ak w 7)) (funext fun n => ?_)
      simp only [w1]
      split_ifs
      exacts [rfl, congrArg (lw · _) (root_node h c.f _ (η.leafV c _) (η.leafS c _) (x _)), rfl]
    have e2 : ch2 h ak m σ = η.sc2 h ak m c := by
      rw [ch2, l2, sc2, ← e1]; rfl
    have cv : η.conts σ = fun e => η.cont (pad (c.r e)) + x e • η.cont (pad c.Θ) := funext fun e => η.cont_line c e _
    obtain ⟨p, z⟩ := complete (rel _ _ η.G' η.hG' κ : Rel η.S) (η.pr (η.sc1 h ak m c).1, η.pr (η.sc1 h ak m c).2)
      (η.pr (η.sc2 h ak m c).1 ^ 2 ^ 4) (lab (η.sc2 h ak m c)) x (fun e => η.cont (pad (c.r e))) _ hW
    have eR : (η.pair (pad σ.R) 0, η.pair (pad σ.R) 2) = η.sG h ak m c c.Θ :=
      Prod.ext (η.pair_unp (n := 4) (fun i => if i = 0 then _ else (η.sG h ak m c c.Θ).2) 0 (by omega))
        (η.pair_unp (n := 4) (fun i => if i = 0 then (η.sG h ak m c c.Θ).1 else _) 1 (by omega))
    have eP : ∀ e, η.P h ak m σ e = η.G' (lab (η.sc2 h ak m c)) (η.sG h ak m c (c.r e)) := fun e => by
      rw [P, Gw_eq, e1, e2, eR, show η.cont (pad (σ.v e)) = _ from congrFun cv e]; exact p e
    have eA : η.A4 σ (η.Zv h κ ak m σ) = η.sA h κ ak m c 4 := by
      have a : ∀ i : Fin 4, η.pair (pad σ.A) (2 * i) = η.sA h κ ak m c i := fun i => η.pair_unp (n := 8) _ i (by omega)
      rw [A4, Zv, ψ, e2, cv, show η.Δ σ = η.S.Dx x from rfl, z, show η.S.J = {1, 2, 4, 8, 16} from rfl,
        sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_singleton]
      simp only [a, Fin.sum_univ_four, sA, show η.S.d = 16 from rfl, Fin.val_zero, Fin.val_one, Fin.val_two,
        show (3 : Fin 4).1 = 3 from rfl]
      generalize A (rel _ _ η.G' η.hG' κ : Rel η.S) _ _ _ _ _ = a
      have two : (2 : E) = 0 := CharTwo.two_eq_zero
      linear_combination (a 1 * η.S.Dx x ^ 15 + a 2 * η.S.Dx x ^ 14 + a 4 * η.S.Dx x ^ 12 + a 8 * η.S.Dx x ^ 8) * two
    refine ⟨e2, ?_⟩
    rw [ch3, l3, e2]
    exact congrArg (fun w => top ak (chain h 3 0 _ w 7)) (funext fun n => by simp only [w3, eP, eA]; rfl)
  obtain ⟨e2, e3⟩ := key (η.raw (η.sc3 h κ ak m c).1).1
  rw [V, Run, ψ, sign, e2, e3]
  exact ⟨g2, Prod.ext rfl g3.1, g3.2⟩

/-- unpacking is a bijection from the 52 words of a content -/
theorem cont_bij : Function.Bijective fun v : Fin 52 → Wd => η.cont (pad v) := by
  refine (Fintype.bijective_iff_injective_and_card _).2 ⟨fun v w e => ?_, ?_⟩
  · let off (j : ℕ) := if j = 0 then 0 else 1 + 5 * j
    have g : ∀ n < 26, η.pair (pad v) (2 * n) = η.pair (pad w) (2 * n) := fun n hn => by
      rcases (by decide : ∀ n < 26, (∃ a : Bool × Fin 10, (if a.1 then off (a.2 / 2) + 2 * (a.2 % 2) else
        off ((a.2 - 1).1 / 2) + 1 + 2 * ((a.2 - 1).1 % 2)) = n) ∨ (∃ i : Fin 4, off (i + 1) + 4 = n) ∨ 4 = n ∨ 5 = n)
        n hn with ⟨a, rfl⟩ | ⟨i, rfl⟩ | rfl | rfl
      · exact (η.be_un _).symm.trans ((sum_congr rfl fun p _ =>
          congrArg (· • η.be p) (congrArg (·.1.1 (a.1, a.2, p)) e)).trans (η.be_un _))
      exacts [congrArg (·.1.2 i) e, congrArg (·.2.1) e, congrArg (·.2.2) e]
    funext k
    have := η.pr.injective (g (k / 2) (by omega))
    rcases k.1.mod_two_eq_zero_or_one with q | q
    · simpa [pad, show 2 * (k.1 / 2) = k by omega] using congrArg Prod.fst this
    · simpa [pad, show 2 * (k.1 / 2) + 1 = k by omega] using congrArg Prod.snd this
  · have : Fintype.card E = 2 ^ 128 := by
      rw [← Fintype.card_congr η.pr.toEquiv, Fintype.card_prod, η.card, ← pow_add]
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, η.card, this,
      show Fintype.card B = 256 from Fintype.card_fin _]
    decide +kernel
/-- Lemma 6 at the parameters of the page: the views of an honest signer are the accepting views, once each, and
equally many of them lie over each value of (R, P, A) -/
theorem views (g c2 c3 W) (hW : Valid (rel _ _ η.G' η.hG' κ : Rel η.S) W) :
    Set.BijOn (view (rel _ _ η.G' η.hG' κ : Rel η.S) g c2 c3 W) .univ {w | AccV (rel _ _ _ _ κ) g c2 c3 w.1 w.2} ∧
      ∀ M, {v | AccV (rel _ _ η.G' η.hG' κ : Rel η.S) g c2 c3 M v}.ncard * Nat.card ((Fin 15 → Lbl Wd) × E) =
        Nat.card (Fin 15 → Cont B E I (Fin 4)) :=
  ⟨view_bij _ g c2 c3 (par_up ..) W hW, fibre _ g c2 c3 (par_up ..) η.G'_surj⟩
/-- the hypothesis of completeness holds for the key data of a zero-free pair -/
theorem valid_slope (rk ξ) (z : ∀ (r : Fin 10) p, sin rk ξ r p ≠ 0) : ∃ Θ : Fin 52 → Wd,
    Valid (rel _ _ η.G' η.hG' (η.keyData rk (aes rk ξ + ξ)) : Rel η.S) (η.cont (pad Θ)).1.1 := by
  obtain ⟨Θ, e⟩ := η.cont_bij.2 ((fun j => if j.1 then (sin rk ξ j.2.1 j.2.2)⁻¹ else sin rk ξ j.2.1 j.2.2, 0), 0)
  exact ⟨Θ, congrArg (·.1.1) e ▸ (valid_aes _ _ _ _ rk _ _).2 ⟨ξ, rfl, fun r p => ⟨rfl, z r p, rfl⟩⟩⟩

variable (σ : Sig Wd) (n4 : Fs)
/-- the honest hints -/
noncomputable def hint0 : Hint E Wd :=
  ⟨O' η.be (η.ψ h ak m σ) (η.Δ σ) (η.S.mB (η.conts σ)),
    fun k => η.unp (fun i => O η.be (η.ψ h ak m σ) (η.S.mB (η.conts σ)) (Fin.ofNat _ (i + 1))) k, 0, n4⟩
noncomputable def hint : Hint E Wd :=
  { η.hint0 h ak m σ n4 with
    y k := η.unp (fun i => (Hs η.be (η.ψ h ak m σ) (η.Δ σ) (η.S.mB (η.conts σ))
      (η.pr (η.ch4 h κ ak m σ (η.hint0 h ak m σ n4)).1)).eval (nd (i + 1))) k }
/-- **Completeness of V'** (Lemma 4(c)), for a nonce that makes ch_4 and ch_5 good -/
theorem hint_accepted (v : η.V h κ ak m σ) (g4 : (η.ch4 h κ ak m σ (η.hint h κ ak m σ n4)).2.2 ∈ η.low 5)
    (g5 : (η.ch5 h κ ak m σ (η.hint h κ ak m σ n4)).2.2 ∈ η.low 7) : η.V' h κ ak m σ (η.hint h κ ak m σ n4) := by
  have o : (fun i : Fin 4 => η.pair (pad (η.hint h κ ak m σ n4).o) (2 * i)) =
      fun i => O η.be (η.ψ h ak m σ) (η.S.mB (η.conts σ)) i.succ := funext fun i =>
    (η.pair_unp (n := 8) (fun i => O η.be (η.ψ h ak m σ) (η.S.mB (η.conts σ)) (Fin.ofNat _ (i + 1))) i (by omega)).trans
      (congrArg (O η.be _ _) ((by decide : ∀ i : Fin 4, Fin.ofNat 5 (i + 1) = i.succ) i))
  refine ⟨?_, g4, g5, ?_⟩
  · rw [Zh, o]
    exact (Z_fold η.be κ _ _ _ _ η.hbe η.G' η.hG' v.1.2) ▸ v
  · intro χ ω
    rw [o, ← Hc_honest η.be _ _ _ v.1.2 χ]
    refine congrArg _ (Lagrange.interpolate_eq_of_values_eq_on _ _ fun k hk => ?_)
    have y : ∀ k, k < 18 → η.pair (pad (η.hint h κ ak m σ n4).y) (2 * (k + 1 - 1)) =
        (Hs η.be (η.ψ h ak m σ) (η.Δ σ) (η.S.mB (η.conts σ)) χ).eval (nd (k + 1)) :=
      fun k hk => η.pair_unp (n := 36) (fun i => (Hs η.be _ _ _ χ).eval (nd (i + 1))) k (by omega)
    have := mem_range.1 hk
    beta_reduce
    rw [sum_congr rfl fun (r : Fin 9) _ => by rw [y _ (by omega)]]
    rcases k with _ | k
    · rfl
    · rw [if_neg (by omega), if_neg (by omega), y _ (by omega)]
#print axioms cont_bij
#print axioms views
#print axioms valid_slope
#print axioms sign_accepted
#print axioms hint_accepted
end Env
end AesLineSignature
