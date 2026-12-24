import Reproof.Instances
import Reproof.ShownLeakStatements
/-! What the games show and count: the bound of Theorem 3 is met inside Game WI, records verify,
and round-by-round errors give soundness. -/
open Finset Classical
noncomputable section
namespace Reproofs
open Law
attribute [local irreducible] Law.E Law.bind Law.map Law.pi Law.unif Law.ret

/-- the adversary that makes the requests q 0, q 1, .. and applies a test to the answers -/
def script {Req Ans : Type} (q : ℕ → Req) (test : List Ans → Bool) : Adversary Req Ans :=
  ⟨fun hist => ret (some (q hist.length)), fun hist => ret (test (hist.map Prod.snd).reverse)⟩

/-- n rounds of a prover against uniform challenges -/
def interact {Mv C : Type} [Finite C] [Nonempty C] (P : List (Mv × C) → Mv) : ℕ → Law (List (Mv × C))
  | 0 => ret []
  | n + 1 => (interact P n).bind fun tr => (unif C).map fun c => (P tr, c) :: tr

/-- paths of height n: a leaf hash reads (b, draws), and a node hash a digest and its sibling -/
def chains (D J Z : Type) [Inhabited Z] (n : ℕ) :
    ShownLeak.Paths D Unit J (J → ℕ → Z) ((Bool × D) ⊕ Z × Z) Z :=
  ⟨fun _ => n, fun _ => (), fun b p _ => .inl (b, p), fun _ _ _ _ => by simp,
    fun r _ _ j i d => .inr (d, r j i), fun _ _ y => y.elim (fun _ => default) Prod.fst,
    fun _ _ _ _ _ _ => rfl⟩

theorem E_pi_succ {α : Type} {n : ℕ} (μ : Fin (n + 1) → Law α) (f : (Fin (n + 1) → α) → ℝ) :
    (pi μ).E f = (μ 0).E fun a => (pi fun i : Fin n => μ i.succ).E fun x => f (Fin.cons a x) := by
  have : pi μ = (μ 0).bind fun a => (pi fun i : Fin n => μ i.succ).map
      (Fin.cons a : _ → Fin (n + 1) → α) := by
    ext y
    have e : ∀ a, ((pi fun i : Fin n => μ i.succ).map (Fin.cons a : _ → Fin (n + 1) → α)).w y
        = if a = y 0 then (pi fun i : Fin n => μ i.succ).w (Fin.tail y) else 0 := fun a => by
      rw [w_map, w_eq, Pr]
      split_ifs with h
      · refine E_congr _ fun x => ?_
        have : (Fin.cons a x : Fin (n + 1) → α) = y ↔ x = Fin.tail y :=
          ⟨fun e => by simp [← e], fun e => by simp [h, e]⟩
        simp [this]
      · exact (E_congr _ fun x => if_neg fun e => h (by simp [← e])).trans (E_const _ _)
    rw [w_bind]; simp only [e]
    rw [E_ind _ (y 0) fun _ => (pi fun i : Fin n => μ i.succ).w (Fin.tail y), w_pi, w_pi,
      Fin.prod_univ_succ]; rfl
  rw [this, E_bind]; simp only [E_map]

theorem play_script {Req Ans : Type} (q : ℕ → Req) (test : List Ans → Bool) (O : Req → Law Ans) :
    ∀ n hist, (script q test).play O n hist = (pi fun i : Fin n => O (q (hist.length + i))).map
      fun a => test ((hist.map Prod.snd).reverse ++ List.ofFn a)
  | 0, hist => ext_E fun f => by simp [Adversary.play, script]
  | n + 1, hist => ext_E fun f => by
    have := play_script q test O n
    simp only [script] at this
    simp only [Adversary.play, script, E_bind, E_ret, Option.elim, this, E_map, E_pi_succ]
    simp [add_assoc, add_comm 1, List.ofFn_succ]

theorem play_once {Req Ans : Type} (q : Req) (test : Ans → Bool) (O : Req → Law Ans) :
    (script (fun _ => q) fun l => l.any test).play O 1 [] = (O q).map test :=
  ext_E fun f => by simp [Adversary.play, script]

theorem SD_le_adv {α : Type} (p q : Law α) :
    SD p q ≤ adv (p.map fun a => p.w a ≤ q.w a) (q.map fun a => p.w a ≤ q.w a) := by
  refine SD_le fun ψ h0 h1 => le_trans ?_ ((le_abs_self _).trans (abs_sub_comm _ _).le)
  rw [w_map, w_map, Pr, Pr, p.E_sup _ (s := p.w.support ∪ q.w.support) subset_union_left,
    q.E_sup _ (s := p.w.support ∪ q.w.support) subset_union_right,
    p.E_sup _ (s := p.w.support ∪ q.w.support) subset_union_left,
    q.E_sup _ (s := p.w.support ∪ q.w.support) subset_union_right, ← sum_sub_distrib, ← sum_sub_distrib]
  refine sum_le_sum fun a _ => ?_
  by_cases c : p.w a ≤ q.w a <;> simp only [c, decide_true, decide_false, ite_true, Bool.false_eq_true,
    ite_false] <;> nlinarith [h0 a, h1 a]

theorem SD_shown {H α : Type} (μ : Law H) (f g : H → Law α) {c : ℝ} (h : ∀ x, SD (f x) (g x) ≤ c) :
    SD (μ.bind fun x => (f x).map fun a => (x, a)) (μ.bind fun x => (g x).map fun a => (x, a)) ≤ c := by
  refine SD_le fun ψ h0 h1 => ?_
  simp only [E_bind, E_map, ← E_sub]
  refine E_le _ fun x => ?_
  linarith [(abs_le.mp (le_SD (f x) (g x) (fun a => ψ (x, a)) (fun _ => h0 _) fun _ => h1 _)).1, h x]

theorem retry_head {ρ P : Type} (att : Law ρ) (res : ρ → Option P) (cap : ℕ) (r₀ : ρ) :
    (retry att res (cap + 1)).map (fun o => o.1.headD r₀) = att := ext_E fun f => by
  simp only [retry, E_map, E_bind, pure_eq]
  refine E_congr _ fun rc => ?_
  split_ifs <;> simp

namespace ReproofResults
section tight
variable {X W Ω Msg C J A V P : Type} (Z : Type) [AddCommGroup A] [AddCommGroup V] [Fintype J]
  [Finite A] [Fintype V] [Finite Z] [Nonempty Z]

/-- the distance between the records of Q requests is the advantage of an adversary in Game WI,
for some choice of the leaf hashes -/
theorem game_reaches [Finite X] (I : IOP X W Ω Msg C J A) (K : Compiler X Msg C J A V Z P)
    (hc : 0 < K.cap) {Q : ℕ} [NeZero Q] (x : Fin Q → X) (w : Fin Q → Bool → W)
    (hw : ∀ q b, I.R (x q) (w q b)) : ∃ h Adv,
    SD (shownAll I K (pi fun _ => K.salt) x w false) (shownAll I K (pi fun _ => K.salt) x w true)
      ≤ adv (game Adv (proveAll I {K with h := h}) Q false)
        (game (R := I.R) Adv (proveAll I {K with h := h}) Q true) := by
  let att := fun h b => pi fun q => K.key.bind fun T => attemptT I {K with h := h} T (x q) (w q b)
  obtain ⟨h, hh⟩ := Finite.exists_max fun h => SD (att h false) (att h true)
  obtain ⟨cap, e⟩ : ∃ cap, K.cap = cap + 1 := ⟨K.cap - 1, by omega⟩
  let r₀ : Rec Msg C J A V Z := (0, [], fun _ => none, none)
  let t : (Fin Q → Rec Msg C J A V Z) → Bool := fun a => (att h false).w a ≤ (att h true).w a
  refine ⟨h, script (fun n => ⟨(x (Fin.ofNat Q n), w (Fin.ofNat Q n)), hw _⟩) fun l =>
    t fun i => (l.getD i ([], none)).1.headD r₀, (SD_shown _ _ _ hh).trans
      ((SD_le_adv _ _).trans (le_of_eq ?_))⟩
  have : ∀ b, game (R := I.R) (script (fun n => ⟨(x (Fin.ofNat Q n), w (Fin.ofNat Q n)), hw _⟩) fun l =>
      t fun i => (l.getD i ([], none)).1.headD r₀) (proveAll I {K with h := h}) Q b
      = (att h b).map t := fun b => by
    have a : att h b = pi fun q => (proveAll I {K with h := h} (x q) (w q b)).map
        fun o => o.1.headD r₀ := by simp only [att, proveAll, e, retry_head]
    refine (play_script _ _ _ _ _).trans ?_
    rw [a, pi_map, map_map]
    simp
  rw [this, this]

/-- Theorem 5(a) inside Game WI.  The IOP that seals the witness in every leaf meets the hypotheses
of wi_game_bound, whose bound at cap 1 is √(2 Q N δ), and an adversary reaches √(Q N δ) / 4. -/
theorem wi_game_tight {Q : ℕ} [NeZero Q] (a : A) (ha : a ≠ 0) (τ : Law (V →+ A)) (hτ : Universal τ)
    (h16 : 16 ≤ Nat.card Z) (hN : Q * Fintype.card J * Nat.card Z ≤ Fintype.card V) :
    let I := sealAll Unit J (fun (_ : Fin Q) (_ : Bool) => True) fun b => if b then a else 0
    ∃ K : Compiler (Fin Q) Unit Unit J A V Z Unit, K.cap = 1 ∧ I.PWI K.Good ∧
      Draws I K (Nat.card V : ℝ)⁻¹ ∧ ∃ Adv,
      √(Q * Fintype.card J * (Nat.card Z / Fintype.card V)) / 4
        ≤ adv (game Adv (proveAll I K) Q false) (game (R := I.R) Adv (proveAll I K) Q true) := by
  intro I
  let K : Compiler (Fin Q) Unit Unit J A V Z Unit := ⟨fun _ _ => True,
    fun _ _ _ => Classical.arbitrary Z, fun _ _ _ _ _ _ => (), fun _ _ => some (), τ, unif A, unif V, 1⟩
  obtain ⟨h, Adv, e⟩ := game_reaches Z I K Nat.one_pos id (fun _ b => b) fun _ _ => trivial
  refine ⟨{K with h := h}, rfl, sealAll_pwi _ _ _, ⟨hτ, fun s => (w_unif s).le, Or.inl rfl⟩, Adv,
    le_trans ?_ e⟩
  simpa using (shown_leak_compiled Z I K (fun _ => ()) (fun _ _ _ _ _ _ => rfl) (fun _ _ => trivial) id
    Function.injective_id (fun _ b => b) (fun _ => id) (fun _ => Function.injective_id)
    (fun _ => Nat.one_pos) (fun _ b _ _ => if b then a else 0) (fun _ _ _ => ha.symm)
    (fun _ _ _ _ _ => rfl) (pi fun _ => K.salt)).1 h16 (by simpa using hN)
end tight

/-- the clause of Theorem 5(c) on subtrees, for such paths and uniform draws -/
theorem chains_leak (D J Z : Type) [Fintype D] [Nonempty D] [Fintype J] [Finite Z] [Inhabited Z]
    (n : ℕ) (ν : Law (J → ℕ → Z)) :
    1 - Fintype.card D * ((n + 1 : ℕ) * (Nat.card Z : ℝ)⁻¹) ^ Fintype.card J
      ≤ SD ((chains D J Z n).world ν (unif D) false) ((chains D J Z n).world ν (unif D) true) :=
  le_trans (by gcongr; exact card_le_univ _)
    (shown_leak_subtrees Z (chains D J Z n) ν (fun _ => unif D) fun _ => Nat.lt_succ_self n)

section record
variable {X W Ω Msg C J A V Z P : Type} [AddCommGroup A] [AddCommGroup V]
  (I : IOP X W Ω Msg C J A) (K : Compiler X Msg C J A V Z P)

theorem exec_inv (x w T r k s) : ∀ i, let st := exec I K x w T r k s i
    st.c.length = i ∧ fed (I.msg x w r) st.c = st.m ∧ st.k = kl k i ∧ ∀ j, I.rnd j < i → st.cell j =
      some (K.h x j (I.leaf x w r (pre st.c (I.rnd j)) j + k (I.rnd j) + T (s j), s j), s j)
  | 0 => ⟨rfl, rfl, rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | i + 1 => by
    obtain ⟨a, b, c, d⟩ := exec_inv x w T r k s i
    refine ⟨by simp [exec, a], by simp only [exec, fed, b], by simp only [exec, kl, c], fun j hj => ?_⟩
    simp only [exec]
    rw [pre_cons _ _ _ (by omega)]
    split_ifs with e
    · simp [e, pre, a]
    · exact d j (by omega)

/-- A good record is a proof that verifies: it holds the salt of each opened leaf, which with the
opened value and the round's shift gives the digest, and the last challenge is H of the record. -/
theorem record_verifies {x w} (hw : I.R x w) (T r k s) {i : ℕ} (hn : I.n = i + 1) {v so} :
    let rc := record I K x T (exec I K x w T r k s I.n)
    rc.2.2.2 = some (v, so) →
    v.2.head? = some (K.H x rc.1 rc.2.1 v.1 rc.2.2.1 so) ∧
    ∀ j, I.rnd j < I.n → I.opened x v.1 v.2.tail j → ∃ σ, so j = some σ ∧ rc.2.2.1 j = some
      (K.h x j (I.ans x v.1 v.2.tail j + rc.2.1.reverse.getD (I.rnd j) 0 + rc.1 σ, σ)) := by
  intro rc h
  obtain ⟨-, -, c, d⟩ := exec_inv I K x w T r k s I.n
  obtain ⟨a, b, -, -⟩ := exec_inv I K x w T r k s i
  simp only [rc, record] at h ⊢
  split_ifs at h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
  refine ⟨by rw [hn]; rfl, fun j hj ho => ⟨s j, by simp only [salts, ho, ite_true, d j hj]; rfl, ?_⟩⟩
  simp only [digests, d j hj, c, kl_get, Option.map_some]
  rw [hn] at ho hj ⊢
  simp only [exec, List.tail_cons, ← b] at ho ⊢
  rw [I.honest x w r _ j hw (by omega) ho, pre_cons _ _ _ (by omega)]
  simp [hj]
end record

/-- Prove gives ⊥ only if all its attempts do -/
theorem first_none {P : Type} (att : Law (Option P)) : ∀ cap, (first att cap).w none = att.w none ^ cap
  | 0 => by rw [w_eq]; simp [first, retry]
  | cap + 1 => by
    rw [pow_succ', ← first_none att cap, ← E_ind att none fun _ => (first att cap).w none, w_eq, w_eq]
    simp only [first, retry, E_map, E_bind, id, pure_eq]
    refine E_congr _ fun rc => ?_
    by_cases c : rc = none <;> simp [c]

/-- round-by-round errors bound the probability that an accepted transcript gives no witness -/
theorem rbr_sound {X W Mv C : Type} [Finite C] [Nonempty C] {R : X → W → Prop} {Acc Ext ε}
    (h : RBR (Mv := Mv) (C := C) R Acc Ext ε) (x) (P : List (Mv × C) → Mv) (n : ℕ) :
    ((interact P n).Pr fun tr => Acc x tr ∧ ¬ R x (Ext x tr)) ≤ ∑ i ∈ range n, ε i := by
  obtain ⟨Bad, h1, h2⟩ := h
  have len : ∀ n tr, (interact P n).w tr ≠ 0 → tr.length = n := fun n => by
    induction n with
    | zero => intro tr h; rw [← supp_ret h]; rfl
    | succ n ih =>
      intro tr h
      obtain ⟨tr', a, b⟩ := supp_bind h
      obtain ⟨c, -, rfl⟩ := supp_map b
      simp [ih tr' a]
  refine (Pr_mono _ (q := fun tr => ¬ NoBad (Bad x) tr) fun tr _ a b => a.2 (h2 x tr a.1 b)).trans ?_
  induction n with
  | zero => simp [interact, Pr, NoBad]
  | succ n ih =>
    rw [sum_range_succ]
    refine le_trans ?_ (add_le_add ih le_rfl)
    simp only [interact, Pr_ind, E_bind, E_map]
    rw [← (interact P n).E_const (ε n), ← E_add]
    refine E_mono' _ fun tr htr => le_trans ?_ (add_le_add le_rfl (len n tr htr ▸ h1 x tr (P tr)))
    rw [Pr_ind, ← (unif C).E_const (ind _), ← E_add]
    refine E_mono _ fun c => ?_
    by_cases b : Bad x tr (P tr) c <;> by_cases g : NoBad (Bad x) tr <;> simp [ind, NoBad, b, g]

/-- decode undoes the compiler's encoding of the leaves -/
theorem decode_encode {Msg C J A V : Type} [AddCommGroup A] [AddCommGroup V] (T : V →+ A)
    (tr : List (((Msg × (J → A)) × C) × A × (J → V))) :
    decode (tr.map fun e => (((T, e.2.1, e.1.1.1),
      fun j => (e.1.1.2 j + e.2.1 + T (e.2.2 j), e.2.2 j)), e.1.2)) = tr.map Prod.fst := by
  cases h : tr.getLast? with
  | none => rw [List.getLast?_eq_none_iff.mp h]; rfl
  | some l => simp [decode, List.getLast?_map, h]

/-- the verifier of Theorem 14(b) accepts the honest prover's transcripts -/
theorem sealed_acc_complete {F κ : Type} [Field F] [Fintype κ] (S : Inst F κ) (hI : S.I.Nonempty)
    {x w r} (hw : S.Rel x w) (hr : r ∈ S.coinSet w) (c₁ c₂ f) :
    S.Acc x [((S.msg r [c₁], f), c₂), ((S.msg r [], fun ζ => Inst.col r ζ), c₁)] := by
  obtain ⟨a, b, c, d⟩ := S.complete hI hw hr c₁ c₂
  exact ⟨_, _, rfl, a, b, c, fun ζ h => by simpa only [Inst.msg, h, ite_true] using d ζ h⟩
end ReproofResults
end Reproofs
