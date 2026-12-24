import Extraction.Sim
/-! The probability that the prover's loop stops on a triple in the table. Only first-round tries add triples, and each passes
with probability at least 1/m, so the bound does not depend on the cap. -/
open Finset BigOperators Classical
set_option linter.unusedSectionVars false
namespace TapeTheorems.Prover
variable {S : Sys} [Fintype S.Nonce] [Fintype S.Salt] [Fintype S.Hash] [Nonempty S.Hash] (P : Prover S)

/-- l lists the statement and the first digest of every entry of the table. -/
def Lists (tb : P.Table) (l : List (S.Stmt × S.Dig)) : Prop := ∀ q x d, tb q ≠ none → P.Has q x d → (x, d) ∈ l
/-- On every run the other parties make at most w queries, and at most a calls of Approve. -/
def Within : P.Adv → ℕ → ℕ → Prop
  | .done _, _, _ => True
  | .coin _ _ nx, w, a => ∀ i, Within (nx i) w a
  | .query _ nx, w, a => 1 ≤ w ∧ ∀ x, Within (nx x) (w - 1) a
  | .approve _ nx, w, a => 1 ≤ a ∧ ∀ r, Within (nx r) w (a - 1)
/-- (Z3): over the nonce, a first digest takes any given value with probability at most δ. So γ_1 = n δ for a list of n. -/
def Fresh (δ : ℝ) : Prop := ∀ y rt n d, (P.nl 0 n).P (fun ν => S.D P.id 0 (.first y rt ν) = d) ≤ δ
/-- A new first-round try passes with probability at least 1/m. -/
def Passes (m : ℝ) : Prop := ∀ x ds lk, 1 ≤ m * (P.full ⟨P.id, (0 : Fin ((S.iop P.id).last + 1)), x, ds, lk⟩).P (P.Pass [])
/-- With uniform nonces, δ is the largest number of nonces that share a digest, over the number of nonces. -/
theorem fresh_of_fibres [Nonempty S.Nonce] (u : ∀ n, P.nl 0 n = Law.uniform _) {c : ℕ}
    (h : ∀ y rt d, #{ν | S.D P.id 0 (.first y rt ν) = d} ≤ c) : P.Fresh (c / Fintype.card S.Nonce) := fun y rt n d => by
  rw [u]
  refine (Law.P_mono _ (B := fun ν => ∃ z ∈ ({ν | S.D P.id 0 (.first y rt ν) = d} : Finset _), ν = z) fun ν e => ⟨ν, by simpa using e, rfl⟩).trans
    ((Law.P_exists _ _ _).trans ?_)
  simp only [Law.P_uniform_eq, sum_const, nsmul_eq_mul, mul_one_div]
  gcongr; exact h y rt d
variable {P}
theorem Lists.known {tb l q x d} (h : P.Lists tb l) (e : P.Has q x d) (m : (x, d) ∈ l) (a) : P.Lists (Function.update tb q a) l := by
  intro q' x' d' n e'
  by_cases c : q' = q
  · subst c; rwa [← e'.2.1.symm.trans e.2.1, ← Option.some.inj (e'.2.2.symm.trans e.2.2)] at m
  · exact h _ _ _ (by rwa [Function.update_of_ne c] at n) e'
theorem Lists.cons {tb l} (h : P.Lists tb l) (z) : P.Lists tb (z :: l) := fun _ _ _ n e => List.mem_cons_of_mem _ (h _ _ _ n e)
theorem Lists.update {tb l} (h : P.Lists tb l) (q a) : ∃ l', l'.length ≤ l.length + 1 ∧ P.Lists (Function.update tb q a) l' := by
  by_cases c : ∃ x d, P.Has q x d
  · obtain ⟨x, d, e⟩ := c
    exact ⟨(x, d) :: l, le_rfl, (h.cons _).known e List.mem_cons_self a⟩
  · refine ⟨l, Nat.le_succ _, fun q' x d n e => h _ _ _ ?_ e⟩
    rwa [Function.update_of_ne (by rintro rfl; exact c ⟨_, _, e⟩)] at n
theorem Fresh.list {δ} (h : P.Fresh δ) {tb l} (t : P.Lists tb l) (x y rt n) :
    (P.nl 0 n).P (fun ν => ∃ q, tb q ≠ none ∧ P.Has q x (S.D P.id 0 (.first y rt ν))) ≤ l.length * δ := by
  have a : ∑ i : Fin l.length, (P.nl 0 n).P (fun ν => S.D P.id 0 (.first y rt ν) = l[i].2) ≤ l.length * δ :=
    (sum_le_sum (g := fun _ => δ) fun i _ => h y rt n l[i].2).trans (by simp)
  refine (Law.P_mono _ fun ν ⟨q, n, e⟩ => ?_).trans
    ((Law.P_exists _ univ fun (i : Fin l.length) ν => S.D P.id 0 (.first y rt ν) = l[i].2).trans a)
  obtain ⟨i, hi, z⟩ := List.getElem_of_mem (t _ _ _ n e)
  exact ⟨⟨i, hi⟩, mem_univ _, (congrArg Prod.snd z).symm⟩
/-- After the first round the loop adds no triple and does not stop. -/
theorem loop_late (x v pick msg k) {c : ℝ} {l d} (m : (x, d) ∈ l) (hk : ∀ tb o, P.Lists tb l → k tb o ≤ c) (n : ℕ) :
    ∀ (st : P.St) tb, st.i ≠ 0 → st.ds.getLast? = some d → P.Lists tb l → P.loop x v pick msg k n st tb ≤ c := by
  induction n with
  | zero => exact fun _ _ _ _ t => hk _ _ t
  | succ n ih =>
    intro st tb i0 e t
    refine Law.E_le _ fun ν => ?_
    have e' : (S.D P.id st.i (st.τ ν) :: st.ds).getLast? = some d := by simp [List.getLast?_cons, e]
    have go : ∀ (a : P.Full) tb, P.Lists tb l → (if P.Pass st.c a then
        if h : st.i < (S.iop P.id).last then
          P.loop x v pick msg k n ⟨.succ ⟨st.i, h⟩, .next (st.τ ν) (msg ⟨st.i, h⟩ st.c a.2.2),
            S.D P.id st.i (st.τ ν) :: st.ds, some a.2.1, (a.2.2, msg ⟨st.i, h⟩ st.c a.2.2) :: st.c⟩ tb
        else k tb (some (st.τ ν, a.2.2)) else P.loop x v pick msg k n st tb) ≤ c := fun a tb t => by
      split_ifs
      exacts [ih _ _ (fun e => absurd (congrArg Fin.val e) (Nat.succ_ne_zero _)) e' t, hk _ _ t, ih _ _ i0 e t]
    dsimp only
    rw [if_neg fun h => i0 h.2.1]
    cases tb _
    exacts [Law.E_le _ fun a => go _ _ (t.known ⟨rfl, rfl, e'⟩ m _), go _ _ t]
/-- One approval, on a table with s triples: if what follows stops with probability at most α s + β, the whole does with at most α' s + β + m α',
where α' = α + m δ. -/
theorem loop_stops {δ m α β : ℝ} (h : P.Fresh δ) (hm : P.Passes m) (δ0 : 0 ≤ δ) (m0 : 0 < m) (α0 : 0 ≤ α) (β0 : 0 ≤ β) (x y rt msg k)
    (hk : ∀ tb o l, P.Lists tb l → k tb o ≤ α * l.length + β) (n : ℕ) : ∀ tb l, P.Lists tb l →
    P.loop x (some 1) (fun _ _ ρ => ρ) msg k n (P.init y rt) tb ≤ (α + m * δ) * l.length + (β + m * (α + m * δ)) := by
  induction n with
  | zero => intro tb l t; refine (hk _ _ _ t).trans ?_; have : 0 ≤ m * δ * l.length + m * (α + m * δ) := by positivity
            linarith
  | succ n ih =>
    intro tb l t
    let B := fun ν => ∃ q, tb q ≠ none ∧ P.Has q x (S.D P.id 0 (.first y rt ν))
    have pB : (P.nl 0 n).P B ≤ l.length * δ := h.list t x y rt n
    set s : ℝ := (l.length : ℝ)
    have s0 : 0 ≤ s := Nat.cast_nonneg _
    refine (Law.E_mono _ (g := fun ν => ind (B ν) + ((α + m * δ) * s + (β + m * (α + m * δ)) - s * δ)) fun ν => ?_).trans (by
      rw [Law.E_add, Law.E_const]; linarith [show (P.nl (P.init y rt).i n).E (fun ν => ind (B ν)) ≤ s * δ from pB])
    have m1 : 1 ≤ m := (hm x [] none).trans (mul_le_of_le_one_right m0.le (Law.P_le_one _ _))
    dsimp only
    by_cases b : B ν
    · rw [if_pos ⟨by simp, rfl, b⟩, ind_pos b]; simp only [Option.getD_some]
      have : 0 ≤ α * s + (m - 1) * δ * s + β + m * (α + m * δ) := by have := sub_nonneg.mpr m1; positivity
      linarith
    rw [if_neg fun h => b h.2.2, ind_neg b, zero_add]
    let d := S.D P.id 0 (.first y rt ν)
    let q : S.Query := ⟨P.id, (0 : Fin ((S.iop P.id).last + 1)), x, [d], none⟩
    have hq : P.Has q x d := ⟨rfl, rfl, rfl⟩
    have new : tb q = none := by_contra fun c => b ⟨q, c, hq⟩
    have t' := fun a => (t.cons (x, d)).known hq List.mem_cons_self a
    refine (congrArg (Option.elim · _ _) new).trans_le ?_
    let K := α * (s + 1) + β
    let G := m * δ * (s + 1) + m * (α + m * δ)
    refine (Law.E_mono _ (g := fun a => K + G - G * ind (P.Pass [] a)) fun a => ?_).trans ?_
    · simp only [Option.elim_none, ite_self]
      by_cases p : P.Pass [] a
      · rw [ind_pos p]
        refine (if_pos p).trans_le ?_
        have c : ∀ tb o, P.Lists tb ((x, d) :: l) → k tb o ≤ K + G - G * 1 := fun tb o t => (hk _ _ _ t).trans_eq (by simp [K, s])
        split_ifs
        exacts [loop_late _ _ _ _ _ List.mem_cons_self c _ _ _ (fun e => absurd (congrArg Fin.val e) (Nat.succ_ne_zero _)) rfl (t' _), c _ _ (t' _)]
      · rw [ind_neg p]
        exact (if_neg p).trans_le ((ih _ _ (t' _)).trans_eq (by simp only [List.length_cons, K, G, s]; push_cast; ring))
    · rw [Law.E_sub, Law.E_const, Law.E_mul]
      have g : δ * (s + 1) + (α + m * δ) ≤ G * (P.full q).P (P.Pass []) := by
        have := mul_le_mul_of_nonneg_left (hm x [d] none) (show 0 ≤ δ * (s + 1) + (α + m * δ) by positivity)
        simp only [G]; linarith
      change K + G - G * (P.full q).P (P.Pass []) ≤ _
      simp only [K, G] at g ⊢; linarith
/-- A stop has probability at most a m δ (w + a m) from an empty table: a m bounds the mean number of first-round tries. -/
theorem stops {δ m : ℝ} (h : P.Fresh δ) (hm : P.Passes m) (δ0 : 0 ≤ δ) (m0 : 0 < m) (A : P.Adv) : ∀ w a tb l, P.Within A w a → P.Lists tb l →
    P.val 0 (P.real (some 1)) A tb ≤ a * m * δ * (l.length + w + a * m) := by
  induction A with
  | done ev => intro w a tb l _ _; simp only [val, zero_mul]; positivity
  | coin n μ nx ih => exact fun w a tb l b t => Law.E_le _ fun i => ih i w a tb l (b i) t
  | query q nx ih =>
    intro w a tb l b t
    obtain ⟨w, rfl⟩ := Nat.exists_eq_add_of_le' b.1
    simp only [val]
    cases tb q
    · refine Law.E_le _ fun x => ?_
      obtain ⟨l', e, t'⟩ := t.update q (some x)
      have : (l'.length : ℝ) ≤ l.length + 1 := by exact_mod_cast e
      refine (ih x w a _ _ (b.2 x) t').trans ?_
      push_cast; gcongr ?_ * ?_; linarith
    · refine (ih _ w a _ _ (b.2 _) t).trans ?_
      push_cast; gcongr ?_ * ?_; linarith
  | approve e nx ih =>
    intro w a tb l b t
    obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le' b.1
    refine Law.E_le _ fun r => Law.E_le _ fun sl => (loop_stops h hm δ0 m0 (α := a * m * δ) (β := a * m * δ * (w + a * m))
      (by positivity) (by positivity) _ _ _ _ _ (fun tb o l t => (ih _ w a tb l (b.2 _) t).trans_eq (by ring)) _ _ l t).trans ?_
    have : 0 ≤ m * δ * w + a * m * δ * m := by positivity
    push_cast; nlinarith
end TapeTheorems.Prover
