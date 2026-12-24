import Shared.Cryptography.Pseudorandom.Basic

/-!
# Answering an oracle circuit one query at a time

An oracle circuit of size `S` is an algorithm with at most `S` queries, each of which is computed by a small circuit from
the earlier answers. So a bound in an ideal model holds against circuits, and a circuit can answer the queries itself
while keeping a state. In particular it can play a random oracle from a list of `S` samples.
-/

noncomputable section
namespace Cryptography
open Complexity

variable {Q R X Y Z : Type} [Bits Q] [Bits R] [Bits X] [Bits Y] [Bits Z] {S S' c d t : ℕ} {ε : ℝ}

/-- On an input from `X`, the algorithm asks `t` queries. Each query and the output are computed by a circuit of size `c`
from the input and the earlier answers. -/
inductive Stepwise (c : ℕ) : ℕ → ∀ (X : Type) [Bits X], (X → QueryAlg Q R Y) → Prop
  | ret {X : Type} [Bits X] {f : X → Y} : HasCirc f c → Stepwise c 0 X fun x => .ret (f x)
  | ask {X : Type} [Bits X] {t : ℕ} {q : X → Q} {T : X × R → QueryAlg Q R Y} : HasCirc q c → Stepwise c t (X × R) T →
      Stepwise c (t + 1) X fun x => .ask (q x) fun r => T (x, r)

namespace Stepwise
variable {T : X → QueryAlg Q R Y}

theorem mono (h : Stepwise c t X T) (le : c ≤ d) : Stepwise d t X T := by
  induction h with
  | ret hf => exact .ret (hf.mono le)
  | ask hq _ ih => exact .ask (hq.mono le) ih

theorem atMost (h : Stepwise c t X T) (x : X) : (T x).AtMost t := by
  induction h with
  | ret _ => trivial
  | ask _ _ ih => exact fun r => ih (x, r)

/-- Applying a circuit to the output. -/
theorem then_circuit (h : Stepwise c t X T) {g : Y → Z} (hg : HasCirc g d) :
    ∃ T', Stepwise (d + c) t X T' ∧ ∀ O x, (T' x).run O = g ((T x).run O) := by
  induction h with
  | ret hf => exact ⟨_, .ret (hg.comp hf), fun _ _ => rfl⟩
  | ask hq _ ih =>
    obtain ⟨T', h', run⟩ := ih
    exact ⟨_, .ask (hq.mono (Nat.le_add_left c d)) h', fun O x => run O _⟩

/-- Asking one more query, which is read off from the output. -/
theorem then_ask (h : Stepwise c t X T) {q : Y → Q} {g : Y × R → Z} (hq : IsProj q) (hg : IsProj g) :
    ∃ T', Stepwise c (t + 1) X T' ∧ ∀ O x, (T' x).run O = g ((T x).run O, O (q ((T x).run O))) := by
  induction h with
  | ret hf =>
    exact ⟨_, .ask (hq.comp_circ hf)
      (.ret (hg.comp_circ ((hf.comp_proj IsProj.id.fst).prodMk (IsProj.id.snd.hasCirc (s := 0))))), fun _ _ => rfl⟩
  | ask hq _ ih =>
    obtain ⟨T', h', run⟩ := ih
    exact ⟨_, .ask hq h', fun O x => run O _⟩

/-- The induction behind lazy sampling. The circuit `patch γ q r` gives the answer to `q`, if `r` is the sample to be used
when `q` is new. It grows by one comparison and one selection with every query. -/
theorem exists_lazy [Finite Q] [Faithful Q] (h : Stepwise c t X T) {Γ : Type} [inst : Bits Γ] {x : Γ → X}
    {patch : Γ → Q → R → R} {k : ℕ} (hx : IsProj x) (circ : HasCirc (fun p : Γ × Q × R => patch p.1 p.2.1 p.2.2) k)
    (hk : k + t * (2 * len Q + 3 * len R) ≤ d) :
    ∃ B : Γ × (Fin t → R) → Y, HasCirc B ((t + 1) * (c + d)) ∧ ∀ (μ : Law R) γ,
      ((μ.iid Q).map fun O => (T (x γ)).run fun q => patch γ q (O q)) = (μ.iid (Fin t)).map fun r => B (γ, r) := by
  classical
  induction h generalizing Γ k with
  | @ret X _ f hf =>
    exact ⟨fun p => f (x p.1), (hf.comp_proj (hx.comp IsProj.id.fst)).mono (by omega), fun μ γ => by
      simp [QueryAlg.run]⟩
  | @ask X _ t q T hq _ ih =>
    -- The context now also holds the first sample, the first query and its answer.
    have select : HasCirc (fun p : (Γ × R × Q × R) × Q × R => if p.2.1 = p.1.2.2.1 then p.1.2.1 else p.2.2)
        (2 * len Q + 3 * len R) := by
      have test := HasCirc.eqTest (α := (Γ × R × Q × R) × Q × R) (IsProj.id.snd.fst.hasCirc (s := 0))
        (IsProj.id.fst.snd.snd.fst.hasCirc (s := 0))
      refine ((test.ite (IsProj.id.fst.snd.fst.hasCirc (s := 0)) (IsProj.id.snd.snd.hasCirc (s := 0))).congr
        fun p => ?_).mono (by omega)
      by_cases e : p.2.1 = p.1.2.2.1 <;> simp [e]
    obtain ⟨B, hB, same⟩ := ih (Γ := Γ × R × Q × R) (x := fun g => (x g.1, g.2.2.2))
      (patch := fun g q r => patch g.1 q (if q = g.2.2.1 then g.2.1 else r))
      ((hx.comp IsProj.id.fst).prodMk IsProj.id.snd.snd.snd)
      (select.share (circ.comp_proj (f := fun p : ((Γ × R × Q × R) × Q × R) × R => (p.1.1.1, p.1.2.1, p.2)) (by fun_prop)))
      (by rw [add_one_mul] at hk; omega)
    refine ⟨fun p => B ((p.1, p.2 0, q (x p.1), patch p.1 (q (x p.1)) (p.2 0)), Fin.tail p.2), ?_, fun μ γ => ?_⟩
    · have first : HasCirc (fun p : Γ × (Fin (t + 1) → R) => q (x p.1)) c := hq.comp_proj (hx.comp IsProj.id.fst)
      have answer := circ.comp_proj (f := fun p : (Γ × (Fin (t + 1) → R)) × Q => (p.1.1, p.2, p.1.2 0)) (by fun_prop)
      have rest := hB.comp_proj
        (f := fun p : ((Γ × (Fin (t + 1) → R)) × Q) × R => ((p.1.1.1, p.1.1.2 0, p.1.2, p.2), Fin.tail p.1.1.2))
        (by fun_prop)
      exact (first.share (answer.share rest)).mono (by rw [add_one_mul (t + 1)]; omega)
    · conv_lhs => rw [Law.iid, ← Law.pi_resample_one _ (q (x γ))]
      conv_rhs => rw [Law.iid, Law.pi_finCons]
      refine Law.ext' fun φ => (Law.ex_comm _ _ _).trans (congrArg μ.ex (funext fun r => ?_))
      simpa [QueryAlg.run, Function.update_apply] using
        congrArg (·.ex φ) (same μ (γ, r, q (x γ), patch γ (q (x γ)) r))

end Stepwise

variable {A : (Q → R) → X → Y}

private theorem isProj_keep {V : Type} [Bits V] {b : V → F2} (hb : IsProj b) :
    IsProj fun (p : (Idx (Y × Z) → F2) × V) (i : Idx (Y × F2)) =>
      Sum.elim (fun i => p.1 (Sum.inl i)) (fun _ => b p.2) i := by
  rintro ⟨i | _, _⟩
  · exact bit_mem_inputs (α := (Idx (Y × Z) → F2) × V) (Sum.inl (Sigma.mk (Sum.inl i) ()))
  · exact hb.comp (f := fun p : (Idx (Y × Z) → F2) × V => p.2) IsProj.id.snd ()

/-- An oracle circuit asks its queries one at a time. Queries and outputs are given by their bits, since on answers that
come from no oracle the wires need not spell elements of `Q` and `Y`. -/
theorem HasOracleCirc.exists_stepwise (h : HasOracleCirc A S) :
    ∃ t ≤ S, ∃ T : X → QueryAlg (Idx Q → F2) R (Idx Y → F2), Stepwise S t X T ∧
      ∀ O x, (T x).run O = bits (A (fun q => O (bits q)) x) := by
  refine (h.induction (P := fun Y _ A s => ∃ t ≤ s, ∃ T : X → QueryAlg (Idx Q → F2) R (Idx Y → F2), Stepwise s t X T ∧
    ∀ O x, (T x).run O = bits (A (fun q => O (bits q)) x)) ?_ ?_ ?_ ?_).elim
      fun s ⟨le, t, ht, T, hT, run⟩ => ⟨t, ht.trans le, T, hT.mono le, run⟩
  · exact ⟨0, le_rfl, _, .ret IsProj.id.bits.hasCirc, fun _ _ => rfl⟩
  · rintro Y Z _ _ A B s ⟨t, ht, T, hT, run⟩ off
    have (j : Idx Z) : ∃ g : (Idx Y → F2) → F2, IsProj g ∧ ∀ O x, bit j (B O x) = g (bits (A O x)) := by
      obtain ⟨_, ⟨i, rfl⟩ | ⟨b, rfl⟩, e⟩ := off j
      exacts [⟨fun v => v i, IsProj.apply i, e⟩, ⟨fun _ => b, IsProj.const b, e⟩]
    choose g hg e using this
    obtain ⟨T', h', run'⟩ := hT.then_circuit ((IsProj.pi (f := fun v j => g j v) hg).hasCirc (s := 0))
    exact ⟨t, ht, T', h'.mono (by omega), fun O x => by rw [run', run]; exact funext fun j => (e j _ _).symm⟩
  · rintro Y _ A s op ⟨t, ht, T, hT, run⟩
    have top : HasCirc (fun v : Idx (Y × F2 × F2) → F2 => fun j : Idx (Y × F2) =>
        Sum.elim (fun i => v (Sum.inl i)) (fun _ => op (v (Sum.inr (Sum.inl ()))) (v (Sum.inr (Sum.inr ())))) j) (1 + 0) :=
      HasCirc.share (g := fun (p : (Idx (Y × F2 × F2) → F2) × F2) (j : Idx (Y × F2)) =>
          Sum.elim (fun i => p.1 (Sum.inl i)) (fun _ => p.2) j) (IsProj.op op (IsProj.apply _) (IsProj.apply _))
        (isProj_keep IsProj.id).hasCirc
    obtain ⟨T', h', run'⟩ := hT.then_circuit top
    exact ⟨t, by omega, T', h'.mono (by omega), fun O x => by rw [run', run]; funext j; rcases j with i | _ <;> rfl⟩
  · rintro Y _ A s j ⟨t, ht, T, hT, run⟩
    obtain ⟨T', h', run'⟩ := hT.then_ask (q := fun v i => v (Sum.inr i))
      (g := fun p (i : Idx (Y × F2)) => Sum.elim (fun i => p.1 (Sum.inl i)) (fun _ => bit j p.2) i)
      (IsProj.pi fun _ => IsProj.apply _)
      (isProj_keep (IsProj.id.bit j))
    exact ⟨t + 1, by omega, T', h'.mono (by omega), fun O x => by rw [run', run]; funext i; rcases i with i | _ <;> rfl⟩

/-- **An oracle circuit of size `S` is an algorithm with at most `S` queries.** Any function `f` may be applied to its
output. -/
theorem HasOracleCirc.exists_queryAlg [Faithful Q] [Nonempty Q] [Faithful Y] [Nonempty Y] (h : HasOracleCirc A S)
    {α : Type} (f : Y → α) (x : X) : ∃ T : QueryAlg Q R α, T.AtMost S ∧ ∀ O, T.run O = f (A O x) := by
  obtain ⟨t, ht, T, hT, run⟩ := h.exists_stepwise
  obtain ⟨query, hq⟩ := (Faithful.inj (α := Q)).hasLeftInverse
  obtain ⟨output, hy⟩ := (Faithful.inj (α := Y)).hasLeftInverse
  have decode (U : QueryAlg (Idx Q → F2) R (Idx Y → F2)) : ∃ U' : QueryAlg Q R α,
      (∀ m n, m ≤ n → U.AtMost m → U'.AtMost n) ∧ ∀ O, U'.run O = f (output (U.run fun q => O (query q))) := by
    induction U with
    | ret y => exact ⟨.ret (f (output y)), fun _ _ _ _ => trivial, fun _ => rfl⟩
    | ask q k ih =>
      choose k' most run using ih
      refine ⟨.ask (query q) k', ?_, fun O => run _ O⟩
      rintro (_ | m) (_ | n) le h
      exacts [h, h.elim, absurd le (by omega), fun r => most r m n (by omega) (h r)]
  obtain ⟨U, most, same⟩ := decode (T x)
  exact ⟨U, most t S ht (hT.atMost x), fun O => by simp only [same, run, hq _, hy _]⟩

/-- A bound against `S` queries holds against circuits of size `S`. -/
theorem QueryIndist.oracleIndist [Faithful Q] [Nonempty Q] {μ ν : Law (Q → R)} (h : QueryIndist S ε μ ν) :
    OracleIndist S ε μ ν := fun D hD => by
  obtain ⟨T, most, run⟩ := hD.exists_queryAlg (fun b => decide (b = 1)) ()
  simpa only [QueryAlg.advantage, run, decide_eq_true_eq] using h T most

/-- The size of a circuit that runs an oracle circuit of size `S` and samples its oracle lazily, for queries of `q` bits and
answers of `r` bits. -/
def lazySize (q r S : ℕ) : ℕ := (S + 1) * (S + S * (2 * q + 3 * r))

/-- **Lazy sampling by a circuit.** An oracle with independent answers can be played from `S` samples. -/
theorem HasOracleCirc.exists_lazy [Finite Q] [Faithful Q] (h : HasOracleCirc A S) :
    ∃ t ≤ S, ∃ B : X × (Fin t → R) → Idx Y → F2, HasCirc B (lazySize (len Q) (len R) S) ∧ ∀ (μ : Law R) x,
      ((μ.iid Q).map fun O => bits (A O x)) = (μ.iid (Fin t)).map fun r => B (x, r) := by
  obtain ⟨t, ht, T, hT, run⟩ := h.exists_stepwise
  have width : len (Idx Q → F2) = len Q := by simp [card_idx]
  obtain ⟨B, circ, same⟩ := hT.exists_lazy (patch := fun _ _ r => r) (k := 0) (d := S * (2 * len Q + 3 * len R)) IsProj.id
    IsProj.id.snd.snd.hasCirc (by rw [width, Nat.zero_add]; exact Nat.mul_le_mul_right _ ht)
  refine ⟨t, ht, B, circ.mono (Nat.mul_le_mul_right _ (by omega)), fun μ x => ?_⟩
  rw [← same, Law.iid, ← Law.pi_map_comp (fun _ : Idx Q → F2 => μ) (Faithful.inj (α := Q))]
  simp only [Law.map_map, run]

/-- **Oracles with independent answers are indistinguishable if single answers are.** -/
theorem Indist.oracleIndist_iid [Finite Q] [Faithful Q] {μ ν : Law R} (h : μ ≈[S, ε] ν)
    (hS : lazySize (len Q) (len R) S' ≤ S) : OracleIndist S' (S' * ε) (μ.iid Q) (ν.iid Q) := by
  intro D hD
  obtain ⟨t, ht, B, circ, same⟩ := hD.exists_lazy
  have play (μ : Law R) : ((μ.iid Q).pr fun O => D O = 1) = (μ.iid (Fin t)).pr fun r => B ((), r) () = 1 :=
    congrArg (·.pr fun v => v () = 1) (same μ ())
  rw [play, play]
  refine (h.iid (Fin t) _ ((((IsProj.apply _).comp_circ circ).comp_proj
    ((IsProj.const ()).prodMk IsProj.id)).mono hS)).trans ?_
  exact mul_le_mul_of_nonneg_right (by simpa using ht) h.nonneg

end Cryptography
