import StatisticalDifference.Constant.Combination
import StatisticalDifference.Oracle.Sampling

/-!
# Subtracting entropies with an oracle

Running experiments side by side, or exchanging two of them, never looks inside an experiment. So the rules for sums of
entropies hold with an oracle too, and with them Lemma 3.3.
-/

noncomputable section
namespace StatisticalDifference
open Complexity Cryptography

variable {ι ι' Q A : Type} [Coded Q] [Coded A] {e : ι → Tree} {e' : ι' → Tree} {O : ι → Q → A} {Ω X Y : ι → Type}
  [∀ a, Coded (Ω a)] [∀ a, Coded (X a)] [∀ a, Coded (Y a)] {μ : ∀ a, Law (Ω a)} {q q' : ι → ℝ} {n : ι → ℕ}

/-- The number `q a` is the difference between the entropies of two distributions that can be sampled in polynomial time from
the code `e a`, with the oracle `O a`. -/
def OEntropy (e : ι → Tree) (q : ι → ℝ) (O : ι → Q → A) : Prop :=
  ∃ X Y : ι → Law Tree, OSample e X O ∧ OSample e Y O ∧ ∀ a, q a = (X a).entropy - (Y a).entropy

namespace OEntropy

/-- The two distributions may be on any types. -/
theorem intro {ν : ∀ a, Law (X a)} (hμ : OSample e μ O) (hν : OSample e ν O) (eq : ∀ a, q a = (μ a).entropy - (ν a).entropy) :
    OEntropy e q O :=
  ⟨_, _, hμ.map (fun _ ω => enc ω) (PTime.var (ι := Ω)), hν.map (fun _ x => enc x) (PTime.var (ι := X)), fun a => by
    rw [eq, (μ a).entropy_map_of_injective enc_injective, (ν a).entropy_map_of_injective enc_injective]⟩

theorem congr (h : OEntropy e q O) (eq : ∀ a, q' a = q a) : OEntropy e q' O := (funext eq : q' = q) ▸ h

theorem of_pentropy (h : PEntropy e q) : OEntropy e q O :=
  let ⟨X, Y, hX, hY, eq⟩ := h
  ⟨X, Y, .of_psample hX, .of_psample hY, eq⟩

theorem pull (h : OEntropy e q O) (u : ι' → ι) (hu : PTree e' fun a => e (u a)) :
    OEntropy e' (fun a => q (u a)) fun a => O (u a) :=
  let ⟨_, _, hX, hY, eq⟩ := h
  ⟨_, _, hX.pull u hu, hY.pull u hu, fun a => eq (u a)⟩

theorem of_oracle_code {code : ι → Tree} (h : OEntropy code q O) (compute : OTree e code O) : OEntropy e q O :=
  let ⟨X, Y, hX, hY, eq⟩ := h
  ⟨X, Y, hX.of_oracle_code compute, hY.of_oracle_code compute, eq⟩

protected theorem neg (h : OEntropy e q O) : OEntropy e (fun a => -q a) O :=
  let ⟨X, Y, hX, hY, eq⟩ := h
  ⟨Y, X, hY, hX, fun a => by simp [eq]⟩

protected theorem add (h : OEntropy e q O) (h' : OEntropy e q' O) : OEntropy e (fun a => q a + q' a) O := by
  obtain ⟨X, Y, hX, hY, eq⟩ := h
  obtain ⟨X', Y', hX', hY', eq'⟩ := h'
  exact intro (hX.prod hX') (hY.prod hY') fun a => by rw [eq, eq', Law.entropy_prod, Law.entropy_prod, add_sub_add_comm]

protected theorem sub (h : OEntropy e q O) (h' : OEntropy e q' O) : OEntropy e (fun a => q a - q' a) O :=
  (h.add h'.neg).congr fun _ => sub_eq_add_neg ..

protected theorem sum [∀ a, Fintype (X a)] {q : ∀ a, X a → ℝ} (few : Listed e X)
    (h : OEntropy (ext e X) (fun p => q p.1 p.2) fun p => O p.1) : OEntropy e (fun a => ∑ i, q a i) O := by
  obtain ⟨μ, ν, hμ, hν, eq⟩ := h
  refine intro (OSample.pi (f := fun a i => μ ⟨a, i⟩) few hμ) (OSample.pi (f := fun a i => ν ⟨a, i⟩) few hν) fun a => ?_
  rw [Law.entropy_pi, Law.entropy_pi, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => eq ⟨a, i⟩

theorem nat_mul (hn : PTime e n) (h : OEntropy e q O) : OEntropy e (fun a => n a * q a) O :=
  (OEntropy.sum (q := fun a (_ : Fin (n a)) => q a) (.fin hn) (h.pull Sigma.fst ptree_ext)).congr fun a => by simp

theorem int_mul {N : ι → ℤ} (hN : PTime e N) (h : OEntropy e q O) : OEntropy e (fun a => N a * q a) O := by
  refine ((h.nat_mul (n := fun a => (N a).toNat) (by polytime)).sub
    (h.nat_mul (n := fun a => (-N a).toNat) (by polytime))).congr fun a => ?_
  rw [← sub_mul, ← Int.cast_natCast (R := ℝ), ← Int.cast_natCast (R := ℝ), ← Int.cast_sub, Int.toNat_sub_toNat_neg]

protected theorem ite {c : ι → Prop} [DecidablePred c] (hc : PDec e c) (h : OEntropy e q O) (h' : OEntropy e q' O) :
    OEntropy e (fun a => if c a then q a else q' a) O :=
  (h'.add (nat_mul (.ite hc (.const 1) (.const 0)) (h.sub h'))).congr fun a => by split_ifs <;> simp

theorem condEntropy (h : OSample e μ O) (f : ∀ a, Ω a → X a) (g : ∀ a, Ω a → Y a)
    (hf : OTime (ext e Ω) (fun p => f p.1 p.2) fun p => O p.1) (hg : PTime (ext e Ω) fun p => g p.1 p.2) :
    OEntropy e (fun a => (μ a).condEntropy (f a) (g a)) O :=
  intro (h.map_otime (fun a ω => (f a ω, g a ω)) (hf.pair hg.oTime)) (h.map g hg) fun _ => rfl

/-- The probability of an event is the entropy that is gained by tossing one more coin whenever it occurs. -/
theorem pr {μ : ι → Law Bool} (h : OSample e μ O) : OEntropy e (fun a => (μ a).pr (· = true)) O := by
  have more := h.bind (f := fun _ (b : Bool) => (if b then unif F2 else .pure 0).map (b, ·)) (.const Bool)
    (.of_psample (by ptime))
  refine intro more h fun a => ?_
  rw [Law.entropy_bind_pair, add_sub_cancel_left, Law.pr_eq]
  exact (μ a).ex_congr fun b => by split_ifs <;> simp [entropy_unif_F2]

end OEntropy

variable {P : ∀ a, F2 → Law (Y a)} (hP : OSample (ext e fun _ => F2) (fun p => P p.1 p.2) fun p => O p.1)
include hP

theorem osample_noisySample {l : ι → NoiseLevel} (hl : PTime e l) : OSample e (fun a => noisySample (P a) (l a).val) O :=
  have sample : OSample e (fun a => labelledSample (P a)) O :=
    (OSample.of_psample (.unif (.const F2))).bind (f := fun a b => (P a b).map (b, ·)) (.const F2) (hP.map fun p y => (p.2, y))
  (sample.prod (.of_psample (NoiseLevel.psample_biasedBit hl))).map fun _ p => (p.1.1 + p.2, p.1.2)

theorem oentropy_information {l : ι → NoiseLevel} (hl : PTime e l) : OEntropy e (fun a => information (P a) (l a).val) O :=
  .intro (osample_noisySample hP (.const .zero)) (osample_noisySample hP hl) fun a => by
    rw [information_eq_sub _ (l a).abs_val_le, NoiseLevel.val_zero]

/-- **Lemma 3.3**, for two distributions that are sampled with an oracle. -/
theorem Combination.oentropy_value {c : ι → Combination} (hc : PTime e c) : OEntropy e (fun a => (c a).value (P a)) O := by
  have constant : PEntropy e fun a => (c a).constant :=
    (pentropy_int_mul (N := fun a => (c a).constant) (by polytime) (.intCast 1)).congr fun a => by simp
  refine (OEntropy.of_pentropy constant).add
    (.sum (q := fun a j => (c a).weight j * information (P a) ((c a).level j).val) (by polytime) ?_)
  exact .int_mul (by polytime) (oentropy_information (P := fun p : Σ a, Fin (c a).size => P p.1)
    (hP.pull (fun q : Σ _ : Σ a, Fin (c a).size, F2 => ⟨q.1.1, q.2⟩) (ptree_ext.ext_map fun _ => F2)) (by polytime))

end StatisticalDifference
