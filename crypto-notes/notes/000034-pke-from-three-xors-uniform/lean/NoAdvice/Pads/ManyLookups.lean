import NoAdvice.Pads.Merge
import NoAdvice.Pads.Halving
import NoAdvice.Pads.TwoParts
import ThreeXors.Pads.TwoPartDecomposition.ManyLookups

/-! # A product of lookups in two parts

A product of K lookups is a short combination of functions of a few digests, plus blind products. Each digest halves the
degree in the parts that the referee does not know. The tables of one step enter linearly, so we find them by Gaussian
elimination and use only that they exist. -/

open scoped Classical

noncomputable section
set_option synthInstance.maxSize 2048
namespace NoAdvice
open Pke Pke.Keys Unif Finset
open Pke.Halving.GameStep (Pl Pt gP gY gH team vw Det mon Fil leaf off round₀ mon_spare lists)

namespace ManyLookups

/-- The monomials of degree at most d in the coefficients of the first n digests. -/
def monomial {N R d : ℕ} (n : ℕ) (r : Fin d → Option (Fin N × Fin R)) : List (Fin N × Fin R) :=
  ((List.ofFn r).filterMap fun o => o).filter fun o => decide (o.1.val < n)

theorem exists_monomial {N R d n : ℕ} (l : List (Fin N × Fin R)) (short : l.length ≤ d) (early : ∀ o ∈ l, o.1.val < n) :
    ∃ r : Fin d → _, monomial n r = l := by
  suffices ∃ r : Fin d → _, (List.ofFn r).filterMap (fun o => o) = l from
    this.imp fun r eq => by rw [monomial, eq]; exact List.filter_eq_self.2 fun o mem => decide_eq_true (early o mem)
  clear early
  induction d generalizing l with
  | zero => exact ⟨nofun, by simp [List.length_eq_zero_iff.1 (Nat.le_zero.1 short)]⟩
  | succ d ih =>
    obtain ⟨r, eq⟩ := ih l.tail (by simp; omega)
    exact ⟨Fin.cons l.head? r, by cases l <;> simpa [List.ofFn_succ] using eq⟩

variable {α : Type} {e : α → Unif.Tree} {K T N : ℕ} {f m R : α → ℕ}
  {ζ : ∀ a, (Fin K → V (f a)) → (Fin T → V (f a)) → V (m a)}
  {c : ∀ a, Fin (R a) → (Fin K → V (f a)) → (Fin T → V (f a)) → F2} {d : ∀ a, Fin T → Fin (R a) → V (f a) → F2}
  {S : ∀ a, V (f a) → (Pl N T → V (f a)) → F2} {σ : ∀ a, Table (Pt K (f a) N T)}

/-- The two points differ only in block j. -/
abbrev Off {K f : ℕ} (j : Pl N T) (x x' : Pt K f N T → F2) : Prop := ∀ y ∉ gH K f j, x y = x' y

theorem points (hf : LogSize e f) (K N T : ℕ) : Listed e fun a => Pt K (f a) N T → F2 :=
  have := hf.ptime
  .tables (by ptime) (((hf.const_mul K).add (hf.const_mul (N * T + 1))).pbound.two_pow_of_le fun a => by simp)

variable (hf : LogSize e f) (hζ : PTime e ζ) (hc : PTime e c)
include hf hζ hc

/-- A combination of monomials in the coefficients, with weights that the referee knows, is computed from its values. -/
theorem exists_expansion {n k : ℕ} (hσ : PTime e σ) (mem : ∀ a, Fil (ζ a) (c a) n k (σ a)) :
    (PTime e fun a (r : Fin k → Option (Fin N × Fin (R a))) => mon (c a) (monomial n r)) ∧
    ∃ W : ∀ a, (Fin k → Option (Fin N × Fin (R a))) → Table (Pt K (f a) N T), PTime e W ∧ (∀ a r, Det (ζ a) n (W a r)) ∧
      ∀ a x, σ a x = ∑ r, mon (c a) (monomial n r) x * W a r x := by
  have := hf.ptime
  have := hσ.listed
  have := ((Listed.const (Fin N)).prod hc.listed).option.piConst (Fin k)
  have weights : PTime e fun a (r : Fin k → Option (Fin N × Fin (R a))) => mon (c a) (monomial n r) := by
    unfold mon monomial team gP gY
    ptime
  obtain ⟨W, hW, known, eq⟩ :=
    exists_tables _ (fun a _ x x' => gY x = gY x' ∧ ∀ q : Fin N, q.1 < n → vw (ζ a) q x = vw (ζ a) q x') hσ weights
      (by unfold vw team gP gY; ptime) fun a => by
      obtain ⟨ι, _, t, W, ok, eq⟩ := mem a
      choose r same using fun i => exists_monomial (t i) (ok i).1 (ok i).2.1
      refine ⟨fun s x => ∑ i with r i = s, W i x,
        fun s x x' h => sum_congr rfl fun i _ => (ok i).2.2 x x' h.1 h.2, fun x => ?_⟩
      rw [eq, ← sum_fiberwise univ r]
      refine sum_congr rfl fun s _ => ?_
      rw [mul_sum]
      exact sum_congr rfl fun i mem => by rw [← (mem_filter.1 mem).2, same]
  exact ⟨weights, W, hW, fun a r x x' blocks views => known a r x x' ⟨blocks, views⟩, eq⟩

variable (hd : PTime e d) (merge : ∀ a, IsMerge (ζ a) (c a) (d a)) (hS : PTime e S)
include hd merge hS

/-- Digest q serves the product of one lookup with a table that the referee knows by then. -/
theorem round (q : Fin N) (hσ : PTime e σ) (known : ∀ a, Det (ζ a) q (σ a)) (l : Fin K) :
    ∃ z : ∀ a, Table (Pt K (f a) N T), PTime e z ∧ (∀ a, Fil (ζ a) (c a) (q + 1) 1 (z a)) ∧
      BlindSum e (fun _ => Off) (fun a => T * R a) fun a x => z a x + σ a x * leaf (S a) l x := by
  have := hf.ptime
  have hX := hσ.listed
  have hR := hc.listed
  obtain ⟨W, hW, blind, eq⟩ :=
    exists_tables (e := e) (T := fun a x => σ a x * leaf (S a) l x) (fun a (i : Fin (R a) ⊕ Fin T × Fin (R a)) x =>
      Sum.elim (fun r => c a r (gP x) (team q (gY x))) (fun r => d a r.1 r.2 (gY x (some (q, r.1)))) i)
      (fun a i x x' => (∀ r, i = .inl r → gY x = gY x' ∧ ∀ q' : Fin N, q'.1 < q + 1 → vw (ζ a) q' x = vw (ζ a) q' x') ∧
        ∀ r, i = .inr r → Off (some (q, r.1)) x x') (by unfold leaf gP gY; ptime) (by unfold team gP gY; ptime)
      (by unfold Off gH vw team gP gY; ptime) fun a => by
      obtain ⟨Z, G, known, blind, eq⟩ := round₀ (merge a) (S a) q (known a) l
      refine ⟨Sum.elim Z fun r => G r.1 r.2, ?_, fun x => by simp [eq, Fintype.sum_sum_type, Fintype.sum_prod_type]⟩
      rintro (r | r) x x' h
      exacts [known r x x' (h.1 r rfl).1 (h.1 r rfl).2, blind _ _ x x' (h.2 r rfl)]
  refine ⟨fun a x => ∑ r, c a r (gP x) (team q (gY x)) * W a (.inl r) x, by unfold team gP gY; ptime,
    fun a => ⟨Fin (R a), inferInstance, fun r => [(q, r)], fun r => W a (.inl r),
      fun r => ⟨le_rfl, by simp, fun x x' blocks views => blind a _ x x' ⟨fun _ _ => ⟨blocks, views⟩, nofun⟩⟩,
      by simp [mon]⟩, ?_⟩
  refine ((BlindSum.sum (n := fun _ => 1 * 1) (T := fun a r x => d a r.1 r.2 (gY x (some (q, r.1))) * W a (.inr r) x)
    (.mul (.of_blind none (by unfold gY; ptime) fun p x x' same =>
      congrArg (d p.1 p.2.1 p.2.2) ((off (i := none) same).2 (some (q, p.2.1)) (Option.some_ne_none _))) ?_)
    ((Listed.const _).prod hR) hX).mono fun a => by simp).congr fun a x => ?_
  · refine ⟨⟨fun _ => Unit⟩, fun p _ j x => if j = some (q, p.2.1) then W p.1 (.inr p.2) x else 1, hX.weaken,
      by dsimp only; ptime, by simp, fun p _ j x x' same => ite_congr rfl (fun eq => ?_) fun _ => rfl,
      by simp [-Fintype.prod_option]⟩
    exact blind _ _ x x' ⟨nofun, fun r h => Sum.inr.inj h ▸ eq ▸ same⟩
  · rw [eq, Fintype.sum_sum_type]
    exact add_add_cancel_left _ _

/-- The next digest halves the degree of one monomial. -/
theorem step (q : Fin N) (later : 1 ≤ q.1) (pos : ∀ a, 0 < T * R a) {k i : ℕ} {v : Fin K → ∀ a, Table (Pt K (f a) N T)}
    (hv : ∀ l, PTime e (v l)) (first : ∀ l a, Fil (ζ a) (c a) 1 1 (v l a))
    (hη : ∀ l, BlindSum e (fun _ => Off) (fun a => T * R a) fun a x => v l a x + leaf (S a) l x) (hσ : PTime e σ)
    (mem : ∀ a, Fil (ζ a) (c a) q k (σ a)) (M : Finset (Fin K)) (small : #M ≤ 2 * i + 1) :
    LowDegree e (fun _ => Off) (fun l a x => v l a x + leaf (S a) l x) (fun a => Fil (ζ a) (c a) (q + 1) (k + K)) i
      (fun a => (N * R a + 1) ^ k * (2 * (T * R a)) ^ (2 * K))
      fun a x => σ a x * ∏ l ∈ M, (v l a x + leaf (S a) l x) := by
  obtain ⟨weights, W, hW, known, eq⟩ := exists_expansion hf hζ hc hσ mem
  have hX := hσ.listed
  have hI := hW.listed
  have := weights.unlam
  choose z hz next near using round (hf.pull _ ptree_ext) hζ.weaken hc.weaken hd.weaken
    (fun p => merge p.1) hS.weaken q hW.unlam fun p => known p.1 p.2
  have lift (a r) : Fil (ζ a) (c a) (q + 1) 0 (W a r) := (Fil.ofDet (known a r)).mono (Nat.le_succ _) le_rfl
  obtain ⟨co, B, hco, mem, high, hB, halved⟩ := LowDegree.halve (R := fun _ => Off) (j := 1)
    (η := fun l p x => v l p.1 x + leaf (S p.1) l x) (z := fun l p x => z l p x + W p.1 p.2 x * v l p.1 x)
    (fun p => Fil.graded (ζ := ζ p.1) (c := c p.1) (n := q + 1)) hW.unlam
    (fun l => by have := hz l; have := hv l; generalize z l = z, v l = v at *; ptime) (fun p => lift p.1 p.2)
    (fun l p => (next l p).add ((lift p.1 p.2).mul ((first l p.1).mono (by omega) le_rfl))) (fun p => pos p.1)
    (fun l => (hη l).pull _ ptree_ext)
    (fun l => (near l).congr fun p x => by rw [mul_add, add_assoc, add_add_cancel_left]) M small
  refine ⟨fun M' a x => ∑ r, mon (c a) (monomial q r) x * co M' ⟨a, r⟩ x,
    fun a x => ∑ r, mon (c a) (monomial q r) x * B ⟨a, r⟩ x,
    fun M' => by have := hco M'; dsimp only; generalize co M' = co at this; ptime, fun M' a => Fil.sum _ fun r _ => ?_,
    fun M' large a x => by simp [high M' large], ?_, fun a x => ?_⟩
  · refine (((Fil.ofMon (e := k) (n := q) ⟨?_, fun o mem => ?_⟩).mono (Nat.le_succ _) le_rfl).mul (mem M' ⟨a, r⟩)).mono
      le_rfl (by simp)
    · exact ((List.length_filter_le ..).trans (List.length_filterMap_le ..)).trans (by simp)
    · exact of_decide_eq_true (List.mem_filter.1 mem).2
  · exact (BlindSum.sum (n := fun a => 1 * (2 * (T * R a)) ^ (2 * Fintype.card (Fin K)))
      (T := fun a r x => mon (c a) (monomial q r) x * B ⟨a, r⟩ x)
      (.mul (.of_blind none weights.unlam fun _ _ _ same => mon_spare same _) hB) hI hX).mono fun a => by simp
  · simp only [eq, sum_mul, mul_assoc, fun r => halved ⟨a, r⟩ x, mul_add (mon _ _ x), sum_add_distrib, mul_sum]
    rw [sum_comm]

end ManyLookups

variable {α : Type} {e : α → Unif.Tree}

/-- Take any K tables S that are indexed by a pointer of lo bits and by the blocks. The product of K lookups is a
computed sum of 2^A terms E W and of 2^A blind products. The factor E does not depend on S, and W sees the pointers only
through a digest ζ of m bits. -/
def Decomposes (e : α → Unif.Tree) (K : ℕ) (L : Type) [Coded L] [Fintype L] (lo f m A : α → ℕ) : Prop :=
  ∃ (Z I : IndexSets α) (ζ : ∀ a, (Fin K → V (lo a)) × (L → V (f a)) → Z.T a)
    (E : ∀ a, I.T a → (Fin K → V (lo a)) × (L → V (f a)) → F2)
    (W : ∀ a, (Fin K → V (lo a) → (L → V (f a)) → F2) → I.T a → Z.T a → (L → V (f a)) → F2),
    Listed e Z.T ∧ (∀ a, Fintype.card (Z.T a) ≤ 2 ^ m a ∧ Fintype.card (I.T a) ≤ 2 ^ A a) ∧ PTime e ζ ∧ PTime e E ∧
    PTime (ext e fun a => Fin K → V (lo a) → (L → V (f a)) → F2) (fun p => W p.1 p.2) ∧
    BlindSum (ext e fun a => Fin K → V (lo a) → (L → V (f a)) → F2) (fun _ => OffBlock) (fun p => 2 ^ A p.1)
      fun p (x : (Fin K → V (lo p.1)) × (L → V (f p.1))) =>
        ∏ l, p.2 l (x.1 l) x.2 + ∑ r, E p.1 r x * W p.1 p.2 r (ζ p.1 x) x.2

open ManyLookups in
/-- **Lemma 10.5.** Q + 1 digests decompose a product of fewer than 2^Q lookups. -/
theorem Merges.decomposes {K T Q : ℕ} {lam m b lo f A : α → ℕ}
    (h : Merges e (Fin K) (Fin T) lam lam m (fun a => Fin (2 ^ b a)) fun a => Fin (2 ^ b a)) (K_pos : 0 < K)
    (T_pos : 0 < T) (enough : K < 2 ^ Q) (hlam : LogSize e lam) (hm : LogSize e m) (hlo : LogSize e lo)
    (hf : LogSize e f) (room : ∀ a, K * 2 ^ lo a ≤ 2 ^ lam a ∧ f a ≤ lam a)
    (terms : ∀ a, Q + (Q + 1) * K * (b a + Q + 1) + 2 * K * (b a + T + 3) ≤ A a) :
    Decomposes e K (Pl (Q + 1) T) lo f (fun a => (Q + 1) * m a) A := by
  classical
  obtain ⟨ζ, c, d, hζ, hc, hd, merge⟩ := h
  have : Nonempty (Fin K) := ⟨⟨0, K_pos⟩⟩
  have ⟨_, _, _, _⟩ := hlam
  have hX := points hlam K (Q + 1) T
  have hZ := hm.cube.piConst (Fin (Q + 1))
  have := hlo.cube.piConst (Fin K)
  have := hf.cube.piConst (Pl (Q + 1) T)
  have := hlam.cube.piConst (Pl (Q + 1) T)
  -- A pointer is tagged with the number of its table, and a block is padded.
  obtain ⟨tag, untag, htag, huntag, tagged⟩ :=
    ((Listed.const (Fin K)).prod hlo.cube).exists_retraction hlam.cube fun a => by simpa using (room a).1
  obtain ⟨pad, cut, hpad, hcut, padded⟩ :=
    hf.cube.exists_retraction hlam.cube fun a => by simpa using Nat.pow_le_pow_right two_pos (room a).2
  obtain ⟨point, hpoint, parts⟩ :
      ∃ point : ∀ a, (Fin K → V (lo a)) × (Pl (Q + 1) T → V (f a)) → Pt K (lam a) (Q + 1) T → F2, PTime e point ∧
        ∀ a x, gP (point a x) = (fun l => tag a (l, x.1 l)) ∧ gY (point a x) = fun j => pad a (x.2 j) :=
    ⟨fun a x => Sum.elim (fun y => tag a (y.1, x.1 y.1) y.2) fun y => pad a (x.2 y.1) y.2, by ptime,
      fun _ _ => ⟨rfl, rfl⟩⟩
  let S (p : Σ a, Fin K → V (lo a) → (Pl (Q + 1) T → V (f a)) → F2) (v : V (lam p.1))
    (y : Pl (Q + 1) T → V (lam p.1)) : F2 := p.2 (untag p.1 v).1 (untag p.1 v).2 fun j => cut p.1 (y j)
  have hS : PTime (ext e _) S := by unfold S; ptime
  -- The first digest serves each lookup, and the other Q digests bring the degree down to 0.
  have hlam' := hlam.pull (e' := ext e fun a => Fin K → V (lo a) → (Pl (Q + 1) T → V (f a)) → F2) _ ptree_ext
  choose v hv first hη using ManyLookups.round (σ := fun _ _ => 1) hlam' hζ.weaken hc.weaken hd.weaken
    (fun p => merge p.1) hS 0 (by ptime) fun _ _ _ _ _ => rfl
  simp only [one_mul] at hη
  have start := LowDegree.start (R := fun _ => Off) (η := fun l p x => v l p x + leaf (S p) l x) hX.weaken
    (fun p => Fil.graded (ζ := ζ p.1) (c := c p.1) (n := 1)) hv first
  obtain ⟨B, hB, last⟩ := LowDegree.rounds (Q := Q) (G := fun p q => Fil (ζ p.1) (c p.1) (q + 1) ((q + 1) * K))
    (R := fun _ => Off) (η := fun l p x => v l p x + leaf (S p) l x) (T := fun p x => ∏ l, leaf (S p) l x)
    (N := fun p => 2 ^ ((Q + 1) * K * (b p.1 + Q + 1)) * (4 * (T * 2 ^ b p.1)) ^ (2 * K)) (e := ext e _)
    (by simpa only [Fintype.card_fin, zero_add, one_mul, add_add_cancel_left] using start) (by simpa using enough)
    (fun _ _ => Fil.const 0) (fun _ _ _ _ h h' => h.add h') fun q lt σ hσ mem i M small => by
      obtain ⟨co, B, hco, mem, high, hB, eq⟩ :=
        step hlam' hζ.weaken hc.weaken hd.weaken (fun p => merge p.1) hS ⟨q + 1, by omega⟩ (Nat.le_add_left 1 q)
          (fun _ => Nat.mul_pos T_pos (Nat.two_pow_pos _)) hv first hη hσ mem M small
      exact ⟨co, B, hco, fun M' p => (mem M' p).mono le_rfl (add_one_mul ..).ge, high, hB.mono
        fun p => Nat.mul_le_mul (lists (Nat.mul_le_mul_right K (by omega))) (Nat.pow_le_pow_left (by omega) _), eq⟩
  -- What is left is expanded in the monomials. Its weights depend only on the digests and the blocks.
  have := hB.ptime
  obtain ⟨-, W, hW, known, eq⟩ :=
    exists_expansion (σ := fun p x => ∏ l, leaf (S p) l x + B p x) hlam' hζ.weaken hc.weaken
      (by unfold leaf gP gY; clear_value S; ptime) last
  have weights := (exists_expansion (N := Q + 1) (n := Q + 1) (k := (Q + 1) * K) (σ := fun _ _ => 0) hlam hζ hc
    (by ptime) fun _ => Fil.const 0).1
  have := weights.listed
  have := weights.unlam
  obtain ⟨views, hviews, seen⟩ : ∃ views : ∀ a, (Pt K (lam a) (Q + 1) T → F2) → Fin (Q + 1) → V (m a),
      PTime e views ∧ ∀ a x q, views a x q = vw (ζ a) q x :=
    ⟨fun a x q => vw (ζ a) q x, by unfold vw team gP gY; ptime, fun _ _ _ => rfl⟩
  refine ⟨⟨fun a => Fin (Q + 1) → V (m a)⟩, ⟨fun a => Fin ((Q + 1) * K) → Option (Fin (Q + 1) × Fin (2 ^ b a))⟩,
    fun a x => views a (point a x), fun a r x => mon (c a) (monomial (Q + 1) r) (point a x),
    fun a s r ξ y => if ∃ x, views a x = ξ ∧ gY x = (fun j => pad a (y j)) ∧ W ⟨a, s⟩ r x = 1 then 1 else 0,
    hZ, fun a => ⟨by simp [← pow_mul, mul_comm], ?_⟩, by dsimp only; ptime, by dsimp only; ptime,
    by dsimp only; unfold gY; ptime, ?_⟩
  · exact le_trans (by simp)
      ((lists (Q := Q) (a := b a) (K := K) le_rfl).trans (Nat.pow_le_pow_right two_pos (by have := terms a; omega)))
  refine ((hB.comap (fun p => point p.1) hpoint.weaken fun p j x x' same y out => ?_).mono fun p => ?_).congr
    fun p x => ?_
  · obtain ⟨l, i⟩ | ⟨j', i⟩ := y
    · exact congrFun₂ (((parts _ x).1.trans (by rw [same.1])).trans (parts _ x').1.symm) l i
    · refine (congrFun₂ (parts _ x).2 j' i).trans (Eq.trans ?_ (congrFun₂ (parts _ x').2 j' i).symm)
      simp only [same.2 j' fun eq => out (eq ▸ mem_image.2 ⟨i, mem_univ _, rfl⟩)]
  · refine le_trans ?_ (Halving.GameStep.count.trans (Nat.pow_le_pow_right two_pos (terms p.1)))
    exact Nat.mul_le_mul_left _
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right two_pos (by rw [Fintype.card_fin]; omega)))
  · have lookups : ∏ l, p.2 l (x.1 l) x.2 = ∏ l, leaf (S p) l (point p.1 x) := by
      simp only [leaf, S, parts, tagged, padded]
    rw [← add_add_cancel_left (∏ l, leaf (S p) l (point p.1 x)) (B p _), eq, lookups]
    refine congrArg _ (sum_congr rfl fun r _ => congrArg _ ?_)
    rcases F2.eq_zero_or_one (W p r (point p.1 x)) with value | value <;> rw [value]
    · exact ite_eq_right fun ⟨x', same, blocks, one⟩ => zero_ne_one (value.symm.trans
        ((known p r x' _ (blocks.trans (parts _ x).2.symm) fun q _ => by rw [← seen, ← seen, same]).symm.trans one))
    · exact ite_eq_left ⟨_, rfl, (parts _ x).2, value⟩

end NoAdvice
