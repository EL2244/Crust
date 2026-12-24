import ThreeXors.Background.Circuits.SeedGuessingBound
import ThreeXors.GeneralTheorem.ExplicitTree.TreeAndStatements
import ThreeXors.IndependentFactors.RunningTime.ListingSmallSubcubes
import ThreeXors.IndependentFactors.RunningTime.RootCodesAndSupports

/-! # Generators with long seeds

A scheme built from a generator with N seed bits has a fraction 2^-N of incorrect keys. To make this small without any
assumption, the proof of Theorem 29.11 lengthens the seed by bits that are copied to the output. This file does that,
and shows that the numbers of the two scales are computable. -/

open scoped Classical

noncomputable section
set_option synthInstance.maxSize 4096
namespace Pke.GeneralProof
open Notions Pke.Keys Pke.IndependentFactors Unif Pke.WeakPrfs.Lin Pke.Schemes

/-- The generator G with μ further seed bits, which are copied to the output. -/
def longer {N : ℕ} (μ : ℕ) (G : V N → V N × F2) (x : V (N + μ)) : V (N + μ) × F2 :=
  (Fin.append (G (left x)).1 (right x), (G (left x)).2)

/-- Copying further seed bits costs no security. -/
theorem longer_secure {N μ s : ℕ} {ε : ℝ} {G : V N → V N × F2} (h : Pseudorandom s ε G) :
    Pseudorandom s ε (longer μ G) := by
  have split : law (fun x : V (N + μ) => ((left x, right x) : V N × V μ)) = unif _ :=
    law_bijective (Fin.appendEquiv N μ).symm.bijective
  refine ((h.pair_unif (β := V μ)).comp_key split).map_proj
    (f := fun p : (V N × F2) × V μ => ((Fin.append p.1.1 p.2, p.1.2) : V (N + μ) × F2)) (by fun_prop) (law_bijective ?_)
  refine Function.bijective_iff_has_inverse.2 ⟨fun q => ((left q.1, q.2), right q.1), fun p => ?_, fun q => ?_⟩
  · simp only [left_append, right_append]
  · exact Prod.ext ((Fin.appendEquiv N μ).apply_symm_apply q.1) rfl

/-- The branching programs of the longer generator can be written in polynomial time. -/
theorem uStep_longer {α : Type} {e : α → Unif.Tree} {N c μ : α → ℕ} {G : ∀ a, V (N a) → V (N a) × F2}
    (h : UStep e G c) (hμ : PTime e μ) : UStep e (fun a => longer (μ a) (G a)) fun a => c a + 1 := by
  have hN := h.seed
  have hX : Listed e fun a => Idx (V (N a + μ a)) := by ptime
  have l : UAffine e fun a (x : V (N a + μ a)) => (left x : V (N a)) := by unfold left; ptime
  have r : UAffine e fun a (x : V (N a + μ a)) => (right x : V (μ a)) := by unfold right; ptime
  have glue : UProj e fun a (p : (V (N a) × F2) × V (μ a)) => ((Fin.append p.1.1 p.2, p.1.2) : V (N a + μ a) × F2) := by
    ptime
  exact ⟨hN.addNat hμ, h.size.succ, glue.comp_progs (((h.progs.comp_affine l hX).mono fun _ => Nat.le_succ _).prodMk
    (r.uProgs.mono fun _ => Nat.le_add_left ..)) (fun _ => Nat.le_add_left ..) hX⟩

/-- A generator with N seed bits is not secure at any level above 4 (N + 1), since the seed can be guessed. -/
theorem level_le_of_seed_length {N c L : ℕ} {G : V N → V N × F2} (circ : HasCirc G c)
    (h : Pseudorandom (2 ^ L) (lv L) G) : L ≤ 4 * (N + 1) := by
  by_contra big
  have := BiasedNoise.step_le_two_pow ⟨circ, h⟩ (le_trans (by omega) L.lt_two_pow_self.le)
  have := (Nat.pow_le_pow_iff_right one_lt_two).1 this
  omega

/-- The generators can be taken to have seeds of at least J bits. Moreover, the levels at which they are secure are
bounded by a function `bd` of the code, so that there is a best one. -/
theorem gens_long {α : Type} {e : α → Unif.Tree} {J L : α → ℕ} {ok : α → Prop}
    (h : HasGenerator e J L ok) (hJ : PTime e J) :
    ∃ (w : α → ℕ) (Q : (Σ a, V (w a)) → Prop) (N c : {x // Q x} → ℕ) (G : ∀ x, V (N x) → V (N x) × F2)
      (bd : Unif.Tree → ℕ),
    PTime e w ∧ PDec (ext e fun a => V (w a)) Q ∧ UStep (sub (ext e fun a => V (w a)) Q) G c ∧
    (∀ a, Rare (J a) fun y : V (w a) => ¬Q ⟨a, y⟩) ∧ (∀ a, 0 < J a → ok a → L a ≤ bd (e a)) ∧
    ∀ x : {x // Q x}, J x.1.1 ≤ N x ∧ (ok x.1.1 → Pseudorandom (2 ^ L x.1.1) (lv (L x.1.1)) (G x)) := by
  obtain ⟨w, Q, N, c, G, hw, hQ, step, rare, good⟩ := h
  obtain ⟨k, hk⟩ := step.seed.pbound
  obtain ⟨b, ⟨k', hb⟩, string⟩ := (PBound.size (e := ext e fun a => V (w a))).exists_forall_le (PSpace.cube hw).bounded
  refine ⟨w, Q, _, _, _, fun T => 4 * (((T.size + 1) ^ k' + 1) ^ k + 1), hw, hQ,
    uStep_longer step hJ.weaken.restrict, rare,
    fun a pos fine => ?_, fun x => ⟨Nat.le_add_left .., fun fine => longer_secure (good x fine)⟩⟩
  obtain ⟨y, pass⟩ := exists_not_of_rare ((rare a).of_le pos)
  let x : {x // Q x} := ⟨⟨a, y⟩, not_not.1 pass⟩
  refine (level_le_of_seed_length (step.progs.hasProgs x).hasCirc (good x fine)).trans
    (Nat.mul_le_mul_left _ (Nat.succ_le_succ ((hk x).trans ?_)))
  exact Nat.pow_le_pow_left (Nat.succ_le_succ ((string x.1).trans (hb a))) _

/-- The ratio ω = 2^j is at most U = ω^E. -/
theorem two_pow_le_U {c₀ W j : ℕ} (h : Generic.Setting c₀ W j) : 2 ^ j ≤ U j := by
  refine Nat.le_self_pow (Nat.ne_of_gt ?_) _
  unfold Generic.E
  cases Generic.segments Sig.ka <;> simp [Generic.exponent]

/-- In a setting, the depth W is much smaller than ω. -/
theorem setting_depth_le {c₀ W j : ℕ} (l : Generic.Large Sig.ka c₀) (h : Generic.Setting c₀ W j) :
    4 * (W + 12) ≤ 2 ^ j := by
  refine le_trans ?_ h.2.2.2
  have : 0 < c₀ := lt_of_lt_of_le (by decide) l.2.1
  exact Nat.mul_le_mul (Nat.le_mul_of_pos_right _ (Nat.pow_pos this)) (Nat.le_self_pow two_ne_zero _)

/-- The setting, the two scales m and U m, and the lengths of the tables at both are computable from the code of an
index. -/
theorem ptime_numbers_of_two_scales {c₀ : ℕ} (pos : 0 < c₀) : let e := inp (Ok c₀) args top
    PTime e (fun i => (i.1.1, 2 ^ i.1.2.1)) ∧ PTime e (fun i => i.1.2.2) ∧ PTime e (fun i => U i.1.2.1 * i.1.2.2) ∧
    PTime e (fun i => 2 ^ i.1.2.2) ∧ PTime e (fun i => 2 ^ (U i.1.2.1 * i.1.2.2)) ∧ PTime e fun i => 2 ^ top i.1 := by
  intro e
  have all : PTime e fun i => (args i.1, 2 ^ top i.1) := PTree.self
  have get (k : ℕ) : PTime e fun i => (args i.1).getD k 0 := .getD all.fst (.const k) (.const 0)
  have hW : PTime e fun i => i.1.1 := get 0
  have hj : PTime e fun i => i.1.2.1 := get 1
  have hm : PTime e fun i => i.1.2.2 := get 2
  have two {f} (hf : PTime e f) (le : ∀ i, f i ≤ top i.1) : PTime e fun i => 2 ^ f i :=
    .powNat (.const 2) hf (all.snd.pbound.two_pow_of_le le)
  have facts (i : {i // Ok c₀ i}) : i.1.2.1 ≤ top i.1 ∧ i.1.2.2 ≤ top i.1 ∧ U i.1.2.1 * i.1.2.2 ≤ top i.1 := by
    have a := two_pow_le_U i.2.1
    have b := i.1.2.1.lt_two_pow_self
    have c : U i.1.2.1 ≤ U i.1.2.1 * i.1.2.2 := Nat.le_mul_of_pos_right _ (pos.trans_le i.2.2)
    have d : i.1.2.2 ≤ U i.1.2.1 * i.1.2.2 := Nat.le_mul_of_pos_left _ (by omega)
    have f : U i.1.2.1 * i.1.2.2 ≤ top i.1 := Nat.mul_le_mul_right _ (Nat.le_self_pow two_ne_zero _)
    omega
  have hω := two hj fun i => (facts i).1
  have hz : PTime e fun i => U i.1.2.1 * i.1.2.2 := (hω.powConst _).mulNat hm
  exact ⟨hW.pair hω, hm, hz, two hm fun i => (facts i).2.1, two hz fun i => (facts i).2.2, all.snd⟩

end Pke.GeneralProof
