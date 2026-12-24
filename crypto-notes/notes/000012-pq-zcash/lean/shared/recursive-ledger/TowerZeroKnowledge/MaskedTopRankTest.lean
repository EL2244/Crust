import TowerZeroKnowledge.MaskedTopCheckedFormat
/-! The rank test of the code (opened points and the four conjugates of each pin are independent over K on the first m coefficients) gives MkT.T4'. -/
open Finset Classical
set_option linter.unusedSectionVars false
namespace TowerProofs
variable {K : Type} [Field K] [Fintype K] [CharP K 2]
theorem descend {I J : Type} [Fintype I] [Fintype J] {m : ℕ} (σ : K →+* K) (s4 : ∀ x, σ (σ (σ (σ x))) = x) {θ : K} (t : θ + σ θ + σ (σ θ) + σ (σ (σ θ)) ≠ 0) (u : I → ℕ → K) (hu : ∀ i c, σ (u i c) = u i c) (w : J → ℕ → K)
    (r : LinearIndependent K fun (x : I ⊕ J × Fin 4) (c : Fin m) => x.elim (u · c) fun y => σ^[y.2] (w y.1 c)) (a : I → K) (ha : ∀ i, σ (a i) = a i) (b : J → K) :
    ∃ g : Fin m → K, (∀ c, σ (g c) = g c) ∧ (∀ i, ∑ c : Fin m, u i c * g c = a i) ∧ ∀ j, ∑ c : Fin m, w j c * g c = b j := by
  generalize hT : θ + σ θ + σ (σ θ) + σ (σ (σ θ)) = T at t
  have sT : σ T = T := by rw [← hT]; simp only [map_add, s4]; ring
  let A : Matrix (I ⊕ J × Fin 4) (Fin m) K := fun x c => x.elim (u · c) fun y => σ^[y.2] (w y.1 c)
  have : LinearMap.range A.mulVecLin = ⊤ := Submodule.eq_top_of_finrank_eq ((LinearIndependent.rank_matrix (M := A) r).trans (by simp))
  obtain ⟨G, e⟩ := LinearMap.range_eq_top.mp this fun x => x.elim a (fun y => σ^[y.2] (b y.1)) * (θ / T)
  have k : ∀ x, ∑ c, A x c * G c = _ := fun x => congrFun e x
  simp only [A] at k
  refine ⟨fun c => G c + σ (G c) + σ (σ (G c)) + σ (σ (σ (G c))), fun c => by simp only [map_add, s4]; ring, fun i => ?_, fun j => ?_⟩ <;> simp only [mul_add, sum_add_distrib]
  · have k0 := k (.inl i); have k1 := congrArg σ k0; have k2 := congrArg σ k1; have k3 := congrArg σ k2
    simp only [Sum.elim_inl, map_sum, map_mul, map_div₀, hu, ha, sT] at k0 k1 k2 k3
    rw [k0, k1, k2, k3]; field_simp; linear_combination a i * hT
  · have k0 := k (.inr (j, 0)); have k1 := congrArg σ (k (.inr (j, 3))); have k2 := congrArg (fun x => σ (σ x)) (k (.inr (j, 2))); have k3 := congrArg (fun x => σ (σ (σ x))) (k (.inr (j, 1)))
    simp only [Sum.elim_inr, map_sum, map_mul, map_div₀, sT, show ((3 : Fin 4) : ℕ) = 3 from rfl, Fin.val_two, Fin.val_one, Fin.val_zero, Function.iterate_succ_apply', Function.iterate_zero_apply, s4] at k0 k1 k2 k3
    rw [k0, k1, k2, k3]; field_simp; linear_combination b j * hT
attribute [local irreducible] instFintypeQ
theorem rank_full_of_indep {Msg Cell S : Type} {N : Core Q Msg Cell S} {m η w} (hm : m ≤ N.L0.c.k ∧ ∀ q < N.L0.np, m ≤ 2 ^ ((N.L0.eta η q).drop 8).length) (hg : ∀ a I, N.L0.c.gen a I ∈ fix Q 32)
    (r : LinearIndependent Q fun (x : {a : Fin N.L0.c.n // a ∈ N.L0.ps w} ⊕ Fin N.L0.np × Fin 4) (c : Fin m) => x.elim (N.L0.c.gen ·.1 c) fun y => (iterateFrobenius Q 2 32)^[y.2] (eqT ((N.L0.eta η y.1).drop 8) c)) :
    MkT.T4' N (fix Q 32) (· < m) η w := fun a b => by
  obtain ⟨g, f, e1, e2⟩ := descend (iterateFrobenius Q 2 32) (fun x => by simp only [iterateFrobenius_def, ← pow_mul]; rw [show 2 ^ 32 * 2 ^ 32 * 2 ^ 32 * 2 ^ 32 = 2 ^ 128 by norm_num, ← card_Q, FiniteField.pow_card]) (θ := Q.of 2) (by
    have : ∀ n (x : Q), x ^ 2 ^ n = (fun y => y * y)^[n] x := fun n x => by induction n with | zero => simp | succ n ih => rw [pow_succ, pow_mul, ih, Function.iterate_succ_apply', sq]
    simp only [iterateFrobenius_def, this]; decide +kernel) (fun y : {a : Fin N.L0.c.n // a ∈ N.L0.ps w} => N.L0.c.gen y.1) (fun y c => hg y.1 c) (fun (q : Fin N.L0.np) => eqT ((N.L0.eta η q).drop 8)) r (fun y => a y.1) (fun y => (a y.1).2) (b ·)
  have s : ∀ n, m ≤ n → ∀ v : ℕ → Q, ∑ c ∈ range n, v c * (ex0 (fun c => (⟨g c, f c⟩ : fix Q 32)) c : fix Q 32) = ∑ c : Fin m, v c * g c := fun n l v => by
    rw [← sum_subset (range_mono l) fun c _ y => by simp [ex0, mt mem_range.mpr y], sum_range]; exact sum_congr rfl fun c _ => by simp [ex0]
  exact ⟨ex0 fun c => ⟨g c, f c⟩, fun c n => by by_contra y; exact n (dif_neg y), fun y l => by rw [← e1 ⟨y, l⟩, ← s _ hm.1]; simp only [Code.enc, mul_comm],
    fun q l => by rw [MkT.prw, mle_eq, ip, s _ (hm.2 q l)]; exact e2 ⟨q, l⟩⟩
#print axioms rank_full_of_indep
end TowerProofs
