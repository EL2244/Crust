import BlockCiphers.ShortWitnesses.Summation.ReplacingUnselectedKeys
import Foundations.Prob.Predict

/-! If a table is encrypted entry by entry and one key is revealed at a masked position, that position is uniform
and the other entries stay hidden (`masked_table`). If a garbling receives masked inputs as labels, and its value
does not depend on the masks, the labels look uniform (`sim_labels`). -/

open scoped Classical

noncomputable section

namespace Pke.Kdm

variable {s : ℕ} {ε δ : ℝ}

/-- For the index c, the entry S c h is stored at the place h = c + ψ under the key belonging to h. One place
is revealed together with its key: this place is uniform, and the remaining entries stay hidden. -/
theorem masked_table {C K : Type} {T : Str} [AddCommGroup C] [Bits C] [LinearBits C] [Fintype C] [DecidableEq C]
    [Bits K] [Finite K] [Nonempty K] {pad : K → T} (h : Pseudorandom s ε pad) (c : C) (S : C → C → T) :
    (law fun p : C × (C → K) => ((c + p.1, p.2 (c + p.1)), fun a => S (a + p.1) a + pad (p.2 a)))
      ≈[s, Fintype.card C * ε]
      law fun p : (C × K) × (C → T) => (p.1, Function.update p.2 p.1.1 (S c p.1.1 + pad p.1.2)) := by
  have coins := law_pair_unif (law_add_left c) fun a => law_update (K := fun _ : C => K) a
  let e : (C × K) × (C → K) ≃ C × (C → K) × K :=
    ⟨fun p => (p.1.1, p.2, p.1.2), fun p => ((p.1, p.2.2), p.2.1), fun _ => rfl, fun _ => rfl⟩
  rw [← law_comp coins, ← law_equiv e]
  refine Indist.law_prod fun q => ?_
  have := Indist.map_shift (Pseudorandom.pi fun a => h.const_add (S (a + (c + q.1)) a))
    (f := fun V => (q, Function.update V q.1 (S c q.1 + pad q.2))) (IsProj.isShift (by fun_prop))
  rw [law_map, unif_map] at this
  convert this using 2 with k
  funext k
  refine Prod.ext (by simp [e, LinearBits.add_add_cancel_left]) (funext fun a => ?_)
  by_cases ha : a = q.1
  · subst ha
    simp [e, add_left_comm _ c, LinearBits.add_self]
  · simp [e, ha]

namespace Garbling

variable {C I J K : Type} {O : Str} [Bits C] [Finite I] [Fintype J] [Finite K] [Nonempty K]
  {f : C × (I ⊕ J → F2) → O} {W : ℕ} (G : Garbling f s δ W) {pad : K → G.Pd}

/-- For the inputs in J, the pads are derived from keys. -/
theorem sim_keys (h : Pseudorandom s ε pad) (c : C) (x : I → F2) (act : I → G.Pd) (y : J → F2) (k : J → K) :
    (law fun p : (G.Ω × (I → F2 → G.Pd)) × (J → F2 → K) =>
      G.gb p.1.1 (c, Sum.elim (plant₂ act x p.1.2) fun j b => pad (plant₂ k y p.2 j b)))
      ≈[s, Fintype.card J * ε + δ]
      law fun r : G.R => (r, G.ev (Sum.elim x y, Sum.elim act fun j => pad (k j), r) + f (c, Sum.elim x y)) := by
  refine Indist.trans (Indist.law_prod (Y := fun p : (G.Ω × (I → F2 → G.Pd)) × (J → F2 → G.Pd) =>
    G.gb p.1.1 (c, Sum.elim (plant₂ act x p.1.2) (plant₂ (fun j => pad (k j)) y p.2))) fun q => ?_) ?_
  · exact ((G.shift q.1 c).sumElim_right (plant₂ act x q.2)).idle h k y
  let e : (G.Ω × (I → F2 → G.Pd)) × (J → F2 → G.Pd) ≃ G.Ω × (I ⊕ J → F2 → G.Pd) :=
    (Equiv.prodAssoc ..).trans (.prodCongr (.refl _) (Equiv.sumArrowEquivProdArrow ..).symm)
  have := G.sim c (Sum.elim x y) (Sum.elim act fun j => pad (k j))
  rw [← law_equiv e] at this
  convert this using 2
  exact funext fun p => congrArg (fun T => G.gb p.1.1 (c, T)) (plant₂_sumElim act _ x y p.1.2 p.2).symm

/-- The inputs n in J are masked by secret bits π and revealed as labels, and the value v is the same for
every π. The labels then look uniform. -/
theorem sim_labels [Bits K] (h : Pseudorandom s ε pad) (c : (J → F2) → C) (x : I → F2) (act : I → G.Pd) (n : J → F2)
    {v : O} (hv : ∀ π, f (c π, Sum.elim x (n + π)) = v) :
    (law fun p : ((J → F2) × (J → F2 → K)) × G.Ω × (I → F2 → G.Pd) =>
      (G.gb p.2.1 (c p.1.1, Sum.elim (plant₂ act x p.2.2) fun j b => pad (p.1.2 j b)),
        fun j => (n j + p.1.1 j, p.1.2 j (n j + p.1.1 j))))
      ≈[s, Fintype.card J * ε + δ]
      law fun p : (J → F2 × K) × G.R => ((p.2, G.ev (Sum.elim x fun j => (p.1 j).1,
        Sum.elim act fun j => pad (p.1 j).2, p.2) + v), p.1) := by
  have cancel (y : J → F2) : n + (n + y) = y := add_add_cancel_left n y
  have coins := law_pair_unif (law_pair_unif (law_add_left n) fun y => law_plant₂ (P := K) y)
    fun _ => law_id (Ω := G.Ω × (I → F2 → G.Pd))
  let e : (J → F2 × K) × (G.Ω × (I → F2 → G.Pd)) × (J → F2 → K) ≃
      ((J → F2) × (J → F2 → K) × (J → K)) × G.Ω × (I → F2 → G.Pd) :=
    ⟨fun p => ((fun j => (p.1 j).1, p.2.2, fun j => (p.1 j).2), p.2.1),
      fun p => (fun j => (p.1.1 j, p.1.2.2 j), p.2, p.1.2.1), fun _ => rfl, fun _ => rfl⟩
  rw [← law_comp coins, ← law_equiv e]
  refine Indist.law_prod fun L => ?_
  have := (G.sim_keys h (c (n + fun j => (L j).1)) x act (fun j => (L j).1) fun j => (L j).2).map_shift
    (f := fun T => (T, L)) (by fun_prop)
  rw [law_map, law_map, ← hv (n + fun j => (L j).1), cancel] at *
  convert this using 2
  refine funext fun p => Prod.ext rfl (funext fun j => ?_)
  have := congrFun (cancel fun j => (L j).1) j
  simp only [Pi.add_apply] at this
  simp [e, this, plant₂]

end Garbling

end Pke.Kdm
