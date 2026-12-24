import BlockCiphers.ShortWitnesses.Summation.EncapsulationAtHiddenPoint
import BlockCiphers.ShortWitnesses.Summation.EncapsulationAtPublicPoint

/-! Builds the lowest level of encapsulation at a partly hidden point from an encapsulation at a public point
(`Pub.leaf`), with no loss in security (`Pub.Secure.leaf`). Here the combination of values is independent of the
hidden part, and the entries selected by the evaluation points are masked under the claim at the public part. -/

open scoped Classical

noncomputable section

namespace Pke.Kdm

open Finset

variable {lam s h D : ℕ} {δ : ℝ} {K : BinField h} {σ ρ J : Type} [Finite σ] [Finite ρ] [Fintype J] {A : Str}

/-- The coordinates that hold the bits of the points, for up to g values. -/
abbrev PointBits (K : BinField h) (σ ρ J : Type) [Finite σ] [Finite ρ] (g : ℕ) : Type :=
  Fin g × J × Idx (σ ⊕ ρ → K)

namespace Pub

variable {g : ℕ} (P : Pub lam K σ (.of (A × (PointBits K σ ρ J g → Key lam)))) (ι : P.Q ↪ Fin g)

/-- The bits of the points that y and w determine. -/
noncomputable def pointBits (F : Comb K ρ J) (y : σ → K) (w : P.W) : PointBits K σ ρ J g → F2 := fun a =>
  Function.extend ι (fun q => bit a.2.2 (Sum.elim (P.pts (y, w) q) (F.arg a.2.1 0) : σ ⊕ ρ → K)) 0 a.1

theorem isAffine_pointBits (F : Comb K ρ J) {w : (σ → K) → P.W} (hw : IsAffine w) (a : PointBits K σ ρ J g) :
    IsAffine fun y => P.pointBits ι F y (w y) a := by
  unfold pointBits
  by_cases ha : ∃ q, ι q = a.1
  · obtain ⟨q, hq⟩ := ha
    simp only [← hq, ι.injective.extend_apply]
    exact ((IsProj.id.sumElim (.const _)).bit _).isAffine.comp
      ((IsAffine.apply q).comp (P.pts_affine.comp (.prodMk .id hw)))
  · simpa only [Function.extend_apply' _ _ _ ha] using .const _

/-- The entries V are hidden by the second part of the mask, and this part is moved into the string. -/
def hide {T : Str} (V : PointBits K σ ρ J g → Key lam) (m : T × A × (PointBits K σ ρ J g → Key lam)) :
    (T × (PointBits K σ ρ J g → Key lam)) × A := ((m.1, m.2.2 + V), m.2.1)

theorem isShift_hide {T : Str} (V : PointBits K σ ρ J g → Key lam) : IsShift (hide (A := A) (T := T) V) := by
  unfold hide
  fun_prop

theorem pseudorandom_hide {T : Str} {Ω : Type} [Finite Ω] [Nonempty Ω]
    {Z : Ω → T × A × (PointBits K σ ρ J g → Key lam)} (hZ : Pseudorandom s δ Z) (V : PointBits K σ ρ J g → Key lam) :
    Pseudorandom s δ fun ω => hide V (Z ω) := by
  have bij : Function.Bijective (hide (A := A) (T := T) V) := Function.bijective_iff_has_inverse.2
    ⟨fun z => (z.1.1, z.2, z.1.2 - V), fun _ => by simp [hide], fun _ => by simp [hide]⟩
  simpa only [Pseudorandom, law_map, unif_map, law_bijective bij] using Indist.map_shift hZ (isShift_hide V)

/-- The construction of the lowest level. -/
noncomputable def leaf : Hid lam K σ ρ J A where
  T := .of (P.T × (PointBits K σ ρ J g → Key lam))
  X := P.X.sum (.two (PointBits K σ ρ J g))
  Q := P.Q
  Ξ := P.W × P.Ξ
  op p :=
    let m := P.op (p.1.1, fun a => p.2.1 (.inl a), p.2.2)
    (m.1.1, Sum.elim m.2 (p.1.2 + m.1.2))
  Ω := P.Ω × P.W
  src q j b := .inr (ι q, j, b)
  make ω Pol F _ e Y y :=
    let m := P.make ω.1 ω.2 (fun y' => F.eval Pol y' 0) e fun a => Y (.inl a)
    ((m.1, m.2.2 + fun a => Y (.inr a) (P.pointBits ι F y (P.wOf ω.1 y ω.2) a)), m.2.1)
  two _ _ _ := id
  affine _ _ F _ _ Y := .prodMk (.prodMk (.const _) (.add (.const _) (.pi fun a =>
    (IsAffine.of_F2 (Y (.inr a))).comp (P.isAffine_pointBits ι F (P.wOf_affine _ _) a)))) (.const _)

theorem point_leaf (F : Comb K ρ J) (y : σ → K) (w : P.W) (x : P.X.X → F2) (q : P.Q) (j : J) :
    (P.leaf ι (A := A)).point (Sum.elim x (P.pointBits ι F y w)) q j = Sum.elim (P.pts (y, w) q) (F.arg j 0) := by
  refine (AddEquiv.symm_apply_eq _).2 (funext fun b => ?_)
  exact ι.injective.extend_apply
    (fun q => bit b (Sum.elim (P.pts (y, w) q) (F.arg j 0) : σ ⊕ ρ → K)) _ q

/-- The vectors w are uniformly distributed, independently of the remaining coins. -/
theorem law_wOf {α : Type} (y : σ → K) (X : P.Ω → P.W → P.W → α) :
    (law fun p : P.Ω × P.W => X p.1 p.2 (P.wOf p.1 y p.2)) = law fun p : P.W × P.Ω => X p.2 (P.bOf p.2 y p.1) p.1 := by
  rw [← law_equiv (Equiv.prodComm P.Ω P.W)]
  refine law_prod_congr fun ω => ?_
  have bij : Function.Bijective (P.wOf ω y) :=
    Finite.injective_iff_bijective.1 (Function.LeftInverse.injective (P.bOf_wOf ω y))
  simpa only [P.bOf_wOf] using! law_comp (law_bijective bij) fun w => X ω (P.bOf ω y w) w

theorem op_leaf {t : P.T} {x : P.X.X → F2} {v : P.Q → K} {m : A × (PointBits K σ ρ J g → Key lam)}
    {z : P.X.X ⊕ PointBits K σ ρ J g → Key lam} (e : P.op (t, x, v) = (m, fun a => z (.inl a)))
    (x' : PointBits K σ ρ J g → F2) : (P.leaf ι).op ((t, m.2 + fun a => z (.inr a)), Sum.elim x x', v) = (m.1, z) := by
  have e' : P.op (t, fun a => Sum.elim x x' (.inl a), v) = (m, z ∘ .inl) := e
  simp only [leaf, e']
  exact congrArg (m.1, ·)
    ((congrArg _ (LinearBits.add_add_cancel_middle m.2 (z ∘ .inr))).trans (Sum.elim_comp_inl_inr z))

theorem Secure.leaf {φ : K →+ F2} (hP : P.Secure φ D s δ) : (P.leaf (J := J) (ρ := ρ) ι).Secure φ D 1 s δ := by
  intro Pol hPol F y hF
  choose S hS using hP (fun y' => F.eval Pol y' 0) (.sum _ fun j _ => (hPol _).const_mul _) y
  refine ⟨{ wit ξ := Sum.elim ((S ξ.1).wit ξ.2) (P.pointBits ι F y ξ.1)
            sim ξ v := ((S ξ.1).sim ξ.2 fun a => v (.inl a), ((S ξ.1).mask ξ.2).2 + fun a => v (.inr a))
            mask ξ := ((S ξ.1).mask ξ.2).1
            shift ξ := .prodMk (((S ξ.1).shift ξ.2).comp (by fun_prop)) (by fun_prop)
            opens ξ Y := ?_ }, fun u e Y => ?_⟩
  · refine .trans (congrArg (fun v => (P.leaf ι).op (_, _, v)) (funext fun q => ?_))
      (P.op_leaf ι ((S ξ.1).opens ξ.2 fun a => Y (.inl a)) _)
    exact sum_congr rfl fun j _ => congrArg (fun x => _ * Pol x) (P.point_leaf ..)
  · let V (w : P.W) (a : PointBits K σ ρ J g) : Key lam := Y (.inr a) (P.pointBits ι F y w a)
    have coins := P.law_wOf y fun ω b w => hide (V w) (P.make ω b (fun y' => F.eval Pol y' 0) e fun a => Y (.inl a))
    rw [hF.eq_of_one u 0]
    have sel (w x) : (fun a => (P.leaf ι).X.sel Y (Sum.elim x (P.pointBits ι F y w)) (.inr a)) = V w :=
      funext fun _ => ite_eq_right fun h => h.1
    constructor
    · intro good
      refine coins.symm ▸ Indist.law_prod fun w => ?_
      simp only [Kem.Sim.run, sel]
      exact ((hS w e _).right good).map_shift (isShift_hide (V w))
    · intro bad
      have := Pseudorandom.mix fun w => pseudorandom_hide ((hS w e fun a => Y (.inl a)).wrong bad) (V w)
      rwa [Pseudorandom, ← coins] at this

end Pub

end Pke.Kdm
