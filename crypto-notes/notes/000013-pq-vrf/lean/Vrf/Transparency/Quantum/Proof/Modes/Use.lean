import Vrf.Transparency.Quantum.Statement.ModesUse
import Vrf.Transparency.Quantum.Proof.Modes.Doubles
import Vrf.Transparency.Quantum.Proof.Lifts
/-! # The ideal values at the terms of the theorems -/
noncomputable section
namespace Vrf.Transparency.Post
open Classical Common Vrf.Nizk Vrf.Core Vrf.Qrom Fintype

theorem doublesPub : DoublesPub := by
  intro K S F C Sd Pf Q A _ _ _ _ _ _ inn out E j q d h m κ D z hκ hE c hm ε
  have := doublesKeyed F K Q A inn out E j q d h m κ (List.map (fun p => (p.h, p.c)) <$> D) z hκ hE (c.map _)
    (Hop.leaves_bind hm fun l hl => (List.length_map _).trans_le hl)
  simp only [doubles, Ideal.fixing, via_map, Functor.map_map, List.mem_map, exists_exists_and_eq_and] at this
  exact ⟨this, this⟩
theorem work_zero (j h : ℕ) : work ((j : ℝ) * (0 : ℕ)) (0 : ℕ) (h : ℕ) = h := by simp [work]
theorem named_one {Q Y Pub Key : Type} {A : Q → Type} {B : Y → Type} (o : Pub → Key → Prop) (E : Env Q A) (p : Prog Y B Pub) (f) :
    doubles o E ((([·]) <$> p).via f) = E.Pr (Double o <$> p.via f) := by simp [doubles, via_map]
theorem lone_keyed {Q K S F : Type} {A : Q → Type} [AddCommGroup F] [AddCommGroup K] [Fintype F] [Fintype K] [Fintype S] [Nonempty S]
    {inn out : K →+ F} {κ} (z : Ideal.Sized κ inn out) (hκ : κ ≤ 136) {W : Env Q A} (hW : Quantum.Tabled W all) (x : S → Q) (r : ∀ s, A (x s) → F)
    (x' : S → F → Q) : (Ideal.ideally fun P => W.Pr (.draw (unif K) fun k => .draw (unif S) fun s => .ask (x s) fun h =>
      .ask (x' s (Ideal.keyed inn out P k (r s h))) fun _ => .ret (Double (fun p k => Ideal.keyed inn out P k p.1 = p.2)
        (r s h, Ideal.keyed inn out P k (r s h))))) ≤ 4 / 2 ^ (320 - κ) := by
  have := doublesKeyed F K _ _ inn out W 0 0 0 1 1 κ (([·]) <$> .draw (unif K) fun k => .draw (unif S) fun s =>
    .ask (.inr (x s)) fun h => .ask (.inl (true, r s h + inn k)) fun y => .ask (.inr (x' s (y + out k))) fun _ => .ret (r s h, y + out k))
    z hκ hW (.classical (Law.calls_map.2 (by simp [Law.Calls]))) fun _ _ _ _ _ => le_rfl
  rw [work_zero] at this
  simp only [Ideal.fixing, named_one] at this
  exact this.trans (le_of_eq (by norm_num))
theorem lonelyIdeal : LonelyIdeal := by
  refine ⟨fun X K S F C Sd Pf Z V _ _ _ _ _ _ inn out κ j z hκ => ⟨fun W hW => ?_, fun W hW => ?_⟩, fun X K S B Z V _ _ _ _ _ _ p j W hK hW => ?_⟩
  · exact lone_keyed z hκ hW (fun s => .inl (.inl (.inl (j.bodd, s)))) (fun _ h => h) fun s c => .inl (.inl (.inr ((j.bodd, s), c)))
  · exact lone_keyed z hκ hW (fun s => .inl (.inl (.inl (.inl (false, s))))) (fun _ h => h) fun s c => .inl (.inl (.inl (.inr ((false, s), c))))
  · have := doublesBlock X K S B _ _ p W 0 0 0 2 1 (([·]) <$> .draw (unif K) fun k => .draw (unif S) fun s =>
      .ask (.inr (.inl (.inl s))) fun β : B => .ask (.inl (k, true, p.r₀ + β)) fun a => .ask (.inl (k, true, p.r₁ + β)) fun b =>
      .ret ⟨s, a, b, β⟩) hK hW (.classical (Law.calls_map.2 (by simp [Law.Calls]))) fun _ _ _ _ _ => le_rfl
    rw [work_zero] at this
    simp only [Block.fixing, named_one] at this
    exact this.trans (le_of_eq (by norm_num))
end Vrf.Transparency.Post
