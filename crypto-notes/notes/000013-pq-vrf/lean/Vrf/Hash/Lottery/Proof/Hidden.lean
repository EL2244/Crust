import Vrf.Hash.Secrecy.Main
import Vrf.Hash.Lottery.Proof.Secret
import Vrf.Hash.Lottery.Proof.Errs
import Vrf.Hash.Lottery.Statement
/-! # Secrecy with the chain tree's bound, and the page's numbers -/
noncomputable section
namespace Vrf.Hash.Lottery
open Classical Common Function Common.Prog Quantum Quantum.Textbook Vrf.Core
theorem close_add {p p' p'' x ε η : ℝ} (h : Close p p' x ε) (k : |p' - p''| ≤ η) (hx : 0 ≤ x) (hε : 0 ≤ p + ε) :
    Close p p'' x (ε + η) := by
  obtain ⟨a, b, c⟩ := h
  have k' := abs_le.1 k; have a' := abs_le.1 a
  have η0 : 0 ≤ η := (abs_nonneg _).trans k
  refine ⟨abs_le.2 ⟨by linarith, by linarith⟩, b.trans (add_le_add_left (Real.sqrt_le_sqrt (by linarith)) _), ?_⟩
  have u := Real.sqrt_nonneg (p + ε); have v : √(p + ε) ≤ √(p + (ε + η)) := by gcongr; linarith
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  have := (Real.sqrt_le_iff.1 c).2
  nlinarith [Real.sq_sqrt hε, Real.sq_sqrt (show 0 ≤ p + (ε + η) by linarith)]
theorem plain_carried {Q Q' α : Type} {R : Q → Type} {R' : Q' → Type} {f : (x : Q) → Prog Q' R' (R x)}
    (hf : ∀ x, (∃ y, f x = .ret y) ∨ ∃ (z : Q') (m : R' z → R x), f x = .ask z fun y => .ret (m y)) {p : Prog Q R α} {o k} (h : Law.Plain o p k) :
    Law.Plain (fun _ => true) (p.via f) k := by
  induction p generalizing k with
  | ret a => trivial
  | draw => exact h
  | ask x g ih =>
    rcases hf x with ⟨y, e⟩ | ⟨z, m, e⟩ <;> rw [Prog.via, e]
    · exact (ih y (h.2.2 y)).mono (Nat.sub_le ..)
    · exact ⟨rfl, h.2.1, fun r => ih _ (h.2.2 _)⟩
namespace Terms
variable {X : Type} (T : Terms) {n : ℕ} (e : Point Node Node Draw ↪ X) (account : Fin n → Node) (M : (T.trees e n).Sim)
def carry (b : T.Marks e (n := n)) (L : Held n) : (z : T.Old e M) → Prog _ (T.SideV e M) (T.OldV e M z)
  | .inl x => .ask (.inl (.inl (.inl x))) .ret
  | .inr (.inl z) => .ask (.inl (.inl (.inr z))) .ret
  | .inr (.inr x) => if T.Timely e account b x then let z := (x.2.1, x.2.2.value, x.2.2.epoch)
      (T.paint (L x.1) z (T.start 0)).elim .ret fun u => .ask (.inr (x.1, z, u)) .ret else .ask (.inl (.inr x)) .ret
theorem under_carry {α} (l b L) (p : (T.trees e n).Reads M.V α) : (M.under l p).via (T.carry e account M b L) = T.under e account M l b L p := by
  unfold System.Sim.under under; rw [Common.via_via]
  congr 1; funext z
  rcases z with (x | z) | x
  · rfl
  · rfl
  · dsimp only; split_ifs with o k
    · erw [via_map, Common.via_call, carry, if_pos k]; dsimp only; cases T.paint _ _ _ <;> rfl
    · erw [via_map, Common.via_call, carry, if_neg k]; rfl
    · rfl
theorem sim_still {k} (h : M.Still (fun _ => unif Node) k) : (T.sim e account M).Still T k := fun x s hx => by
  rcases x with x | x
  swap; · cases hx
  obtain ⟨f, a, b⟩ := h (.inl x) (s.1.1, s.1.2.1) rfl
  refine ⟨f.via (T.carry e account M s.1.2.2 (T.below s.2.2.1 s.2.2.2)), plain_carried (fun z => ?_) a, ?_⟩
  · rcases z with x | z | x
    · exact .inr ⟨_, _, rfl⟩
    · exact .inr ⟨_, _, rfl⟩
    · rw [carry]; split_ifs
      · dsimp only; cases T.paint _ _ _
        exacts [.inl ⟨_, rfl⟩, .inr ⟨_, _, rfl⟩]
      · exact .inr ⟨_, _, rfl⟩
  · have := congrArg (fun p => (fun r => (r.1, (r.2.1, r.2.2, s.1.2.2), s.2)) <$> p.via (T.carry e account M s.1.2.2 (T.below s.2.2.1 s.2.2.2))) b
    simp only [System.Sim.game] at this
    erw [via_map, via_map, under_carry, map_twice, map_twice] at this
    exact (map_twice ..).trans this
end Terms
theorem secret : Secret := fun X T n e account A => ⟨fun _ _ _ => T.layer_plays e account, fun M hM =>
  ⟨fun _ => T.sim_still e account M, fun x ε hx hε h => by
    have r : (T.trees e n).real (rom X) ((T.layer e account).run A) = T.real e account A := congrArg (rom X).Pr (T.real_eq e account A)
    exact r ▸ close_add h (T.ideal_close e account M hM A) hx (add_nonneg (Env.pr_nonneg ..) hε)⟩⟩
theorem near {X : Type} (T : Terms) {n : ℕ} (e : Point Node Node Draw ↪ X) (account : Fin n → Node) (δ : ℝ)
    (hδ : n * 2 ^ T.h * T.shape.L / 2 ^ 256 ≤ δ) : (T.named e account).Still T 1 ∧ T.Near e account fun q d h => 2 * √(q * d * δ) + h * δ +
      (n * (2 ^ T.h * (T.shape.L + 2) + 1)) ^ 2 / 2 ^ 257 + n * T.slots * T.slip := by
  have c := Secrecy.chain X Draw e T.shape n false δ hδ
  have d0 : 0 ≤ δ := le_trans (by positivity) hδ
  have t : T.Total e (Secrecy.chainLayout e T.shape n false).sim := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
  refine ⟨T.sim_still e account _ c.still, fun A q d h u => ?_⟩
  have s := secret X T n e account A
  have := ((s.2 _ t).2 _ _ (by positivity) (by positivity) (c.ideal _ q d h (s.1 q d h u)).1).1
  exact this.trans_eq (by simp only [Terms.shape]; ring)
theorem hidden : Hidden := fun _ T _ e account => near T e account _ le_rfl
theorem page_row (T : Terms) (hs : T.slots = 2 ^ 20) (he : T.epoch ≤ 2 ^ 20) (hc : T.checks < 2 ^ 21) (hk : 2 ^ T.h * (T.shape.L + 2) + 1 ≤ 2 ^ 15)
    (hN : T.makes + 2 ^ T.h * (T.makes + T.m * (T.shape.L + T.h + 1)) ≤ 2 ^ 28) :
    T.slots * T.slip < 2 ^ (-193 : ℤ) ∧ T.checks < 2 ^ 21 ∧ (∀ (X : Type) (e : Point Node Node Draw ↪ X) A, T.errs e A ≤ 2 ^ (-200 : ℤ)) ∧
    ∀ (X : Type) (n : ℕ) (e : Point Node Node Draw ↪ X) (account : Fin n → Node), n ≤ 2 ^ 40 →
      T.Near e account fun q d h => 2 * √(q * d) / 2 ^ 64 + h / 2 ^ 128 + 2 ^ (-140 : ℤ) := by
  have he : (T.epoch : ℝ) ≤ 2 ^ 20 := by exact_mod_cast he
  have hk : (2 : ℝ) ^ T.h * (T.shape.L + 2) + 1 ≤ 2 ^ 15 := by exact_mod_cast hk
  have hN : (T.makes : ℝ) + 2 ^ T.h * (T.makes + T.m * (T.shape.L + T.h + 1)) ≤ 2 ^ 28 := by exact_mod_cast hN
  have sl : T.slots * T.slip ≤ 2 ^ 20 * (4 * 2 ^ 20 * (2 ^ 20 + 1) / 2 ^ 256) := by
    rw [hs, Terms.slip]; push_cast; gcongr; norm_num
  refine ⟨sl.trans_lt (by norm_num), hc, fun X e A => (noFalse X T e A).trans ?_, fun X n e account hn A q d h u => ?_⟩
  · calc _ ≤ ((2 : ℝ) ^ 28) ^ 2 / 2 ^ 256 := by gcongr
      _ = _ := by norm_num
  have hn : (n : ℝ) ≤ 2 ^ 40 := by exact_mod_cast hn
  have hL : (2 : ℝ) ^ T.h * T.shape.L ≤ 2 ^ 15 := by nlinarith [show (0 : ℝ) < 2 ^ T.h by positivity]
  refine ((near T e account (1 / 2 ^ 128) ?_).2 A q d h u).trans ?_
  · calc _ = n * (2 ^ T.h * T.shape.L) / (2 : ℝ) ^ 256 := by ring
      _ ≤ 2 ^ 40 * 2 ^ 15 / 2 ^ 256 := by gcongr
      _ ≤ _ := by norm_num
  · have a : ((n : ℝ) * (2 ^ T.h * (T.shape.L + 2) + 1)) ^ 2 / 2 ^ 257 ≤ (2 ^ 40 * 2 ^ 15) ^ 2 / 2 ^ 257 := by gcongr
    have b : n * T.slots * T.slip ≤ 2 ^ 40 * (2 ^ 20 * (4 * 2 ^ 20 * (2 ^ 20 + 1) / 2 ^ 256)) := by
      rw [mul_assoc]; exact mul_le_mul hn sl (mul_nonneg (Nat.cast_nonneg _) T.slip_nonneg) (by positivity)
    dsimp only
    rw [Real.sqrt_mul' _ (by positivity), show (1 / 2 ^ 128 : ℝ) = (1 / 2 ^ 64) ^ 2 by norm_num, Real.sqrt_sq (by positivity)]
    have c : (h : ℝ) * (1 / 2 ^ 64) ^ 2 = h / 2 ^ 128 := by ring
    have f : 2 * (√(q * d : ℝ) * (1 / 2 ^ 64)) = 2 * √(q * d : ℝ) / 2 ^ 64 := by ring
    have g : ((2 : ℝ) ^ 40 * 2 ^ 15) ^ 2 / 2 ^ 257 + 2 ^ 40 * (2 ^ 20 * (4 * 2 ^ 20 * (2 ^ 20 + 1) / 2 ^ 256)) ≤ 2 ^ (-140 : ℤ) := by
      rw [show (2 : ℝ) ^ 257 = 2 ^ 256 * 2 from pow_succ ..]; norm_num
    rw [c, f]; linarith
theorem page : Page := ⟨rfl, fun T hT => by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hT
  rcases hT with rfl | rfl | rfl | rfl <;> exact page_row _ rfl (by decide) (by decide) (by decide) (by decide)⟩
end Vrf.Hash.Lottery
