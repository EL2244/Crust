import Vrf.Vole.Endings.Main
import Vrf.Vole.Sound.Witness.Page
import Vrf.Vole.Hide.Main
/-! # No third hash: an instance, and what the premise guards -/
noncomputable section
namespace Vrf.Vole
open Classical Common Gadget Shape Fintype Nizk Vrf.Math
namespace Real
/-- 8 trees, 110 bits and commitments of 17 bytes, for 256 bits at degree 2. -/
@[reducible] def gate : LeanForm :=
  { G := Crt.even 8 110, Tail := Fin 128, Pad := Empty, Com := Bits (Fin 136), dm := 0, ln := 4, z := sizes (2 ^ 46 / 2) 64,
    co := .derived (), t := 1, Head := Fin 128, R := low (.inl 0), sa := .hashed }
abbrev gateOuter := Outer.fixed (S := gate.S) gate.R ((), fun _ _ => ())
theorem gate_page : gate.toForm.Page 110 := page (by decide) _ rfl rfl (card_bits 256).ge
/-- The relation has a true statement and a false one, and the proof is sound, complete and hiding. -/
theorem gate_holds : (gateOuter.hiding.rel (1 : Gf 128) 1 ∧ ∃ s, ¬ ∃ w, gateOuter.rel s w) ∧
    (gate.systemAt .two gateOuter).Sound Pt.law (fun q => let N : ℝ := q + nv gate.S gate.R; 1.03 * N / 2 ^ 128 + 7 * N ^ 2 / 2 ^ 256) ∧
    (gate.systemAt .two gateOuter).Complete Pt.law (fun _ => 1 / 2 ^ 1044) ∧
    (gate.systemAt .two gateOuter.hiding).Hides Pt.law fun q n => n / 2 ^ 1044 + 4 * (q + 2 * n * nv gate.S gate.R : ℝ) ^ 2 / 2 ^ 256 := by
  have fig {St W K : Type} {U : Outer (S := gate.S) gate.R St W K} := leanTwoFigures gate 110 _ _ _ U ⟨nofun⟩ rfl Crt.exact_8_110 (low_graded _)
    (card_bits 256) (by omega) (by omega) gate_page.bits rfl rfl rfl
  refine ⟨⟨⟨fun _ => ⟨fun k => ?_, fun _ _ => nofun⟩, fun y hy _ => ?_⟩, ?_⟩,
    (((leanTwoAt gate 110 ⟨nofun⟩ rfl gate_page (grinds _ _ (by norm_num) rfl rfl) (.inr room) (card_fin _) (low_graded _)
      (8, 110, 17) (by decide +kernel) ⟨rfl, card_bits _, by decide⟩).2 ⟨inferInstance, rfl, fun _ _ _ => rfl, fun _ _ _ _ _ => rfl⟩ fun _ _ _ _ h _ i => sub_eq_zero.1 (h (some i))) _).2,
    fig.1 (fun _ _ k _ hy => by obtain rfl := (PMF.mem_support_pure_iff ..).1 hy; exact k) (fixed_carries (S := gate.S) _),
    fig.2 _ _ () ((directCases _ _).2 _) rfl rfl room
      (by
      generalize h : @card gate.Com (_) = n
      rw [h.symm.trans (card_bits 136), ← pow_mul]; exact pow_le_pow_right₀ one_le_two (by decide))⟩
  · rcases k with _ | k
    · show algebraMap F2 (Gf 128) 1 - 1 = 0; simp
    · show algebraMap F2 (Gf 128) 1 ^ 2 - algebraMap F2 (Gf 128) 1 = 0; simp
  · obtain rfl := (PMF.mem_support_pure_iff ..).1 hy
    exact fun e => one_ne_zero (congrFun e 0)
  · obtain ⟨s, h⟩ := exists_false (W := Fin 128 ⊕ Fin 128) (.inl 0)
    refine ⟨s, fun ⟨w, k⟩ => h ⟨w, fun u => ⟨fun i => (k u).1 (some i), fun _ _ _ => ?_⟩⟩⟩
    have a : algebraMap F2 (Gf 128) (w (.inl 0)) - s = 0 := (k u).1 none
    show algebraMap F2 (Gf 128) (w (.inl 0)) ^ 9 - s = 0
    rw [← a]; rcases F2_cases (w (.inl 0)) with b | b <;> simp [b]
end Real

namespace Toy
abbrev F₄ := F 4 Long Long
abbrev system₂ := F₄.systemAt .two (Outer.fixed (S := F₄.S) R say)
/-- The statement fails only constraints of the degree check. -/
def deep : St := ⟨(0, 1), by simp⟩
def proof₂ (c : Ch) (hid : Fin 32 → Long) : Proof (F₄.opsAt .two) := ⟨(), 0, 0, seeds 0, hid, (), 0, (), nofun, 0, c, (0 : Fin 1)⟩
/-- The cheat commits to zero seeds and sends zeros. -/
def cheat₂ : Run (X 4 Long Long) R (St × Proof (F₄.opsAt .two)) := do
  let σ ← at' (X := X 4 Long Long) (.salt deep ())
  let t ← all fun x : Fin 32 × Idx 0 => Prod.fst <$> at' (R := R) (X := X 4 Long Long) (.leaf σ x.1 x.2 0)
  let h ← at' (X := X 4 Long Long) (.first none σ (fun i j => t (i, j), 0, 0) ())
  let h ← at' (X := X 4 Long Long) (.second h 0 0 ())
  let c ← at' (X := X 4 Long Long) (.delta h (0 : Fin 1))
  pure (deep, proof₂ c fun i => t (i, part (S := G) c i))
theorem accepted₂ (g : (u : Pt R (X 4 Long Long)) → u.Ans) (good : ∀ u, ¬ bad deep 0 u (g u)) :
    val g (system₂.verify (val g cheat₂).1 (val g cheat₂).2) = true := by
  let σ := g (.salt deep ())
  let f : (S 4 Long Long).First := (fun i j => (g (.leaf σ i j 0)).1, 0, 0)
  let h₂ := g (.second (g (.first none σ f ())) 0 0 ())
  let c := g (.delta h₂ (0 : Fin 1))
  let hid := fun i => (g (.leaf σ i (part (S := G) c i) 0)).1
  have hy : val g cheat₂ = (deep, proof₂ c hid) := by rw [cheat₂, val_bind, val_bind, val_all]; rfl
  let q : (S 4 Long Long).Tags := (Sum.elim (Sum.elim (0 : Fin 128 → K) (nofun : Empty → K)) (nofun : Empty → K), 0)
  have z : seeds 0 = 0 := by funext p k; simp [seeds]
  have e₁ : val g ((F₄.opsAt .two).recover σ (proof₂ c hid)) = some (f, q) := by
    refine Eq.trans (recover g σ c 0 hid) (congrArg some (Prod.ext (Prod.ext (funext fun i => funext fun j => ?_) rfl) (Prod.ext (funext fun k => ?_) rfl)))
    swap
    · rcases k with (k | k) | k
      exacts [rfl, k.elim, k.elim]
    dsimp only; split
    · next h => rw [h]
    · rw [z]; rfl
  have hΔ : G.lift c ≠ 0 := fun e => good (.delta h₂ (0 : Fin 1)) (iso.map_eq_zero_iff.1 e)
  have eβ : (F₄.opsAt .two).C.β g deep σ f q (proof₂ c hid).later = 0 := funext fun r => by
    have this (k) : homog 2 (R.quad deep () k) q.1 (G.lift c) = 0 := homog_nothing ..
    simp only [Chain.β, Rel.beta, Rel.lines, Fintype.sum_sum_type]
    simp [proof₂, q]
    exact Finset.sum_eq_zero fun k _ => mul_eq_zero_of_right _ (this k)
  rw [hy]
  refine (congrArg (val g) (if_pos trivial)).trans ?_
  show val g ((F₄.opsAt .two).verify deep (proof₂ c hid)) = true
  unfold Ops.verify
  rw [val_bind, val_bind]
  erw [e₁]
  refine ((replays _ _ _ _ _ _ (F₄.opsAt .two).C g deep σ f q _).2).2 ⟨good (.delta h₂ (0 : Fin 1)), ?_⟩
  rw [show (F₄.opsAt .two).C.h₃ g deep σ f q (proof₂ c hid).later = h₂ from
    congrArg (fun b => g (.second (g (.first none σ f ())) 0 b ())) eβ]
  show val g (lastCall (X := X 4 Long Long) h₂ (0 : Fin 1)) = some c
  rw [lastCall, val_bind, if_pos (show _ < 1 from Fin.is_lt _)]
  rfl
/-- **No third hash, with constraints in the degree check.** They go unseen, and 68 calls win. -/
theorem noThird : Brief cheat₂ 68 ∧ 1 - 1 / 2 ^ 20 ≤ system₂.sound (rom .closed Pt.law) (own cheat₂) := by
  have b : Brief cheat₂ 68 := (brief_at _).bind_le (fun _ => (Brief.all fun _ => (brief_at _).map _).bind fun _ =>
    (brief_at _).bind fun _ => (brief_at _).bind fun _ => (brief_at _).bind fun _ => .pure _ 0) (by simp [ZMod.card])
  have v (s π) : Brief (system₂.verify s π) 272 := by
    have h : Brief ((F₄.opsAt .two).verify s π) 272 := ((F₄.smallAt .two).verify s π).mono (by simp [Shape.width, plain])
    exact .ite h (.pure _ _)
  have n (s) : ¬ ∃ w, (Outer.fixed (S := F₄.S) R say).rel s w := all_false s
  refine ⟨b, le_trans (by norm_num) (beats system₂ .closed Pt.law _ (ε := 1 / 2 ^ 32) b v (bad deep 0) (by positivity) (by norm_num)
    (fun u => ?_) fun g good => ⟨accepted₂ g good, n _⟩)⟩
  cases u
  case one h => simp [bad, ind, show ∀ M, Cancels (ln := 4) (Salt := Long) (Com := Long) deep 0 M from fun _ _ _ => by
    rw [show deep.1.1 = 0 from rfl]; simp]
  case delta h i =>
    refine (mean_delta h i).trans_le ?_
    rw [card_Ch', one_div, ENNReal.ofReal_inv_of_pos (by positivity)]
    simp [ENNReal.ofReal_pow]; norm_num
  all_goals simp [bad, ind]
end Toy
end Vrf.Vole
