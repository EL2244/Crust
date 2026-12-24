import RefutingSat.Dense.Walks.Hiding
import RefutingSat.Dense.Walks.Circuits

/-! # Small circuits with coins draw the added equations and the walks -/

noncomputable section
namespace RefutingSat.Dense.Walks
open Complexity Cryptography

variable {X I : Type} [Bits X] [Fintype I] {n N d M Λ : ℕ} [NeZero n] {H : X → System (Fin n) I}

theorem drawn_given (h : Explicit N d H) : Drawn N d 3 fun Φ => given (H Φ) :=
  Sampled.coins _ fun a _ => (h.equation a).map fun e easy =>
    ⟨[fun _ => a, fun Φ => (e Φ).1, fun Φ => (e Φ).2.1], [fun Φ => (e Φ).2.2], by simp,
      by simpa using ⟨Easy.const a, easy.map (·.1), easy.map (·.2.1)⟩, by simpa using easy.map (·.2.2), by simp⟩

theorem sampled_added (h : Explicit N d H) (long : Λ ^ 30 * 3 ≤ N) (room : 2 * Fintype.card I + 1 < M) :
    Sampled (Drawn N (d + 9) M) fun Φ => added (H Φ) Λ := by
  have one : Drawn N (d + 9) M fun Φ => longEquation (H Φ) Λ := ((drawn_given h).upTo _).shorten h long (by omega)
  refine (Sampled.pi fun _ : Fin (Λ ^ 2) => one).bind fun U written =>
    .coins _ fun k _ => .coins _ fun p _ => .of_coins _ fun c => ?_
  refine Sampled.of_coins (unif _) (g := fun i Φ => Sum.elim (U Φ) (fun i => ([p i], c i)) i) ?_
  rintro (j | i)
  exacts [written j, .const ([p i], c i) (by simp; omega)]

/-- A small circuit with coins draws the walk for each variable. -/
theorem sampled_walk (h : Explicit N d H) {R : X → Law (Equation (Fin n))} (drawn : Drawn N d M R)
    (room : 2 * Fintype.card I < M) (long : 3 * (Λ ^ 10 + 1) < M) (large : 3 * M + M * (3 * M) ≤ N) (p : Fin n) :
    Sampled (Cheap N (d + 17)) fun Φ => walk (H Φ) Λ (R Φ) p := by
  have split : Drawn N (d + 9) M fun _ : X => splitter (V := Fin n) Λ :=
    have : Drawn N d 2 fun _ : X => letter (V := Fin n) := Sampled.of_coins _ fun a => .const _ (by simp)
    (this.lazy.upTo (Λ ^ 10)).mono
  have test : Drawn N (d + 9) M fun _ : X => linearityTest (V := Fin n) (Λ ^ 10 + 1) :=
    Sampled.coins _ fun q _ => .coins _ fun ζ _ => .of_coins _ fun ζ' => .const _ (by
      simp only [List.length_append, List.length_reverse]
      linarith [length_word q ζ, length_word q ζ', length_word q (ζ' + ζ)])
  have check : Drawn N (d + 9) M fun Φ => checks (H Φ) (R Φ) :=
    .mix (drawn_given h).mono (drawn.shorten h (by omega) room)
  have one : Drawn N (d + 9) (3 * M) fun Φ => move Λ (checks (H Φ) (R Φ)) := .mix test.mono (split.around check).mono
  have all : Drawn N (d + 9) (M * (3 * M)) fun Φ => moves (H Φ) Λ (R Φ) :=
    (one.lazy.upTo (Λ ^ 10)).mono le_rfl (Nat.mul_le_mul_right _ (by omega))
  refine Sampled.coins _ fun σ _ => ?_
  have first : Drawn N (d + 9) (3 * M) fun _ : X => opening Λ p σ := by
    unfold opening
    split_ifs
    exacts [.nothing, (split.around (L' := M) (Sampled.pure (.const ([p], 0) (by simp; omega)))).mono]
  exact ((first.add all).compress (explicit_mono h le_rfl (by omega)) large).map fun c cheap =>
    (IsProj.id.fst.prodMk (IsProj.id.snd.prodMk (IsProj.const σ))).comp_circ cheap

end RefutingSat.Dense.Walks
