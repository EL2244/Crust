import KRW.Outer.Lift
import KRW.Certificates.Certifiable

/-!
# The lift of a tower (Lemma 13.3, Step 1)

The lift of a tower is computed layer by layer, so its depth is `h` times that of a layer. But its value can be certified in the
depth of a single layer, since all intermediate values can be guessed. (The paper says this by giving a small circuit.)
-/

noncomputable section

namespace KRW

open Complexity Measure

variable {α K : Type} [Bits α] [Fintype K] [DecidableEq K] {M : Measure} {k h n : ℕ} {b d w : ℝ}

/-- One layer is a sum of at most `2ᵏ` products of `k` matrices. -/
theorem computes_lift (hK : lg (Fintype.card K) ≤ b) (f : BoolFn (Fin k)) :
    M.Computes ((lg k + 1) * (2 * b + 3) + 2 * k + 2) (lift (A := Matrix K K F2) f) := by
  have product (a : Fin k → Bool) := Computes.matProd (M := M) (A := fun i (C : Fin k → Bool → Matrix K K F2) => C i (a i))
    le_rfl hK le_rfl fun i => .proj ((IsProj.apply (a i)).comp (.apply i))
  have sum (β : Bool) := Computes.sum (s := {a | f a = β}) (b := k) (product default).nonneg
    (lg_le_natCast_iff.2 ((Finset.card_le_univ _).trans (by simp))) fun a _ => product a
  rw [zero_add] at sum
  exact .pi (sum true).nonneg sum

theorem IsTower.computes_lift {f : BoolFn (Fin n)} (tower : IsTower k h f)
    (one : ∀ f : BoolFn (Fin k), M.Computes w (lift (A := Matrix K K F2) f)) :
    M.Computes (h * w) (lift (A := Matrix K K F2) f) := by
  induction tower with
  | id => exact ((Computes.proj (IsProj.apply 0)).mono (by simp)).congr fun C => (lift_id C).symm
  | layer f => simpa using one f
  | @stack _ _ m n f g _ _ hf hg =>
    have inner : M.Computes _ fun (C : Fin (m * n) → Bool → Matrix K K F2) i => lift g fun j => C (finProdFinEquiv (i, j)) :=
      .pi hg.nonneg fun i => hg.comp_proj _ (.pi fun _ => .apply _)
    exact ((hf.comp inner).mono (by push_cast; linarith)).congr fun C => (lift_stack f g C).symm

/-- If the inputs of a lifted tower can be certified, then so can its output. -/
theorem IsTower.certifiable_lift {f : BoolFn (Fin n)} (tower : IsTower k h f)
    (one : ∀ f : BoolFn (Fin k), depth.Decides w fun x : _ × (Bool → Matrix K K F2) => lift f x.1 = x.2) (hd : w ≤ d)
    (C : α → Fin n → Bool → Matrix K K F2) (hC : ∀ i, Certifiable d fun x : α × _ => C x.1 i = x.2) :
    Certifiable (d + h * (lg k + 2)) fun x : α × _ => lift f (C x.1) = x.2 := by
  have lgk := lg_nonneg k
  induction tower generalizing d with
  | id => simpa [lift_id] using hC 0
  | layer f =>
    let X := (α × (Bool → Matrix K K F2)) × (Fin k → Bool → Matrix K K F2)
    have x := IsProj.id (α := X)
    have inputs := Certifiable.all (b := lg k) ((one f).nonneg.trans hd) (by simp) fun i =>
      (hC i).comp_proj _ (x.fst.fst.prodMk ((IsProj.apply i).comp x.snd))
    have output := ((one f).comp_proj _ (x.snd.prodMk x.fst.snd)).certifiable
    exact ((inputs.and (output.mono (by linarith))).guess.mono (by push_cast; linarith)).congr fun x =>
      ⟨fun ⟨_, e, out⟩ => (congrArg (lift f) (funext e)).trans out, fun out => ⟨C x.1, fun _ => rfl, out⟩⟩
  | @stack _ h' m n f g _ _ hf hg =>
    have inner (i : Fin m) := hg hd (fun x j => C x (finProdFinEquiv (i, j))) fun _ => hC _
    have outer :=
      hf (hd.trans (le_add_of_nonneg_right (by positivity))) (fun x i => lift g fun j => C x (finProdFinEquiv (i, j))) inner
    exact (outer.mono (by push_cast; linarith)).congr fun x => by rw [lift_stack]

end KRW
