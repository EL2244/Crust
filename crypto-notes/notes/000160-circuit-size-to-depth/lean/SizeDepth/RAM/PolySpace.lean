import SizeDepth.Definitions
import SizeDepth.RAM.Savitch
import Shared.Complexity.Machines.Simulation

/-!
# Instructions that take polynomial space

One step of the paper's RAM may apply any map that is computable in polynomial space. Such a map has uniform formulas of
polynomial depth (Chandra, Kozen and Stockmeyer): apply Savitch's formula to the snapshots of the machine that computes
it. This is Step 2 in the proof of Theorem 10.3 (a).
-/

noncomputable section

namespace SizeDepth

open Complexity TuringMachine

/-- The snapshots of a run in space `s` follow from one another, although they keep only `o` bits of the output. -/
theorem iterate_snapshot {M : TuringMachine} {x : List Bool} {s : ℕ} (space : M.UsesSpace x s) (o t : ℕ) :
    (Snapshot.step x)^[t] ((M.run x 0).snapshot x.length s o) = (M.run x t).snapshot x.length s o := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have cut : ((M.run x t).snapshot x.length s o).config = { M.run x t with output := (M.run x t).output.take o } :=
      congrArg (fun c : M.Config => { c with output := (M.run x t).output.take o })
        (config_snapshot_run (fun u _ => space u) le_rfl)
    rw [Function.iterate_succ_apply', ih, Snapshot.step, cut, run_succ]
    obtain ⟨_ | q, _, _, _, _⟩ := M.run x t
    · simp [step, Config.snapshot, List.take_take]
    · simp [step, Config.snapshot, List.take_take, List.take_append]
      omega

/-- **Polynomial space has uniform formulas of polynomial depth.** -/
theorem InPolySpace.definable {α : Type} [Coded α] {β : α → Type} [∀ a, Coded (β a)] {f : ∀ a, β a} (h : InPolySpace f) :
    ∃ c : ℕ, ∀ {Ω ι : Type} [Coded ι] {e : Ω → Tree} (x : Ω → ι → Bool) {a : Ω → α} {b : ∀ ω, β (a ω)},
      PTime e a → PTime e b →
      Definable e (fun ω => f (a ω) = b ω) Empty x (fun ω => (codeLength (a ω) + codeLength (b ω)) ^ c) fun _ => 0 := by
  obtain ⟨M, k, h⟩ := h
  choose t out using fun a => (h a).1
  -- A snapshot keeps one more bit of the output than the claimed value has. Its size is polynomial.
  obtain ⟨c, short⟩ : ∃ c : ℕ, ∀ m n, 1 ≤ m → 1 ≤ n → ∀ p : M.Snapshot m ((m + 1) ^ k) (n + 1),
      codeLength p ≤ (m + n) ^ c := by
    obtain ⟨_, ⟨c, le⟩, bound⟩ := M.bounded_snapshot (e := (enc : ℕ × ℕ → Tree)) (n := fun p => p.1)
      (s := fun p => (p.1 + 1) ^ k) (o := fun p => p.2 + 1) (by ptime) (by ptime) (by ptime)
    refine ⟨3 * c, fun m n hm hn p => (codeLength_eq_size p).trans_le (((bound (m, n) p).trans (le _)).trans ?_)⟩
    have size : (enc (m, n)).size = (enc m).size + (enc n).size + 1 := rfl
    have : 2 ^ 2 * (m + n) ≤ (m + n) ^ 2 * (m + n) := by gcongr; omega
    rw [pow_mul, size, size_enc_nat, size_enc_nat, Nat.pow_succ _ 2]
    exact Nat.pow_le_pow_left (by omega) c
  refine ⟨c * 2, fun {Ω ι} _ {e} x {a b} ha hb => ?_⟩
  have hx := ha.encode
  have hy := hb.encode
  have hm := ha.codeLength
  have hn := hb.codeLength
  have hs : PTime e fun ω => (codeLength (a ω) + 1) ^ k := by ptime
  have run (ω) := iterate_snapshot (h (a ω)).2 (codeLength (b ω) + 1)
  have := Definable.iterate x (t := fun ω => t (a ω))
    (σ := fun ω => M.Snapshot (encode (a ω)).length ((codeLength (a ω) + 1) ^ k) (codeLength (b ω) + 1))
    (s := fun ω => (codeLength (a ω) + codeLength (b ω)) ^ c) (g := fun ω => Snapshot.step (encode (a ω)))
    (P := fun ω p => p.2.1 = encode (b ω)) (e := e) (by ptime) (by ptime)
    (fun ω => short _ _ (codeLength_pos _) (codeLength_pos _))
    ((M.pConfig_run hx (.const 0)).snapshot hx.length hs hn.succ)
    (ptime_snapshot_step hx.weaken hs.weaken hn.succ.weaken .var) (by ptime)
    fun ω => by rw [← Function.iterate_succ_apply' (Snapshot.step _), run, run, run_of_halted (out _).1 (Nat.le_succ _)]
  have value (ω) : (encode (f (a ω))).take (codeLength (b ω) + 1) = encode (b ω) ↔ f (a ω) = b ω := by
    refine ⟨fun eq => encode_injective ?_, fun eq => eq ▸ List.take_of_length_le (Nat.le_succ _)⟩
    have length := congrArg List.length eq
    rwa [List.take_of_length_le (by rw [List.length_take, codeLength] at length; rw [codeLength]; omega)] at eq
  simp only [run] at this
  simpa only [Config.snapshot, (out _).2, value, pow_mul] using this

end SizeDepth
