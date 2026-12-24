import PRFDepth.Constructions.Tree
import PRFDepth.Constructions.Reductions
/-! # The construction of Goldreich, Goldwasser and Micali, without hashing -/
noncomputable section
namespace PRFDepth
open Complexity Cryptography Shared Filter

/-- The bit `i` of the input chooses the child at the level `i`. -/
def bitPath {n : ℕ} (x : Str n) (i : ℕ) : Fin 2 := ⟨(orZero x i).val, ZMod.val_lt _⟩

theorem bitPath_injective (n : ℕ) : Function.Injective fun x : Str n => nodeAt n (bitPath x) := fun _ _ same =>
  funext fun i => ZMod.val_injective 2 (by simpa [nodeAt, bitPath, orZero] using congrFun same i)

@[ptime] theorem ptime_bitPath {α : Type} {e : α → Tree} {n i : α → ℕ} {x : ∀ a, Str (n a)} (hx : PTime e x)
    (hi : PTime e i) : PTime e fun a => bitPath (x a) (i a) :=
  have bit : PTime e fun a => orZero (x a) (i a) := .orZero (.const 0) hx hi
  bit

/-- The key is the root of a binary tree of depth `n`, and the input chooses a leaf. -/
abbrev ggm : Construction fun k => 2 * k := .function fun n f key x => walk (f.at n) (bitPath x) 0 n key

theorem ggm_runsInPolyTime : ggm.RunsInPolyTime fun n => n := by
  refine Construction.runsInPolyTime_of_states (fun x => Str x.1) (fun x => x.2.1) (fun _ s => [⟨_, s⟩])
    (fun x s round => block _ (round.1.headD ⟨_, s⟩).2 (bitPath x.2.2 round.2)) (fun _ s => ⟨_, s⟩)
    (fun ⟨n, key, x⟩ f => congrArg (Sigma.mk n) ?correct) PTime.self.polyTime ?_ ?_ ?_ ?_ ?_
  case correct =>
    dsimp only
    rw [walk, ← List.range_eq_range']
    rfl
  all_goals dsimp only; ptime

theorem ggm_reduces (c : ℕ) : (ggm.prfGame (· ^ c)).ReducesWith enc c := by
  have hk := (ggm.prfGame (· ^ c)).inWorlds (advice := enc) (P := fun k => k) PTime.self
  have steps : Exploits (fun a : (ggm.prfGame (· ^ c)).World × ℕ => enc a.2)
      (fun a => (unif (Str (a.2 ^ c))).ex fun coins =>
        gap (law fun seed x => walk (a.1.oracle.at a.2) (bitPath x) 0 a.2 seed)
          (law fun (leaves : (Fin a.2 → Fin 2) → Str a.2) (x : Str a.2) => leaves (nodeAt a.2 (bitPath x)))
          fun F => interact (fun ys => a.1.adversary a.2 (coins, ys)) F (a.2 ^ c) []) (fun a => a.1) fun a => a.2 := by
    refine .ex (.tree _ _ (fun _ => le_rfl) ?_ ?_ ?_ ?_ ?_ (otime_adversary ?_ ?_) ?_) <;> ptime
  refine steps.reducesWith .zero (.of_forall fun n w => le_of_eq ?_)
  rw [add_zero, law_restrict (bitPath_injective n)]

/-- **GGM is a fully black-box pseudorandom function** with `n` calls, in both models. -/
theorem ggm_isPRF : ggm.Within (fun n => n) (fun _ => 1) (fun n => n) ∧ ggm.IsPRFFrom (pseudorandomness _) ∧
    ggm.RunsInPolyTime (fun n => n) ∧ ∀ c, (ggm.prfGame (· ^ c)).ReducesInPolyTime c :=
  ⟨fun n key x => inRounds_walk (bitPath x) 0 n key, fun c => (ggm_reduces c).reducesTo .size (by ptime),
    ggm_runsInPolyTime, fun c => (ggm_reduces c).inPolyTime (by dsimp only; ptime)⟩

end PRFDepth
