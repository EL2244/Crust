import Spec.Portable
import Witness.CodeFormats

/-! # The portable build: true and false cases -/
namespace HashToGroup.Code.Cases
open Standards Isa

/-- Routine number i answers i − k. -/
abbrev numbered (k : ℕ) : Calls := ⟨fun i _ => [.ofNat 64 (i - k)], fun _ _ => True⟩

instance (priority := high) {a b : List W} : Decidable ((fun _ : List W => a) = fun _ => b) :=
  decidable_of_iff (a = b) ⟨fun h => h ▸ rfl, (congrFun · [])⟩
instance {i j ids} : Decidable (Takes toy (numbered i) (numbered j) ids) := by unfold Takes Build.lib; infer_instance

theorem takes : Sorts (Takes toy (numbered 0) (numbered 3) ·) [[("fe_sqr", 4), ("fe_add", 5)], []]
    [[("fe_sqr", 4), ("fe_add", 4)], [("fe_sqr", 1)]] := by decide +kernel

/-- A call with two words and one result, against functions with these and other numbers, an open one and none. -/
theorem fits : Sorts (fun (f, j) => { toy with code := [some ⟨2, [.op .add (.n 0) (.n 1) (.n 0), .app 1 [.n 0, .n 2] 1], [.n 3]⟩] }.fits f
      [some ⟨2, [], [.n 0]⟩, some ⟨3, [], [.n 0]⟩, some ⟨2, [], [.n 0, .n 1]⟩, none] j)
    [("fastp1_fe_sqr_toy", 0), ("fastp1_fe_mul_toy", 1)]
    [("fastp1_fe_sqr_toy", 1), ("fastp1_fe_sqr_toy", 2), ("fastp1_fe_sqr_toy", 3), ("fastp1_fe_mul_toy", 4)] := by decide +kernel

/-- Each part of `Fit` can fail alone. -/
theorem fit_refuses : ¬Fit B384 R384 Field.code [("fe_mul", Field.code.fastp384_fe_sqr_portable.id)] [] ∧
    ¬Fit B384 R384 Field.code [] [("fe_mul", Field.code.fastp384_fe_sqr_portable.id)] ∧
    ¬Fit B384 R521 Field.code [] [] := by
  unfold Fit; decide +kernel

/-- A text with k runs, which call `f` under its two names with b and r words. -/
def calling (suffix : String) (b r k : ℕ) : Build :=
  { toy with
    suffix, names := ["fastp1_f_b", "fastp1_f_r"] ++ runs.map ("p1_" ++ ·)
    code := [none, none] ++ .replicate k (some ⟨1, [.app 0 (.replicate b (.n 0)) 1, .app 1 (.replicate r (.n 0)) 1], [.n 1]⟩) }
def fitting (k : ℕ) := Fit (calling "b" 1 2 5) (calling "r" 2 1 k) [some ⟨1, [], [.n 0]⟩, some ⟨2, [], [.n 0]⟩]

/-- Each part reads its own text under its own names, and one entry that does not fit is enough. -/
theorem fit_parts : fitting 5 [("f", 0)] [("f", 0)] ∧ ¬fitting 5 [("f", 0), ("f", 1)] [("f", 0)] ∧
    ¬fitting 5 [("f", 0)] [("f", 0), ("f", 1)] ∧ ¬fitting 4 [("f", 0)] [("f", 0)] := by
  unfold fitting Fit; decide +kernel

def symbols (a b c : List W) : Calls :=
  routines [("p1_is_square", fun _ => a), ("p1_is_square2", fun _ => b), ("p1_invert_is_square", fun _ => c)]
def quarter : List W := [0x40000000, 0xbfffffffc0000000, ones, ones, ones, 0x3fffffffffffffff]

/-- On 4, a square, and p − 1, which is none. -/
theorem models : Sorts (fun (a, b, c) =>
      Clause fun h : Models { toy with n := 6 } (symbols a b c) Symbol.P384 => h ([4, 0, 0, 0, 0, 0] ++ last384))
    [([ones], [ones, 0], quarter ++ [ones])]
    [([0], [ones, 0], quarter ++ [ones]), ([ones], [0, ones], quarter ++ [ones]), ([ones], [ones, 0], quarter ++ [0])] := by
  decide +kernel

theorem models_refuses : ¬Models { toy with n := 6 } (symbols [ones] [ones, 0] (quarter ++ [ones])) Symbol.P384 :=
  fun h => absurd (h last384).1 (by decide +kernel)

/-- The three calls, written out at one input. -/
theorem returned (F : Calls) (h : Returned B384 F) : let x : List W := [2, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 4]
    Symbol.Returns (Symbol.one "p384_is_square" 6) [2, 0, 0, 0, 0, 0] (B384.own F "is_square" x) ∧
    Symbol.Returns (Symbol.two "p384_is_square2" 6) [2, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0] (B384.own F "is_square2" x) ∧
    Symbol.Returns (Symbol.inverse "p384_invert_is_square" 6) [2, 0, 0, 0, 0, 0] (B384.own F "invert_is_square" x) := by
  intro x
  obtain ⟨a, b, c⟩ := h x
  refine ⟨?_, ?_, ?_⟩ <;> [convert a using 2; convert b using 2; convert c using 2] <;> decide +kernel

end HashToGroup.Code.Cases
