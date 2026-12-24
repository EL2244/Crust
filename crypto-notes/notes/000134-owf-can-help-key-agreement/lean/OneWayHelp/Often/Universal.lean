import OneWayHelp.Often.Simulator
import OneWayHelp.Often.Yao
import OneWayHelp.Machines.Primitives

/-!
# A universal one-way function

Levin's function, with Yao's amplification built in. An input of `k⁸` bits is cut into blocks of `k` bits. Each of
the first `k` programs is run, with each security parameter and each number of coins below `k`, on many of the blocks.
-/

noncomputable section
namespace OneWayHelp
open Complexity Cryptography

variable {Ω : Type} [Oracle Ω]

namespace Universal

/-! ## Blocks -/

/-- The first `K` blocks of `k` bits. -/
def blocks (K k : ℕ) {ℓ : ℕ} (v : Str ℓ) : Fin K → Str k := fun i b =>
  if h : b.val + k * i.val < ℓ then v ⟨b.val + k * i.val, h⟩ else 0

/-- Blocks written one after another, in a string of `ℓ` bits. -/
def concat (ℓ : ℕ) {K k : ℕ} (x : Fin K → Str k) : Str ℓ := fun p =>
  if h : p.val / k < K ∧ p.val % k < k then x ⟨p.val / k, h.1⟩ ⟨p.val % k, h.2⟩ else 0

theorem blocks_concat {K k : ℕ} (x : Fin K → Str k) : blocks K k (concat (K * k) x) = x := by
  funext i b
  have inside : b.val + k * i.val < K * k := (Nat.add_mul_lt_mul_of_lt_of_lt b.2 i.2).trans_eq (mul_comm ..)
  simp [blocks, concat, inside, Nat.add_mul_div_left _ _ b.pos, Nat.div_eq_of_lt b.2, Nat.mod_eq_of_lt b.2]

theorem concat_blocks {K k : ℕ} (v : Str (K * k)) : concat (K * k) (blocks K k v) = v := by
  funext p
  have pos : 0 < k := Nat.pos_of_mul_pos_left p.pos
  simp [blocks, concat, (Nat.div_lt_iff_lt_mul pos).2 p.2, Nat.mod_lt _ pos, Nat.mod_add_div]

/-- A function that works block by block. -/
def blockwise (ℓ : ℕ) {K k : ℕ} (f : Fin K → Str k → Str k) (v : Str ℓ) : Str ℓ :=
  concat ℓ fun i => f i (blocks K k v i)

/-- An inverter for strings, as an inverter for blocks. -/
def onBlocks {K k : ℕ} (A : Law (Str (K * k) → Str (K * k))) (y : Fin K → Str k) : Law (Fin K → Str k) :=
  A.map fun g => blocks K k (g (concat (K * k) y))

theorem invertsAll_onBlocks {K k : ℕ} (f : Fin K → Str k → Str k) (A : Law (Str (K * k) → Str (K * k))) :
    Yao.invertsAll f (onBlocks A) = A.ex (inverts (blockwise (K * k) f)) := by
  let split : Str (K * k) ≃ (Fin K → Str k) := ⟨blocks K k, concat _, concat_blocks, blocks_concat⟩
  rw [Yao.invertsAll, ← ex_unif_equiv split]
  refine Eq.trans (Law.ex_congr _ fun v => ?_) (Law.ex_comm ..)
  exact (Law.pr_map ..).trans (A.pr_congr fun g => funext_iff.symm.trans split.symm.injective.eq_iff.symm)

section
variable {α : Type} {e : α → Tree} {K k ℓ : α → ℕ}

@[polytime] theorem ptime_blocks {v : ∀ a, Str (ℓ a)} (hK : PTime e K) (hk : PTime e k) (hℓ : PTime e ℓ)
    (hv : PTime e v) : PTime e fun a => blocks (K a) (k a) (v a) := by unfold blocks; polytime

@[polytime] theorem ptime_concat {x : ∀ a, Fin (K a) → Str (k a)} (hK : PTime e K) (hk : PTime e k) (hℓ : PTime e ℓ)
    (hx : PTime e x) : PTime e fun a => concat (ℓ a) (x a) := by unfold concat; polytime

theorem offers_blockwise {Q A : Type} [Coded Q] [Coded A] {O : α → Q → A} {f : ∀ a, Fin (K a) → Str (k a) → Str (k a)}
    (hℓ : PTime e ℓ) (hK : PTime e K) (hk : PTime e k)
    (hf : OTime (ext (ext e fun a => Fin (K a)) fun p => Str (k p.1)) (fun p => f p.1.1 p.1.2 p.2) fun p => O p.1.1) :
    Offers e (fun a => blockwise (ℓ a) (f a)) O :=
  offers_function.2 (by unfold blockwise; oracletime)

end

/-! ## The function -/

/-- On the block number `i = w + k (n + k (r + k j))`, the program `w` is run with the parameter `n` and `r` coins. -/
def program (O : Ω) (k : ℕ) (i : Fin (k ^ 7)) (x : Str k) : Str k :=
  padCode k (Simulator.simulate (fun q => enc (ask O q)) (i.val % k) k
    (enc (i.val / k % k, (List.ofFn x).take (i.val / k / k % k))))

theorem oTime_program {α Q A : Type} [Coded Q] [Coded A] {e : α → Tree} {O' : α → Q → A} {O : α → Ω} {k : α → ℕ}
    (hΩ : ShortAnswers Ω fun r => r) (hO : Offers e O O') (hk : PTime e k) :
    OTime (ext (ext e fun a => Fin (k a ^ 7)) fun p => Str (k p.1)) (fun p => program (O p.1.1) (k p.1.1) p.1.2 p.2)
      fun p => O' p.1.1 := by
  have number : PTime (ext (ext e fun a => Fin (k a ^ 7)) fun p => Str (k p.1))
    fun p => p.1.2.val % k p.1.1 := by polytime
  have input : PTime (ext (ext e fun a => Fin (k a ^ 7)) fun p => Str (k p.1))
    fun p => (p.1.2.val / k p.1.1 % k p.1.1, (List.ofFn p.2).take (p.1.2.val / k p.1.1 / k p.1.1 % k p.1.1)) := by
      polytime
  exact (Simulator.oTime_simulate (e := ext (ext e fun a => Fin (k a ^ 7)) fun p => Str (k p.1))
    (O' := fun p => O' p.1.1) (O := fun p q => enc (ask (O p.1.1) q))
    (x := fun p => enc (p.1.2.val / k p.1.1 % k p.1.1, (List.ofFn p.2).take (p.1.2.val / k p.1.1 / k p.1.1 % k p.1.1)))
    hΩ.query ((hO.weaken fun a => Fin (k a ^ 7)).weaken fun p => Str (k p.1)) number hk.weaken.weaken input).apply
    (fun p out => padCode (k p.1.1) out) (ptime_padCode hk.weaken.weaken.weaken .var)

end Universal

/-- **The universal function.** -/
def universal (O : Ω) (ℓ : ℕ) : Str ℓ → Str ℓ := Universal.blockwise ℓ (Universal.program O (Nat.nthRoot 8 ℓ))

theorem universal_eq (O : Ω) (k : ℕ) : universal O (k ^ 7 * k) = Universal.blockwise _ (Universal.program O k) :=
  congrArg (fun j => Universal.blockwise (k ^ 7 * k) (Universal.program O j)) (Nat.nthRoot_pow (n := 8) (by decide) k)

theorem blackBox_universal (hΩ : ShortAnswers Ω fun r => r) : BlackBox (universal (Ω := Ω)) := by
  have length : PTime (fun p : Ω × ℕ => enc p.2) fun p => p.2 := PTree.self
  have root := length.nthRoot 8
  have programs := Universal.oTime_program hΩ (hΩ.offers (fun p : Ω × ℕ => enc p.2) Prod.fst) root
  have offers := Universal.offers_blockwise (O := fun p : Ω × ℕ => ask p.1)
    (f := fun p : Ω × ℕ => Universal.program p.1 (Nat.nthRoot 8 p.2)) length (root.powConst 7) root programs
  unfold universal
  exact hΩ.blackBox presentable_functions offers

end OneWayHelp
