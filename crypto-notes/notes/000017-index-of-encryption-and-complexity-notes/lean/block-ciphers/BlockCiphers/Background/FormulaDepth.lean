import BlockCiphers.Definitions.Encryption
import BlockCiphers.Definitions.Scheme

/-! The depth of a Boolean function, and how it behaves under composition and sums. -/

set_option synthInstance.maxSize 4096
namespace BlockCiphers
open ThreeXors
variable {ι κ : Type} {d e : Nat}

/-- A formula of depth at most d computes f. -/
def HasDepth (f : Bits ι → Fin 2) (d : Nat) : Prop := ∃ φ : Formula ι, φ.depth ≤ d ∧ ∀ x, f x = φ.val x
theorem HasDepth.mono {f : Bits ι → Fin 2} (h : HasDepth f d) (le : d ≤ e) : HasDepth f e := let ⟨φ, a, b⟩ := h; ⟨φ, Nat.le_trans a le, b⟩
theorem HasDepth.congr {f g : Bits ι → Fin 2} (h : HasDepth f d) (q : ∀ x, g x = f x) : HasDepth g d := let ⟨φ, a, b⟩ := h; ⟨φ, a, fun x => (q x).trans (b x)⟩
theorem HasDepth.var (i : ι) : HasDepth (fun x => x i) d := ⟨.var i, Nat.zero_le _, fun _ => rfl⟩
theorem HasDepth.const (v : Fin 2) : HasDepth (fun _ : Bits ι => v) d := ⟨.const v, Nat.zero_le _, fun _ => rfl⟩
theorem HasDepth.op (op : Fin 2 → Fin 2 → Fin 2) {f g : Bits ι → Fin 2} (h : HasDepth f d) (h' : HasDepth g d) : HasDepth (fun x => op (f x) (g x)) (d + 1) :=
  let ⟨φ, a, b⟩ := h
  let ⟨ψ, a', b'⟩ := h'
  ⟨.gate op φ ψ, Nat.succ_le_succ (Nat.max_le.2 ⟨a, a'⟩), fun x => by show op (f x) (g x) = op (φ.val x) (ψ.val x); rw [b, b']⟩
theorem ds_subst {f : Bits ι → Bits κ} (hf : ∀ k, HasDepth (fun x => f x k) e) : ∀ φ : Formula κ, HasDepth (fun x => φ.val (f x)) (e + φ.depth)
  | .var i => hf i
  | .const v => .const v
  | .gate op l r => HasDepth.op op ((ds_subst hf l).mono (Nat.add_le_add_left (Nat.le_max_left _ _) _))
      ((ds_subst hf r).mono (Nat.add_le_add_left (Nat.le_max_right _ _) _))
theorem HasDepth.comp {g : Bits κ → Fin 2} {f : Bits ι → Bits κ} (hg : HasDepth g d) (hf : ∀ k, HasDepth (fun x => f x k) e) : HasDepth (fun x => g (f x)) (e + d) :=
  let ⟨φ, a, b⟩ := hg
  ((ds_subst hf φ).mono (Nat.add_le_add_left a _)).congr fun _ => b _

theorem ds_nil (g : Fin 0 → Fin 2) : sum 0 g = 0 := Fin.foldl_zero ..
theorem ds_succ {n : Nat} (g : Fin (n + 1) → Fin 2) : sum (n + 1) g = sum n (fun j => g j.castSucc) + g (Fin.last n) := Fin.foldl_succ_last ..
theorem ds_zero : ∀ n, sum n (fun _ => 0) = 0
  | 0 => ds_nil _
  | n + 1 => by rw [ds_succ, ds_zero n]; rfl
theorem ds_split (a : Nat) : ∀ (b : Nat) (g : Fin (a + b) → Fin 2), sum (a + b) g = sum a (fun j => g (j.castAdd b)) + sum b fun j => g (j.natAdd a)
  | 0, g => by rw [ds_nil]; exact (by decide : ∀ y : Fin 2, y = y + 0) _
  | b + 1, g => by
    refine (ds_succ (n := a + b) g).trans ?_
    rw [ds_split a b, ds_succ]
    exact (by decide : ∀ x y z : Fin 2, x + y + z = x + (y + z)) _ _ _
theorem ds_add : ∀ (n : Nat) (f g : Fin n → Fin 2), sum n (fun j => f j + g j) = sum n f + sum n g
  | 0, f, g => by rw [ds_nil, ds_nil, ds_nil]; rfl
  | n + 1, f, g => by
    rw [ds_succ, ds_succ, ds_succ, ds_add n]
    exact (by decide : ∀ x y z w : Fin 2, x + y + (z + w) = x + z + (y + w)) _ _ _ _

theorem HasDepth.sum : ∀ (k : Nat) {n : Nat} {g : Bits ι → Fin n → Fin 2}, n ≤ 2 ^ k → (∀ j, HasDepth (fun x => g x j) d) → HasDepth (fun x => sum n (g x)) (d + k)
  | _, 0, _, _, _ => (HasDepth.const 0).congr fun _ => ds_nil _
  | 0, 1, g, _, h => (h (Fin.last 0)).congr fun x => by rw [ds_succ, ds_nil]; exact (by decide : ∀ y : Fin 2, 0 + y = y) _
  | 0, _ + 2, _, l, _ => absurd l (by omega)
  | k + 1, n + 1, g, l, h => by
    obtain ⟨a, b, q, ha, hb⟩ : ∃ a b, n + 1 = a + b ∧ a ≤ 2 ^ k ∧ b ≤ 2 ^ k := ⟨(n + 1) / 2, (n + 2) / 2, by omega, by omega, by omega⟩
    clear l
    generalize n + 1 = N at *
    subst q
    exact (HasDepth.op (· + ·) (HasDepth.sum k (g := fun x j => g x (j.castAdd b)) ha fun _ => h _)
      (HasDepth.sum k (g := fun x j => g x (j.natAdd a)) hb fun _ => h _)).congr fun x => ds_split a b _

theorem ds_snoc {b : Nat} (x : Bits (Fin (b + 1))) : snoc (fun j : Fin b => x j.castSucc) (x (Fin.last b)) = x := funext fun i => by
  unfold snoc
  split
  · rfl
  · exact congrArg x (Fin.ext (by have := i.2; show b = i.val; omega))
theorem ds_mux (F : Fin 2 → Fin 2) : ∀ v : Fin 2, F v = v * F 1 + (v + 1) * F 0
  | 0 => (by decide : ∀ y z : Fin 2, z = 0 * y + (0 + 1) * z) _ _
  | 1 => (by decide : ∀ y z : Fin 2, y = 1 * y + (1 + 1) * z) _ _
theorem HasDepth.any : ∀ {b : Nat} (f : Bits (Fin b) → Fin 2), HasDepth f (2 * b)
  | 0, f => (HasDepth.const (f nofun)).congr fun x => congrArg f (funext nofun)
  | b + 1, f => by
    have k (v : Fin 2) : HasDepth (fun x : Bits (Fin (b + 1)) => f (snoc (fun j : Fin b => x j.castSucc) v)) (0 + 2 * b) :=
      (HasDepth.any fun u => f (snoc u v)).comp (f := fun x j => x j.castSucc) fun _ => .var _
    refine ((HasDepth.op (· + ·) (HasDepth.op (· * ·) (.var (Fin.last b)) (k 1)) (HasDepth.op (fun v y => (v + 1) * y) (.var (Fin.last b)) (k 0))).mono
      (by omega)).congr fun x => ?_
    exact (congrArg f (ds_snoc x).symm).trans (ds_mux (fun v => f (snoc (fun j : Fin b => x j.castSucc) v)) _)

theorem ds_lg {n k : Nat} (h : n ≤ 2 ^ k) : n.log2 ≤ k := by
  by_cases z : n = 0
  · subst z; simp
  · exact Nat.le_of_lt_succ ((Nat.log2_lt z).2 (by rw [Nat.pow_succ]; omega))
theorem ds_pw (n q : Nat) : n ^ q ≤ 2 ^ ((n.log2 + 1) * q) := by
  rw [Nat.pow_mul]; exact Nat.pow_le_pow_left (Nat.le_of_lt Nat.lt_log2_self) q

end BlockCiphers
