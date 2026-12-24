import Foundations.PolyTime.Circuit.Threshold
import Foundations.PolyTime.Program.Fold

/-! Threshold gates in levels: at each level each vertex has a value, which is a threshold of the values
that its children have one level lower. The number of levels need not be constant. -/

noncomputable section

namespace Pke.Align

open Pke.Unif

universe u

/-- A threshold for each vertex, and the children read by a vertex placed above level `i`. -/
structure Levels (N : Type) (m : ℕ) : Type where
  θ : N → ℕ
  child : ℕ → N → Fin m → N

namespace Levels

section Values
variable {N : Type} {m : ℕ} (L : Levels N m)

/-- Given the values `T` at level `i`, the values `k` levels higher. -/
def climb (i : ℕ) (T : N → F2) : ℕ → N → F2
  | 0 => T
  | k + 1 => fun v => threshold 0 (L.θ v) fun j => climb i T k (L.child (i + k) v j)

/-- For a vertex at level `i + k`, its descendants at level `i`. -/
def below [DecidableEq N] (i : ℕ) : ℕ → N → Finset N
  | 0 => fun v => {v}
  | k + 1 => fun v => Finset.univ.biUnion fun j => below i k (L.child (i + k) v j)

theorem climb_add (i : ℕ) (T : N → F2) (k l : ℕ) : L.climb i T (k + l) = L.climb (i + k) (L.climb i T k) l := by
  induction l with
  | zero => rfl
  | succ l ih => rw [← Nat.add_assoc, climb, climb, ih, Nat.add_assoc]

variable [DecidableEq N]

theorem card_below_le (i k : ℕ) (v : N) : (L.below i k v).card ≤ m ^ k := by
  induction k generalizing v with
  | zero => simp [below]
  | succ k ih =>
    refine (Finset.card_biUnion_le_card_mul _ _ _ fun j _ => ih _).trans_eq ?_
    rw [Finset.card_univ, Fintype.card_fin, pow_succ']

theorem below_subset {i k l : ℕ} {v w : N} (h : w ∈ L.below (i + k) l v) : L.below i k w ⊆ L.below i (k + l) v := by
  induction l generalizing v with
  | zero => exact Finset.mem_singleton.1 h ▸ subset_rfl
  | succ l ih =>
    obtain ⟨j, -, hj⟩ := Finset.mem_biUnion.1 h
    exact fun u hu => Finset.mem_biUnion.2 ⟨j, Finset.mem_univ j, ih (Nat.add_assoc i k l ▸ hj) hu⟩

theorem climb_congr {i k : ℕ} {T T' : N → F2} {v : N} (h : ∀ w ∈ L.below i k v, T w = T' w) :
    L.climb i T k v = L.climb i T' k v := by
  induction k generalizing v with
  | zero => exact h v (Finset.mem_singleton_self v)
  | succ k ih =>
    exact congrArg (threshold 0 (L.θ v)) (funext fun j => ih fun w hw =>
      h w (Finset.mem_biUnion.2 ⟨j, Finset.mem_univ j, hw⟩))

end Values

variable {α : Type u} {e : α → Tree} {N X : α → Type} [∀ a, Coded (N a)] [∀ a, Fintype (N a)]
  [∀ a, Bits (X a)] [∀ a, Coded (Idx (X a))] {m : α → ℕ}

/-- The fan-in, the thresholds and the children are computed in polynomial time. -/
structure Computed (e : α → Tree) (L : ∀ a, Levels (N a) (m a)) : Prop where
  fanIn : PTime e m
  θ : PTime e fun a => (L a).θ
  child : PTime (ext e fun _ => ℕ) fun p => (L p.1).child p.2

namespace Computed

variable {L : ∀ a, Levels (N a) (m a)} (hL : Computed e L)
include hL

theorem pull {α' : Type u} {e' : α' → Tree} (φ : α' → α) (hφ : PTree e' fun a => e (φ a)) :
    Computed e' fun a => L (φ a) :=
  ⟨hL.fanIn.pull φ hφ, hL.θ.pull φ hφ, hL.child.pull _ (hφ.ext_map _)⟩

theorem climb {i k : α → ℕ} {T : ∀ a, N a → F2} (hi : PTime e i) (hT : PTime e T) (hk : PTime e k) :
    PTime e fun a => (L a).climb (i a) (T a) (k a) := by
  obtain ⟨hm, hθ, hchild⟩ := hL
  have hN := hθ.listed
  refine .recurrence (σ := fun a => (L a).climb (i a) (T a))
    (f := fun a l S v => threshold 0 ((L a).θ v) fun j => S ((L a).child (i a + l) v j)) (by ptime)
    (fun _ _ _ => rfl) hk hT ?_
  ptime

theorem below [∀ a, DecidableEq (N a)] {i k : α → ℕ} (hi : PTime e i) (hk : PTime e k) :
    PTime e fun a => (L a).below (i a) (k a) := by
  obtain ⟨hm, hθ, hchild⟩ := hL
  have hN := hθ.listed
  refine .recurrence (σ := fun a => (L a).below (i a))
    (f := fun a l S v => Finset.univ.biUnion fun j => S ((L a).child (i a + l) v j)) (by ptime)
    (fun _ _ _ => rfl) hk (show PTime e fun a (v : N a) => ({v} : Finset (N a)) by ptime) ?_
  ptime

variable {leaf : ∀ a, N a → X a → F2} (hX : Listed e fun a => Idx (X a))
  (hleaf : UAffine (ext e N) fun p => leaf p.1 p.2)
include hX hleaf

/-- Programs for all vertices, built one level at a time. -/
theorem uProg {d : α → ℕ} (hd : PTime e d) (bd : PBound e fun a => (m a + 2) ^ d a) :
    UProg (ext e N) (fun p x => (L p.1).climb 0 (leaf p.1 · x) (d p.1) p.2) fun p => ((m p.1 + 2) ^ d p.1) ^ 3 := by
  have hN := hL.θ.listed
  have code := Codable.ext (σ := fun _ => ULift.{u} ℕ) hN (Codable.prog (X := fun p : Σ a, N a => X p.1)
    (b := fun p => ((m p.1 + 2) ^ d p.1) ^ 3) (hX.pull _ ptree_ext) ((bd.pow 3).pull _ ptree_ext)
    (fun p i x => (L p.1).climb 0 (leaf p.1 · x) i.down p.2) fun p i => ((m p.1 + 2) ^ i.down) ^ 3)
  have power {a i} (hi : i ≤ d a) : ((m a + 2) ^ i) ^ 3 ≤ ((m a + 2) ^ d a) ^ 3 := by gcongr
  obtain ⟨s, hs, eq⟩ := code.iterate hd (Inv := fun _ i s => s = ⟨i⟩) (s₀ := fun _ => ⟨0⟩)
    ⟨hleaf.uProg, .const 1, fun _ => power (Nat.zero_le _)⟩ (fun _ => rfl) (by
      rintro α' e' φ i s hφ hi ⟨prog, size, -⟩ h
      obtain rfl : s = fun a => ⟨i a⟩ := funext fun a => (h a).2
      obtain ⟨hm, hθ, hchild⟩ := hL.pull φ hφ
      have hN := hθ.listed
      have hX := hX.pull φ hφ
      refine ⟨fun a => ⟨i a + 1⟩, ⟨?_, ?_, fun p => power (h p.1).1⟩, fun _ => rfl⟩
      · have gate := UProg.count (e := ext e' fun a => N (φ a)) (s := fun p => (Finset.univ : Finset (Fin (m (φ p.1)))))
          (b := fun p j x => (L (φ p.1)).climb 0 (leaf _ · x) (i p.1) ((L (φ p.1)).child (i p.1) p.2 j))
          (T := fun p => ((m (φ p.1) + 2) ^ i p.1) ^ 3) (φ := fun p n => if (L (φ p.1)).θ p.2 ≤ n then 1 else 0)
          (by ptime) (by ptime) (prog⟪fun q => ⟨q.1.1.1, (L (φ q.1.1.1)).child (i q.1.1.1) q.1.1.2 q.1.2⟩⟫) (by ptime)
        refine (gate.mono fun p => ?_).congr fun p x => by simp [Levels.climb, threshold]
        rw [Finset.card_univ, Fintype.card_fin, pow_succ _ (i p.1), mul_pow]
        exact count_size_le _ (Nat.one_le_pow _ _ (by positivity)) (Nat.add_le_add_left (by decide) _)
      · have := size.mulNat ((hm.weaken.addNat (.const 2)).powConst 3)
        exact this.congr fun p => by rw [pow_succ _ (i p.1), mul_pow])
  obtain rfl : s = fun a => ⟨d a⟩ := funext eq
  exact hs.1

end Computed

end Levels

end Pke.Align
