import Vrf.Symmetric.Proof.BytesPlaces
import Vrf.Symmetric.Statement.AsconClaims
import Vrf.Vole.Gadget.Main
/-! # The commitments in lanes, and the parameter sets -/
noncomputable section
namespace Vrf.Symmetric.Coded
open Classical Common Vole AsconVrf
open Vrf.Math (bit Gf)
variable (s : Size) (In : Type)

theorem length_flatMap_const {α β : Type} {l : List α} {f : α → List β} {n : ℕ} (h : ∀ a ∈ l, (f a).length = n) :
    (l.flatMap f).length = l.length * n := by
  rw [List.length_flatMap, List.map_congr_left h, List.map_const', List.sum_replicate, smul_eq_mul]
theorem flatMap_inj {α β : Type} {l : List α} {f g : α → List β} (h : ∀ a ∈ l, (f a).length = (g a).length)
    (e : l.flatMap f = l.flatMap g) : ∀ a ∈ l, f a = g a := by
  induction l with
  | nil => simp
  | cons a l ih =>
    obtain ⟨x, y⟩ := List.append_inj (show f a ++ l.flatMap f = g a ++ l.flatMap g by simpa using e) (h a (by simp))
    exact List.forall_mem_cons.2 ⟨x, ih (fun a m => h a (by simp [m])) y⟩
/-- The commitments of a batch of 64 leaves. -/
def batch (c : ℕ) (com : ℕ → Bytes) : Bytes := ((List.range 64).flatMap fun k => (com k).take 16) ++
  (List.range (c - 16)).flatMap fun e => (List.range 64).map fun k => (com k).getD (16 + e) 0
theorem coms_eq (f) : s.coms f = (List.finRange s.τ).flatMap fun i => (List.range (2 ^ (s.G.n i + 1) / 64)).flatMap fun B =>
    batch s.c fun k => str (f i (Size.leaf _ (64 * B + k))) := rfl
section
variable {c : ℕ} {com com' : ℕ → Bytes} (l : 16 ≤ c) (h : ∀ k, (com k).length = c) (h' : ∀ k, (com' k).length = c)
include l h
theorem length_batch : (batch c com).length = 64 * c := by
  rw [batch, List.length_append, length_flatMap_const (n := 16) (by simp [h, l]), length_flatMap_const (n := 64) (by simp)]
  simp only [List.length_range]; omega
include h' in
theorem batch_inj (e : batch c com = batch c com') {k} (m : k < 64) : com k = com' k := by
  obtain ⟨a, b⟩ := List.append_inj e (by
    rw [length_flatMap_const (n := 16) (by simp [h, l]), length_flatMap_const (n := 16) (by simp [h', l])])
  have a := flatMap_inj (by simp [h, h']) a k (List.mem_range.2 m)
  have b := fun e he => List.map_inj_left.1 (flatMap_inj (by simp) b e he) k (List.mem_range.2 m)
  refine List.ext_getElem (by rw [h, h']) fun i x y => ?_
  by_cases z : i < 16
  · simpa [z, x, y] using congrArg (·[i]?) a
  · have := b (i - 16) (List.mem_range.2 (by rw [h] at x; omega))
    rwa [show 16 + (i - 16) = i by omega, List.getD_eq_getElem _ _ x, List.getD_eq_getElem _ _ y] at this
end
theorem length_com (v : Bits (Fin (8 * s.c))) : (str v).length = s.c := by rw [length_str]; omega
theorem dvd_leaves (i) : 64 ∣ 2 ^ (s.G.n i + 1) :=
  pow_dvd_pow 2 (show 6 ≤ _ by have := ((s.bounds Unit).2.2.2.2.2.2.2 i).1; omega)
theorem le_c : 16 ≤ s.c := by cases s <;> decide
theorem length_tree (f : s.G.Leaves (Bits (Fin (8 * s.c)))) (i) : ((List.range (2 ^ (s.G.n i + 1) / 64)).flatMap fun B =>
    batch s.c fun k => str (f i (Size.leaf _ (64 * B + k)))).length = s.c * 2 ^ (s.G.n i + 1) := by
  rw [length_flatMap_const fun _ _ => length_batch (le_c s) fun _ => length_com s _, List.length_range, ← mul_assoc,
    Nat.div_mul_cancel (dvd_leaves s i), mul_comm]
theorem length_coms (f) : (s.coms f).length = s.c * ∑ i, 2 ^ (s.G.n i + 1) := by
  rw [coms_eq, List.length_flatMap, Finset.mul_sum, Fin.sum_univ_def]
  simp only [length_tree]
theorem dvd_coms (f) : 64 ∣ (s.coms f).length := by
  rw [length_coms]; exact (Finset.dvd_sum fun i _ => dvd_leaves s i).mul_left _
theorem coms_injective : Function.Injective s.coms := fun f g e => funext fun i => funext fun x => by
  obtain ⟨j, l, rfl⟩ := leaf_onto x
  have a := flatMap_inj (fun i _ => by rw [length_tree, length_tree]) ((coms_eq s f).symm.trans (e.trans (coms_eq s g))) i
    (List.mem_finRange i)
  have b := flatMap_inj (fun _ _ => by
    rw [length_batch (le_c s) fun _ => length_com s _, length_batch (le_c s) fun _ => length_com s _]) a (j / 64)
    (List.mem_range.2 (Nat.div_lt_div_of_lt_of_dvd (dvd_leaves s i) l))
  have := batch_inj (le_c s) (fun _ => length_com s _) (fun _ => length_com s _) b (Nat.mod_lt j (by omega))
  rw [Nat.div_add_mod] at this
  exact str_injective this
theorem length_lane (x : Bytes) (r) : (lane x r).length = x.length / 64 * 8 := by
  rw [lane, length_flatMap_const (n := 8) fun q m => by have := List.mem_range.1 m; simp; omega, List.length_range]
theorem lane_inj {x y : Bytes} (l : x.length = y.length) (d : 64 ∣ x.length) (e : ∀ r, lane x r = lane y r) : x = y := by
  refine List.ext_getElem l fun i a b => ?_
  have := e ⟨i % 64 / 8, by omega⟩
  rw [lane, lane, ← l] at this
  have := congrArg (·[i % 8]?) (flatMap_inj (by simp [l]) this (i / 64) (List.mem_range.2 (by omega)))
  simpa [show i % 8 < 8 by omega, show 64 * (i / 64) + 8 * (i % 64 / 8) + i % 8 = i by omega, a, b] using this
theorem ofFn_lane (f r) : List.ofFn ((setting s).lane f r) = lane (s.coms f) r := by
  have : (lane (s.coms f) r).length = s.lane := by
    have := dvd_coms s f
    rw [length_lane, Size.lane, ← length_coms s f]; omega
  refine List.ext_getElem (by rw [this]; exact List.length_ofFn) fun i a b => ?_
  rw [List.getElem_ofFn]; exact List.getD_eq_getElem _ _ b
theorem setting_crate : (setting s).Crate :=
  ⟨(s.τ, s.b, 8 * s.c), by cases s <;> decide, rfl, rfl, rfl⟩
theorem params_ok : (P s In).Ok := by
  obtain ⟨-, a, -, -, -, c, -, d⟩ := s.bounds In
  exact ⟨a.trans (by decide), fun i => (d i).2.1.trans_lt (by decide), fun _ => trivial, show 8 + 4 ≤ 128 by decide,
    show 8 * s.c ≤ 256 by omega, index_injective, fun e => (index_lt s e).trans (by decide), Fin.castLE_injective (Nat.sub_le ..),
    fun f g e => coms_injective s (lane_inj (by rw [length_coms, length_coms]) (dvd_coms s f) fun r => by
      rw [← ofFn_lane, ← ofFn_lane]; exact congrArg _ (congrFun e r)),
    show 4 * (128 + 712 + 8 + 4 + 904) + 1280 ≤ 2 ^ 20 by decide⟩
theorem setting_wired : (setting s).Wired := let h := params_ok s Unit; ⟨h.eno, h.few, h.sno, h.lane⟩
theorem size_exact : s.G.Exact := (Crt.exact_sets (s.τ, s.b) (by cases s <;> decide)).1
end Vrf.Symmetric.Coded
