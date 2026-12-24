import Ledger.HybridChain
import Ledger.FixedHashGame
/-! The last game: guesses, ties, preimages -/
namespace KeyedHops
open Hide Finset Function
open scoped BigOperators
variable {τ ν : Type} [DecidableEq τ] [DecidableEq ν] {N : Nat} {H : τ → List Nat → Nat} {pos : τ → Nat}
  {S : List ν} {b : Bool}
/-- probability in the last game of ending, unflagged by draws, at a leaf of weight f -/
def G1.wt (N : Nat) (f : G1 τ ν → ℚ) : G1 τ ν → ℚ
  | .val _ s k => avg N fun v => if v ∈ s then 0 else (k v).wt N f
  | .neq _ _ k => k.wt N f | g => f g
def good (b : Bool) : G1 τ ν → ℚ | .ret a => if a = b then 1 else 0 | _ => 0
def isPre : G1 τ ν → ℚ | .pre _ => 1 | _ => 0
def any1 (b : Bool) : G1 τ ν → ℚ | .ret a => ind (a = b) | _ => 1
theorem wt_split : ∀ g : G1 τ ν, g.wt N (any1 b) = g.wt N (good b) + g.wt N isPre + g.stops N
  | .ret a => by simp [G1.wt, any1, good, isPre, G1.stops, ind]
  | .pre _ => by simp [G1.wt, any1, good, isPre, G1.stops]
  | .stop => by simp [G1.wt, any1, good, isPre, G1.stops]
  | .neq _ _ k => wt_split k
  | .val _ s k => by
    simp only [G1.wt, G1.stops, ← avg_add]; refine avg_congr fun v _ => ?_
    split <;> simp [wt_split (k v)]
theorem KT.Is.ev {c ρ} : ∀ {x : KT τ ν}, x.Is S c → x.ev H pos S ρ = ρ c
  | .atom _, e => congrArg ρ e
  | .k .., e => by simp [KT.ev, e.2, e.1]
theorem ind_or (a b) : ind (a || b) ≤ ind b + ind a := by cases a <;> cases b <;> simp [ind]
theorem last_le [Fintype ν] (hN : 0 < N) (g : G1 τ ν) : ∀ (l : Log ν Unit) Z n, g.Last S (l.map (·.1)) Z n →
    (𝔼 ρ : ν → Fin N, ind ((g.pg b).run H pos S (ov l fun c => ρ c))) ≤ g.wt N (any1 b) + n / N := by
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  have nm : ∀ {l : Log ν Unit} {c}, c ∉ l.map (·.1) → ∀ e ∈ l, e.1 ≠ c :=
    fun h e m r => h (List.mem_map.2 ⟨e, m, r⟩)
  induction g with
  | val x s k ih =>
    rintro l Z n ⟨c, i, d, -, le, h⟩
    obtain ⟨n, rfl⟩ : ∃ m, n = m + s.card := ⟨n - s.card, by omega⟩
    rw [resample hN c]
    simp only [G1.pg, Pg.run, i.ev, coe_upd, ov_upd l (nm d), update_self, G1.wt]
    rw [← avg_fin fun v => 𝔼 ρ : ν → Fin N, ind (Pg.run H pos S (update (ov l fun c => ρ c) c v)
      (if v ∈ s then .ret true else (k v).pg b))]
    refine (avg_mono (g := fun v => ((if v ∈ s then 0 else (k v).wt N (any1 b)) + if v ∈ s then 1 else 0) + n / N)
      fun v _ => ?_).trans ?_
    · by_cases m : v ∈ s
      · simp [m, Pg.run, ind]; positivity
      · simpa [m, ov] using ih v ((c, none, v) :: l) _ _ (h v m)
    · have := avg_mem (N := N) s
      rw [avg_add, avg_add, avg_const hN]; push_cast; rw [add_div]; linarith
  | neq x y k ih =>
    rintro l Z n ⟨⟨c, d, u, i, j⟩, lt, h⟩
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have a := ih l Z n h
    have e : (𝔼 ρ : ν → Fin N, ind (decide (x.ev H pos S (ov l fun c => ρ c) = y.ev H pos S (ov l fun c => ρ c)))) ≤ 1 / N := by
      rw [resample hN c, expect_comm]
      refine expect_le univ_nonempty fun ρ _ => ?_
      have := avg_mem (N := N) {u.ev H pos S (ov l fun c => ρ c)}
      rw [avg_fin] at this
      refine le_trans (le_of_eq (expect_congr rfl fun v _ => ?_)) (by simpa only [card_singleton, Nat.cast_one] using this)
      have z : u.ev H pos S (update (ov l fun c => ρ c) c v) = u.ev H pos S (ov l fun c => ρ c) := by
        rcases j with ⟨w, rfl⟩ | ⟨c', ne, j⟩
        · rfl
        · simp [j.ev, ne]
      rcases i with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;> simp [coe_upd, ov_upd l (nm d), i.ev, z, ind, eq_comm]
    refine (expect_le_expect fun ρ _ => ind_or _ _).trans ?_
    rw [expect_add_distrib, G1.wt]; push_cast; rw [add_div]; linarith
  | _ => intro l Z n _; simp [G1.pg, Pg.run, G1.wt, any1, ind]; positivity

def G1.Drawn (H : τ → List Nat → Nat) : G1 τ ν → List Nat → Prop
  | .val _ _ k, d => ∀ v, (k v).Drawn H (v :: d) | .neq _ _ k, d => k.Drawn H d
  | .pre p, d => om H (fun _ => 0) p ∈ d | _, _ => True
theorem avg_nn' {f : Nat → ℚ} (h : ∀ v, 0 ≤ f v) : 0 ≤ avg N f :=
  div_nonneg (sum_nonneg fun v _ => h v) (by positivity)
theorem avg_lsum {α} (f : α → Nat → ℚ) : ∀ l : List α,
    (l.map fun a => avg N (f a)).sum = avg N fun v => (l.map (f · v)).sum
  | [] => by simp [avg]
  | a :: l => by simp [avg_add, avg_lsum f l]
theorem pre_le (g : G1 τ ν) : ∀ ds d Z n, g.Drawn H ds → g.Last S d Z n → g.wt N isPre ≤
    (ds.map fun y => g.find H N y none).sum + ((List.range Z).map fun j => avg N fun y => g.find H N y (some j)).sum := by
  induction g with
  | val x s k ih =>
    rintro ds d Z n dr ⟨c, -, -, lt, -, h⟩
    obtain ⟨Z, rfl⟩ : ∃ m, Z = m + 1 := ⟨Z - 1, by omega⟩
    simp only [List.range_succ_eq_map, List.map_cons, List.map_map, List.sum_cons, comp_def, G1.find, G1.wt,
      Option.map_none, Option.map_some, Nat.succ_sub_one]
    rw [List.map_congr_left fun j _ => avg_comm _, avg_lsum, avg_lsum, ← avg_add, ← avg_add]
    refine avg_mono fun v _ => ?_
    by_cases m : v ∈ s
    · simp [m, avg]
    · have := ih v _ _ _ _ (dr v) (h v m)
      simp only [m, if_false, List.map_cons, List.sum_cons, Nat.add_sub_cancel] at this ⊢; linarith
  | neq x y k ih => intro ds d Z n dr h; exact ih ds d Z _ dr h.2.2
  | pre p =>
    intro ds d Z n dr _
    refine le_add_of_le_of_nonneg (List.single_le_sum ?_ _ (List.mem_map.2 ⟨_, dr, by simp [G1.find, G1.wt, isPre, ind]⟩))
      (List.sum_nonneg ?_)
    · intro x m; obtain ⟨_, _, rfl⟩ := List.mem_map.1 m; exact ind_nn _
    · intro x m; obtain ⟨_, _, rfl⟩ := List.mem_map.1 m; exact avg_nn' fun _ => ind_nn _
  | _ => intro ds d Z n _ _; simp [G1.wt, isPre, G1.find, avg]
theorem g1_le [Fintype ν] (hN : 0 < N) {B : Tbl τ ν} {g : G1 τ ν} {ks x₀ Q Z n} {ε ε' : ℚ} (used : ν → Bool)
    (k : Keyed B H g b ks x₀ Q Z n) (dr : g.Drawn H [])
    (prf : ∀ K S, K :: S <:+ ks →
      if used K then redAdv N H B.pos S K (x₀ K) (g.pg b) ≤ ε else ((g.pg b).q H B.pos S K).NoUse)
    (ow : ∀ j < Z, avg N (fun y => g.find H N y (some j)) ≤ ε') :
    game H B.pos N [] (g.pg b) ≤ g.wt N (good b) + ks.countP used * (ε + Q / N) + Z * ε' + n / N + g.stops N := by
  have a := chain' hN used ks fun K S s => let ⟨a, b, c, d⟩ := k.hops K S s; ⟨a, b, c, d, prf K S s⟩
  have c := last_le (H := H) (pos := B.pos) (b := b) hN g [] Z n k.last
  have d := pre_le (N := N) g [] [] Z n dr k.last
  have e := List.sum_le_card_nsmul ((List.range Z).map fun j => avg N fun y => g.find H N y (some j)) ε'
    (by intro x m; obtain ⟨j, m', rfl⟩ := List.mem_map.1 m; exact ow j (List.mem_range.1 m'))
  simp only [wt_split, ov, List.map_nil, List.sum_nil, List.length_map, List.length_range, nsmul_eq_mul] at c d e
  rw [game] at a ⊢; rw [game] at a; linarith
end KeyedHops
