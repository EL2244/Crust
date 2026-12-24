import CircuitFiles.Forms
/-! The circuit of a file: a table satisfies it exactly when the listed rows hold. -/
open Finset Classical
noncomputable section
namespace NodeHiding.Files
open TowerField RecursiveVerifier
local notation "ι" => algebraMap KK FF
variable {S : Setup KK FF} {kl : ℕ → ℕ → List ℕ} {G : ℕ → ℕ → Lc} {t : Tbl}

/-- (Z): columns are counted from the end of the zone -/
theorem circ_Z : (circ kl G).Z := fun s r u j h => by
  simp only [circ]
  split_ifs with q; swap; · rfl
  induction G s r with
  | nil => rfl
  | cons e l ih => rw [mgL, ih, if_neg (by omega), add_zero]
theorem ww_ev {s r} (h : ∀ c ∈ cols (G s r), c < 1032192) : ww (circ kl G) (table t) s r = ev t (G s r) := by
  have : ww (circ kl G) (table t) s r = tot fun u j => mgL 16384 (G s r) (256 * u + j) * ι (table t u j) := by
    unfold ww ip tot
    refine sum_congr (Eq.refl _) fun u _ => sum_congr (Eq.refl _) fun j m => ?_
    simp only [circ, if_pos (mem_range.mp m)]
  rw [this]; clear this
  generalize G s r = l at h
  induction l with
  | nil => simp [mgL, tot]
  | cons e l ih =>
    have b : e.1 < 1032192 := h e.1 (.head _)
    rw [ev_cons, ← ih fun c m => h c (.tail _ m)]
    simp only [mgL, add_mul, tot, sum_add_distrib]
    refine congrArg₂ (· + ·) ?_ (Eq.refl _)
    rw [sum_eq_single_of_mem (e.1 / 256 + 64) (mem_range.mpr (by omega)) fun u _ n =>
      sum_eq_zero fun j m => by have := mem_range.mp m; rw [if_neg (by omega), zero_mul],
      sum_eq_single_of_mem (e.1 % 256) (mem_range.mpr (by omega)) fun j m n => by
        have := mem_range.mp m; rw [if_neg (by omega), zero_mul],
      if_pos (by omega), table, if_pos (by omega), Nat.add_sub_cancel, Nat.div_add_mod]
def φ : ZMod 2 →+* FF := ZMod.castHom (dvd_refl 2) FF
theorem app_ev {u} (hu : 64 ≤ u) : ∀ l : List ℕ, (∀ y ∈ l, y < 16384) →
    ∑ i ∈ range 64, ∑ j ∈ range 256, bF (mbL l (256 * i + j)) * zb S (table t) u i j = φ (evb (bitAt S t (u - 64)) l)
  | [], _ => by simp [mbL, bF, evb]
  | y :: l, h => by
    have b : y < 16384 := h y (.head _)
    rw [evb, List.map_cons, List.sum_cons, map_add, ← evb, ← app_ev hu l fun c m => h c (.tail _ m)]
    simp only [mbL, bF_xor, add_mul, sum_add_distrib]
    congr 1
    rw [sum_eq_single_of_mem (y / 256) (mem_range.mpr (by omega)) fun i _ n =>
      sum_eq_zero fun j m => by have := mem_range.mp m; rw [decide_eq_false (by omega), bF, if_neg nofun, zero_mul],
      sum_eq_single_of_mem (y % 256) (mem_range.mpr (by omega)) fun j m n => by
        have := mem_range.mp m; rw [decide_eq_false (by omega), bF, if_neg nofun, zero_mul],
      decide_eq_true (by omega), bF, if_pos rfl, one_mul, zb, if_neg (by omega), bit, table, if_pos (show 64 ≤ u ∧ y % 256 < 256 by omega), bitAt]
    generalize nat (α := ZMod 2) _ (y / 256) = z
    rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) z with rfl | rfl <;> simp

theorem sat_iff (hG : ∀ kind < 3, ∀ r < 16384, ∀ c ∈ (row G kind r).cols, c < 1032192)
    (hk : ∀ q < 3, ∀ r < 16384, ∀ y ∈ kl q r, y < 16384) : Sat S (circ kl G) (pub t) (table t) ↔
    (∀ c, 208 ≤ c % 256 ∨ 3904 ≤ c / 256 → t c = 0) ∧ (∀ kind < 3, ∀ r < 16384, (row G kind r).Holds t) ∧
      ∀ u < 4032, ∀ r < 16384, BitRow kl (bitAt S t u) r := by
  have w : ∀ r < 16384, ∀ s, s < 4 ∨ s = 8 ∨ (16 ≤ s ∧ s < 32) → ww (circ kl G) (table t) s r = ev t (G s r) := fun r l s a =>
    ww_ev fun c m => by
      by_cases b : s < 3
      · refine hG 0 (by omega) r l c ?_
        have : s = 0 ∨ s = 1 ∨ s = 2 := by omega
        rcases this with rfl | rfl | rfl <;> simp [row, Con.cols, m]
      by_cases d : s = 3
      · exact hG 1 (by omega) r l c (by subst d; simp [row, Con.cols, m])
      refine hG 2 (by omega) r l c ?_
      simp only [row, Con.cols, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, if_false]
      by_cases e : s = 8
      · exact .inr (e ▸ m)
      by_cases f : s < 24
      · exact .inl ⟨_, ⟨s - 16, by omega, rfl⟩, .inl (by rwa [show 16 + (s - 16) = s by omega])⟩
      · exact .inl ⟨_, ⟨s - 24, by omega, rfl⟩, .inr (by rwa [show 24 + (s - 24) = s by omega])⟩
  have d : ∀ r < 16384, (∑ i ∈ range 8, ww (circ kl G) (table t) (16 + i) r * ww (circ kl G) (table t) (24 + i) r
      = ww (circ kl G) (table t) 8 r ↔ (row G 2 r).Holds t) := fun r l => by
    rw [w r l 8 (by omega), sum_congr rfl fun i m => by
      have := mem_range.mp m; rw [w r l (16 + i) (by omega), w r l (24 + i) (by omega)]]
    simp [row, Con.Holds, Con.lhs, sum_range_succ, List.range_succ, add_assoc]
  have b : ∀ u, 64 ≤ u → ∀ i < 64, ∀ j < 256, (app (circ kl G).A (zb S (table t) u) i j * app (circ kl G).B (zb S (table t) u) i j
      = app (circ kl G).C (zb S (table t) u) i j ↔ BitRow kl (bitAt S t (u - 64)) (256 * i + j)) := fun u hu i hi j hj => by
    simp only [app, circ]
    rw [app_ev hu _ (hk 0 (by omega) _ (by omega)), app_ev hu _ (hk 1 (by omega) _ (by omega)),
      app_ev hu _ (hk 2 (by omega) _ (by omega)), ← map_mul, φ.injective.eq_iff, BitRow]
  constructor
  · refine fun h => ⟨fun c q => ?_, fun kind q r l => ?_, fun u q r l => ?_⟩
    · have := h.shape (c / 256 + 64) (c % 256) (by omega)
      rwa [table, if_pos (by omega), Nat.add_sub_cancel, Nat.div_add_mod] at this
    · have : kind = 0 ∨ kind = 1 ∨ kind = 2 := by omega
      rcases this with rfl | rfl | rfl
      · simpa [row, Con.Holds, Con.lhs, w r l] using h.mul r l
      · simpa [row, Con.Holds, Con.lhs, w r l, eq_comm] using h.lin r l
      · exact (d r l).mp (h.dot r l)
    · have := (b (u + 64) (by omega) (r / 256) (by omega) (r % 256) (by omega)).mp (h.call _ (by omega) _ (by omega) _ (by omega))
      rwa [Nat.add_sub_cancel, Nat.div_add_mod] at this
  · refine fun ⟨s, g, k⟩ => ⟨fun u j q => ?_, fun u hu i hi j hj => ?_, fun r l => ?_, fun r l => ?_,
      fun r l => (d r l).mpr (g 2 (by omega) r l), fun i => by rw [table, if_pos (by omega), pub, Nat.sub_self, mul_zero, zero_add]⟩
    · rw [table]; split_ifs with a
      exacts [s _ (by omega), rfl]
    · by_cases a : u < 64
      · simp [app, zb, a]
      · exact (b u (by omega) i hi j hj).mpr (k _ (by omega) _ (by omega))
    · simpa [row, Con.Holds, Con.lhs, w r l] using g 0 (by omega) r l
    · simpa [row, Con.Holds, Con.lhs, w r l, eq_comm] using g 1 (by omega) r l
end NodeHiding.Files
