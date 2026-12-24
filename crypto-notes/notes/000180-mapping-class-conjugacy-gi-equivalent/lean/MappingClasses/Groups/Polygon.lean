import MappingClasses.Groups.Fan
import MappingClasses.Groups.Domain

/-!
# The deck group of a glued polygon

The polygon lifts to the one with the vertices `∞, 0, 1, 2, …`. The surface retracts to a rose that crosses each pair of
sides once, so we call the side pairings *petals*. They are a free basis of the deck group, with glued sides giving
inverse petals. The clockwise loop around a puncture is the product of the petals that one meets on the way.
-/

noncomputable section

namespace MappingClasses

open Equiv

namespace Fan

variable (F : Fan) {i : ℕ} {G : Type*} [Group G]

/-- The lift of the vertex `i`. The map `ofEdge ⊤ 1` adds `1`. -/
def cusp (i : ℕ) : Cusp := if i = 0 then ⊤ else (ofEdge ⊤ 1 ^ (i - 1)) 0

theorem cusp_next_zero : cusp (vertex (next 0)) = 0 := by simp [cusp, vertex, next]

theorem triangle (j : ℕ) : FareyTriangle (cusp 0) (cusp (j + 1)) (cusp (j + 2)) := by
  have edge : Farey ⊤ 1 := fareyTriangle_base.rotate.rotate.farey.symm
  show FareyTriangle ⊤ ((ofEdge ⊤ 1 ^ j) 0) ((ofEdge ⊤ 1 ^ (j + 1)) 0)
  induction j with
  | zero => simpa [edge.ofEdge_zero] using fareyTriangle_base
  | succ j ih => simpa only [pow_succ', Perm.mul_apply, edge.ofEdge_top] using ih.map (ofEdge_mem ⊤ 1)

theorem triangle_vertex (e : ℕ) :
    FareyTriangle (cusp (vertex e)) (cusp (vertex (next e))) (cusp (vertex (next (next e)))) := by
  have key {a b c : ℕ} (h : a = 0 ∧ b = e / 3 + 1 ∧ c = e / 3 + 2) : FareyTriangle (cusp a) (cusp b) (cusp c) := by
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact triangle _
  obtain h | h | h : e % 3 = 0 ∨ e % 3 = 1 ∨ e % 3 = 2 := by omega
  · exact key (by simp [vertex, next, Nat.add_mod e, add_assoc, h]; omega)
  · exact .rotate (key (by simp [vertex, next, Nat.add_mod e, h]; omega))
  · have first : (e - 2) % 3 = 0 := by omega
    exact .rotate (.rotate (key (by simp [vertex, next, Nat.add_mod (e - 2), h, first]; omega)))

theorem vertex_rev {e : ℕ} (he : e < 3 * (F.n - 2)) (diagonal : ¬ F.IsSide e) :
    vertex (F.rev e) = vertex (next e) ∧ vertex (next (F.rev e)) = vertex e := by
  refine ⟨?_, by rw [F.vertex_next_rev he, ite_eq_right diagonal]⟩
  rw [rev, ite_eq_right diagonal]
  rw [F.isSide_iff he] at diagonal
  unfold vertex next
  split_ifs <;> omega

theorem lies_over (e : Fin F.T.size) : F.T.Over (cusp (vertex e)) (cusp (vertex (next e))) e := by
  let P (e : Fin F.T.size) := F.T.Over (cusp (vertex e)) (cusp (vertex (next e))) e
  have path : Relation.ReflTransGen (P · → P ·) ⟨0, F.T.size_pos⟩ e :=
    F.reach (fun e h => Triangulation.Over.next h (triangle_vertex e)) (fun e diagonal h => by
      show F.T.Over (cusp (vertex (F.rev e))) (cusp (vertex (next (F.rev e)))) _
      rw [(F.vertex_rev e.2 diagonal).1, (F.vertex_rev e.2 diagonal).2]
      exact Triangulation.Over.rev h) e
  induction path with
  | refl => exact show F.T.Over ⊤ (cusp (vertex (next 0))) ⟨0, F.T.size_pos⟩ by rw [cusp_next_zero]; exact .base
  | tail _ step ih => exact step ih

/-- The lifted polygon. -/
def domain : Domain F.T := ⟨fun e => cusp (vertex e), F.lies_over, fun e => triangle_vertex e, rfl, cusp_next_zero⟩

theorem pairing_diagonal {e : Fin F.T.size} (diagonal : ¬ F.IsSide e) : F.domain.pairing e = 1 :=
  F.domain.pairing_eq (one_mem _) (congrArg cusp (F.vertex_rev e.2 diagonal).1)
    (congrArg cusp (F.vertex_rev e.2 diagonal).2)

/-- The side `i`, as an edge of the triangulation. -/
def sideEdge (i : ℕ) : Fin F.T.size := ⟨F.side i, F.side_lt i⟩

theorem coe_sideEdge (i : ℕ) : (F.sideEdge i).val = F.side i := rfl

theorem sideEdge_vertex {e : Fin F.T.size} (h : F.IsSide e) : F.sideEdge (vertex e) = e := Fin.ext h

theorem rev_sideEdge (hi : i < F.n) : F.T.rev (F.sideEdge i) = F.sideEdge (F.opp i) := Fin.ext (F.rev_side hi)

/-- The deck transformation that carries the polygon across its side `i`. -/
def petal (i : ℕ) : Perm Cusp := F.domain.pairing (F.sideEdge i)

theorem petal_mem (i : ℕ) : F.petal i ∈ F.T.deck := F.domain.pairing_mem _

theorem petal_opp (hi : i < F.n) : F.petal (F.opp i) = (F.petal i)⁻¹ := by
  rw [petal, ← F.rev_sideEdge hi]
  exact F.domain.isCocycle _

theorem petal_cusp_glued (hi : i < F.n) : F.petal i (cusp (F.glued i)) = cusp i := by
  have moved (e : Fin F.T.size) : F.domain.pairing e (cusp (vertex (next (F.rev e)))) = cusp (vertex e) :=
    F.domain.pairing_corner_next e
  have := moved (F.sideEdge i)
  rwa [F.vertex_next_rev (F.sideEdge i).2, coe_sideEdge, ite_eq_left (F.isSide_side hi), F.vertex_side hi] at this

/-- Write `g i` on the side `i`, and nothing on the diagonals. -/
def label (g : ℕ → G) (e : Fin F.T.size) : G := if F.IsSide e then g (vertex e) else 1

theorem label_sideEdge (g : ℕ → G) (hi : i < F.n) : F.label g (F.sideEdge i) = g i :=
  (ite_eq_left (F.isSide_side hi)).trans (congrArg g (F.vertex_side hi))

theorem label_petal : F.label F.petal = F.domain.pairing := funext fun e => by
  unfold label
  split
  next h => rw [petal, F.sideEdge_vertex h]
  next h => exact (F.pairing_diagonal h).symm

theorem isCocycle_label {g : ℕ → G} (inv : ∀ i < F.n, g (F.opp i) = (g i)⁻¹) : F.T.IsCocycle (F.label g) := by
  have side (e : Fin F.T.size) (h : F.IsSide e) : F.label g (F.T.rev e) = (F.label g e)⁻¹ := by
    have lt := F.vertex_lt e.2
    rw [← F.sideEdge_vertex h, F.rev_sideEdge lt, F.label_sideEdge g lt, F.label_sideEdge g (F.opp_lt _ lt), inv _ lt]
  intro e
  by_cases h : F.IsSide e
  · exact side e h
  by_cases h' : F.IsSide (F.T.rev e)
  · exact inv_eq_iff_eq_inv.1 ((side _ h').symm.trans (congrArg _ (F.T.rev_rev e)))
  · rw [label, label, ite_eq_right h, ite_eq_right h', inv_one]

/-- The petals are a free basis: they can be sent anywhere. -/
theorem holonomy_petal {g : ℕ → G} (inv : ∀ i < F.n, g (F.opp i) = (g i)⁻¹) (hi : i < F.n) :
    F.T.holonomy (F.label g) (F.petal i) = g i :=
  (F.domain.holonomy_pairing_of_reach (F.isCocycle_label inv)
    (F.reach (fun _ => .inl rfl) fun _ h => .inr ⟨rfl, F.pairing_diagonal h, ite_eq_right h⟩) _).trans (F.label_sideEdge g hi)

/-- The petals generate the deck group. -/
theorem hom_ext {f g : F.T.deck →* G} (h : ∀ i < F.n, f ⟨_, F.petal_mem i⟩ = g ⟨_, F.petal_mem i⟩) : f = g :=
  F.domain.hom_ext fun e => by
    by_cases side : F.IsSide e
    · rw [← F.sideEdge_vertex side]
      exact h _ (F.vertex_lt e.2)
    · rw [show (⟨_, F.domain.pairing_mem e⟩ : F.T.deck) = 1 from Subtype.ext (F.pairing_diagonal side),
        map_one, map_one]

/-- The peripheral loop at the vertex `0`, in terms of the petals. -/
theorem loop_top :
    F.T.loop ⊤ = ((List.range (Function.minimalPeriod F.glued 0)).map fun j => F.petal (F.glued^[j] 0)).prod⁻¹ := by
  obtain ⟨N, pos, hN⟩ : ∃ N > 0, MulAction.period (F.T.next * F.T.rev) (⟨0, F.T.size_pos⟩ : Fin F.T.size) = N :=
    ⟨_, F.T.valence_pos _, rfl⟩
  have loop : F.T.loop ⊤ = _ := F.domain.loop_corner hN
  unfold Triangulation.readAround at loop
  obtain ⟨e, he⟩ : ∃ e : ℕ → Fin F.T.size, ∀ m, ((F.T.next * F.T.rev) ^ m) ⟨0, F.T.size_pos⟩ = e m := ⟨_, fun _ => rfl⟩
  have zero : (e 0).val = 0 := he 0 ▸ rfl
  have succ (m : ℕ) : (e (m + 1)).val = next (F.rev (e m)) := by rw [← he, ← he, pow_succ']; rfl
  have returns {m : ℕ} : e m = ⟨0, F.T.size_pos⟩ ↔ N ∣ m :=
    he m ▸ hN ▸ MulAction.pow_smul_eq_iff_period_dvd (m := F.T.next * F.T.rev)
  simp only [he, ← F.label_petal] at loop
  -- After `m` edges we have crossed `k` sides.
  have walk (m : ℕ) (le : m ≤ N) : ∃ k, (k = 0 ↔ m = 0) ∧ F.glued^[k] 0 = vertex (e m) ∧
      (∀ j < k, 0 < j → F.glued^[j] 0 ≠ 0) ∧ ((List.range m).map fun j => F.label F.petal (e j)).prod =
        ((List.range k).map fun j => F.petal (F.glued^[j] 0)).prod := by
    induction m with
    | zero => exact ⟨0, .rfl, by rw [zero]; rfl, by simp, rfl⟩
    | succ m ih =>
      obtain ⟨k, start, here, away, read⟩ := ih (by omega)
      have first : F.side 0 = 0 := Nat.zero_min _
      rw [succ, F.vertex_next_rev (e m).2, List.range_succ, List.map_append, List.prod_append, read]
      split
      next h =>
        refine ⟨k + 1, by simp, by rw [Function.iterate_succ_apply', here], fun j lt pos eq => ?_,
          by simp [List.range_succ, label, ite_eq_left h, here]⟩
        obtain rfl : j = k := by_contra fun ne => away j (by omega) pos eq
        have : N ≤ m := Nat.le_of_dvd (by omega) (returns.1 (Fin.ext (h.symm.trans (by rw [← here, eq, first]))))
        omega
      next h =>
        refine ⟨k, iff_of_false (fun eq => h ?_) (by simp), here, away, by simp [label, ite_eq_right h]⟩
        rw [start.1 eq, zero]
        exact first
  obtain ⟨k, start, here, away, read⟩ := walk N le_rfl
  have periodic : Function.IsPeriodicPt F.glued k 0 := here.trans (by rw [returns.2 dvd_rfl]; rfl)
  rw [loop, read, (periodic.minimalPeriod_le (by omega)).eq_of_not_lt fun lt =>
    away _ lt (periodic.minimalPeriod_pos (by omega)) Function.iterate_minimalPeriod]

theorem minimalPeriod_glued_pos : 0 < Function.minimalPeriod F.glued 0 :=
  Nat.pos_of_ne_zero fun zero => F.T.loop_ne_one ⊤ (by simp [F.loop_top, zero])

/-- Every cusp lies over a vertex of the polygon. -/
theorem exists_deck_cusp (x : Cusp) : ∃ i < F.n, ∃ γ ∈ F.T.deck, γ x = cusp i := by
  obtain ⟨y, h⟩ := exists_farey x
  obtain ⟨γ, hγ, eq, -⟩ := (F.T.over_under h).exists_deck (F.lies_over _)
  exact ⟨_, F.vertex_lt (F.T.under x y).2, γ, hγ, eq⟩

/-- If all vertices of the polygon are glued together, the surface has one puncture. -/
theorem vertices_eq_one (all : ∀ i < F.n, ∃ k, F.glued^[k] 0 = i) : F.T.vertices = 1 := by
  have same (k : ℕ) : F.glued^[k] 0 < F.n ∧ F.T.puncture ⊤ = F.T.puncture (cusp (F.glued^[k] 0)) := by
    induction k with
    | zero => exact ⟨Nat.zero_lt_of_lt F.two_lt, rfl⟩
    | succ k ih =>
      have := F.opp_lt _ ih.1
      rw [Function.iterate_succ_apply', ih.2, ← F.petal_cusp_glued ih.1, F.T.puncture_deck_apply (F.petal_mem _)]
      exact ⟨by rw [glued]; split <;> omega, rfl⟩
  refine (Triangulation.IsTransversal.card_eq (s := {⊤}) fun x => ⟨⊤, ⟨by simp, ?_⟩, by simp⟩).symm
  obtain ⟨i, lt, γ, hγ, eq⟩ := F.exists_deck_cusp x
  obtain ⟨k, rfl⟩ := all i lt
  rw [(same k).2, ← eq, F.T.puncture_deck_apply hγ]

end Fan

end MappingClasses
