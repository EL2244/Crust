import Join.SheafBounds
import Join.BlockTests
import Join.SevenRoundLeaf
/-! Where a finder's win is counted, what it reads is fixed by the runs, not by a choice. -/
open Finset Polynomial Classical
set_option linter.unusedSectionVars false
set_option linter.deprecated false
namespace LoggedLedger
open TapeTheorems TapeTheorems.CompiledLine TapeTheorems.CompiledLine.Car TapeTheorems.CompiledLine.Sys
/-- On more than k + 2b points ANY solver gives solve's value. -/
theorem solve_any {B : Type} [Field B] {k b : ℕ} {T : Finset B} {u : B → B} {D P : B[X]} (big : k + 2 * b < #T) (h : ClaimLayer.Sol k b T u D P) :
    ClaimLayer.solve k b T u = P / D := by
  have e : ∃ a : B[X] × B[X], ClaimLayer.Sol k b T u a.1 a.2 := ⟨(D, P), h⟩
  rw [ClaimLayer.solve, dif_pos e]
  obtain ⟨d0, d1, d2, d3⟩ := e.choose_spec
  generalize e.choose.1 = D' at *
  generalize e.choose.2 = P' at *
  obtain ⟨c0, c1, c2, c3⟩ := h
  have x : D * P' - D' * P = 0 := eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ T (fun a m => by
    rw [eval_sub, eval_mul, eval_mul, ← d3 a m, ← c3 a m]; ring) ((natDegree_sub_le _ _).trans_lt
      (max_lt (natDegree_mul_le.trans_lt (by omega)) (natDegree_mul_le.trans_lt (by omega))))
  have y : D * D' * (P' / D' - P / D) = D' * (P % D) - D * (P' % D') := by
    have a := EuclideanDomain.div_add_mod P D; have b := EuclideanDomain.div_add_mod P' D'
    linear_combination x + D * b - D' * a
  by_contra n
  have l : (D * D').degree ≤ (D' * (P % D) - D * (P' % D')).degree := degree_le_of_dvd ⟨_, y.symm⟩
    (y ▸ mul_ne_zero (mul_ne_zero c0 d0) (sub_ne_zero.2 n))
  refine l.not_gt ((degree_sub_le _ _).trans_lt (max_lt ?_ ?_)) <;> simp only [degree_mul]
  · rw [add_comm D.degree]; exact WithBot.add_lt_add_left (degree_ne_bot.2 d0) (degree_mod_lt _ c0)
  · exact WithBot.add_lt_add_left (degree_ne_bot.2 c0) (degree_mod_lt _ d0)
theorem delta_room {k p e n : ℕ} (h : ClaimLayer.Delta k p e ≤ n) : k + 2 * (p + (e - 1) + (n - ClaimLayer.Delta k p e) / 2) < n := by
  unfold ClaimLayer.Delta at *; omega
/-- Sure columns leave at least Δ agreeing points: the systems that Dec solves are of that kind. -/
theorem Seven.sure {F B K : Type} [Field F] [Field B] [Field K] [Algebra F B] [Algebra F K] [Algebra B K] [Fintype B] [Fintype K] {S : Sys}
    {Z : Seven S.toCar F B K} {wit} {r : S.Rec} (h : Z.Leaf r.id wit) (b : S.Body) {ps} (s : Sure r (b.τ (S.last r.id)) ps) :
    let c := Z.pre r.hd b.y (r.st 0) (r.st 1) (r.st 2) (r.st 3) (r.st 4) (r.st 5) (b.m 1) (b.m 2) (b.m 3) (b.m 4) (b.m 5) (b.m 6)
    ClaimLayer.Delta (Z.μ * Z.k₀) Z.p Z.e ≤ #{a ∈ univ.map Z.pt | Z.ix a ∈ ps.map (·.1) ∧
      ClaimLayer.Agr Z.x Z.y (Z.n r.hd b.y) Z.τ Z.𝓘 Z.iM c.o c.η (c.r₁, c.r₂, c.r₃) c.c c.z a (Z.orc (Six.look ps) a)} := by
  intro c
  obtain ⟨nd, len, f, few⟩ := s
  rw [h.last] at few
  have V : ∀ nv ρ, S.V (r.pre (b.τ 6) f 6) nv ρ → ClaimLayer.Acc Z.x Z.y (Z.n r.hd b.y) Z.τ Z.𝓘 Z.iM Z.pt Z.draw c (Z.orc f) univ (Z.c7 ρ) :=
    fun nv ρ v => by simpa only [Rec.pre, Body.τ, Rec.past, Seven.acc] using h.V _ nv ρ rfl v
  have c3 := List.length_eq_countP_add_countP (l := ps) fun x => S.Clean (r.pre (b.τ 6) f 6) x
  simp only [decide_eq_true_eq] at c3
  have := h.v
  refine le_trans (b := ps.countP (S.Clean (r.pre (b.τ 6) f 6))) (by omega) ?_
  rw [List.countP_eq_length_filter, ← List.length_map (·.1), ← List.toFinset_card_of_nodup (nd.sublist (List.filter_sublist.map _))]
  refine (card_le_card fun n hn => ?_).trans (card_image_le (f := Z.ix))
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hn)
  obtain ⟨e, nv, ρ, v, m⟩ := of_decide_eq_true (List.mem_filter.mp hx).2
  obtain ⟨a, ha, hq⟩ := mem_image.mp ((congrFun h.pos ρ).le m)
  have mx := (List.mem_filter.mp hx).1
  have ex : ∃ s, (x.1, s) ∈ ps := ⟨x.2, mx⟩
  refine mem_image.mpr ⟨_, mem_filter.mpr ⟨mem_map_of_mem _ (mem_univ _), hq ▸ List.mem_map_of_mem (f := (·.1)) mx, ?_⟩, hq⟩
  have : Z.orc (Six.look ps) (Z.pt (a, (Z.draw (Z.c7 ρ)).2 a)) = Z.orc f (Z.pt (a, (Z.draw (Z.c7 ρ)).2 a)) := by
    rw [Seven.orc, Seven.orc, hq, Six.look, dif_pos ex, (Prod.mk.inj (List.inj_on_of_nodup_map nd ex.choose_spec mx rfl)).2]
    exact congrArg _ e
  exact this ▸ ((V nv ρ v).2 a ha).2
/-- Admissible lists are sure. -/
theorem Adm.sure {S : Sys} {r : S.Rec} {τ f ps} (h : Adm r τ f ps) : Sure r τ ps :=
  ⟨h.1, h.2.1, fun p => (f p).getD default, (List.countP_eq_zero.mpr fun x m => by
    obtain ⟨e, nv, ρ, y, -, v⟩ := h.2.2 x m
    simpa using ⟨by simp [Rec.pre, e], nv, ρ, v, y⟩).trans_le (Nat.zero_le _)⟩
/-- Every head that a finder reads, and every port of the view, was read from a seal, or is the fixed d0. -/
theorem Game.heads_seen {S : Sys} {F : Fmt S} {is : F.Is} {P : WitnessLedger.Par S.Hash} (Γ : Game is P) (H x g) :
    (Γ.pick H x g).1 = Γ.d0 ∨ Γ.Seen H (Γ.pick H x g).1.1 (Γ.pick H x g).1.2 := by
  unfold Game.pick; split_ifs with h; exacts [.inr h.choose_spec.2, .inl rfl]
end LoggedLedger
#print axioms LoggedLedger.solve_any
#print axioms LoggedLedger.Seven.sure
#print axioms LoggedLedger.Adm.sure
#print axioms LoggedLedger.Game.heads_seen
