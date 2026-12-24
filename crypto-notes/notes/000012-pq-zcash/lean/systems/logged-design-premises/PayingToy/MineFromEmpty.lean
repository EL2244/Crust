import PayingToy.GrindingLeafProver
import PayingToy.CloserProgram
/-! Group, approval and seal, by one program from the empty table. -/
open Finset Module Classical
set_option linter.unusedSectionVars false
set_option linter.deprecated false
namespace LoggedLedger
open TapeTheorems TapeTheorems.CompiledLine TapeTheorems.CompiledLine.Car WitnessLedger Seal
variable {B K K' Yy J Bk : Type} [Field K] [Fintype K] [Algebra F2 K] [Field B] [Fintype B] [Algebra B K] [Field K'] [Fintype K']
  [Algebra F2 K'] [CharP K' 2] [Fintype Yy] [DecidableEq Yy] [Fintype J] {S : Sys} {F : Fmt S} {is : F.Is} {P : Par S.Hash}
  {Z : Reads (F.heads is) P}
/-- A leaf prover: type, header, native values, digests from the rounds before, good coins. -/
structure Lp (G : Spec S) where
  id : S.Ty
  hd : S.Hd
  nv : S.Sl → S.NV
  dg : List S.Step → S.Dig
  E : List S.Step → S.Chal → Prop
  leaf : S.leaf id
  small : S.last id ≤ 7 ∧ (G.ty id).sz ≤ 8 ∧ ∀ i ≤ S.last id, S.b id i ≤ 32
  plain : G.full hd ∧ G.need hd = [] ∧ G.roots (G.sh hd) = []
  half : ∀ l : List S.Step, l.length ≤ S.last id → 1 / 2 ≤ (S.law id l.length).P (E l)
/-- r is its record. -/
def Lp.Gives {G : Spec S} (L : Lp G) (r : S.Rec) : Prop := (r.id = L.id ∧ r.hd = L.hd ∧ r.nv = L.nv) ∧ (∀ i, S.last L.id < i → r.st i = r.st 0) ∧
  ∀ i ≤ S.last L.id, (r.st i).d = L.dg (r.past i) ∧ L.E (r.past i) (r.st i).ρ
theorem Lp.reach {G : Spec S} (L : Lp G) (ν : ℕ ↪ S.Cl) (c : Fin 2) (X m) (tr : (G.wide X m).calls.Tab)
    (fr : ∀ k i p d n, tr (.leaf k i p d (ν (2 * n + c))) = none) :
    Wp.Reach (fun _ => (G.wide X m).μ) (fun w => ((G.wide X m).flds w).length ≤ 2 ∧ (∀ l, w ≠ .other l) ∧
      ∀ k i p d n (c' : Fin 2), w = .leaf k i p d (ν (2 * n + c')) → c' = c) tr (2 ^ 60) (1 / 2 ^ 10)
      fun tb => ∃ r, Made L.id L.hd L.nv (fun l n => (L.dg l, ν (2 * n + c))) (2 ^ (32 + 1 + 13)) r ∧ L.Gives r ∧ (G.wide X m).Asked tb r := by
  obtain ⟨s1, s2, s3⟩ := L.small
  refine ((G.wide X m).leaf_reach L.leaf L.hd L.nv _ (j := 13) s3 (fun l a _ b _ e => by have := ν.injective (Prod.mk.inj e).2; omega)
    (own := fun z => ∃ n, z.2 = ν (2 * n + c)) (fun _ n => ⟨n, rfl⟩) L.half tr ⟨L.plain.1, fun z h => absurd (L.plain.2.1 ▸ h : z ∈ []) nofun⟩
    (by rintro k i p d _ ⟨n, rfl⟩; exact fr ..)).mono ?_ ?_ ?_ fun _ _ ⟨r, a, b, c⟩ =>
      ⟨r, a, ⟨a.1, a.2.1, fun i l => ⟨(a.2.2 i l).elim fun _ e => (Prod.mk.inj e.2).1, b i l⟩⟩, c⟩
  · rintro _ (⟨_, _, l, rfl⟩ | ⟨k, i, p, d, _, -, h, ⟨n, rfl⟩, rfl⟩)
    · exact ⟨l, nofun, nofun⟩
    · refine ⟨?_, nofun, fun _ _ _ _ _ c' e => Fin.ext (by have := ν.injective (Wq.leaf.inj e).2.2.2.2; omega)⟩
      cases p with
      | inl x => cases h x rfl; exact (congrArg (fun l : List _ => l.length + 1) L.plain.2.2).trans_le one_le_two
      | inr => exact one_le_two
  · exact (Nat.add_le_add ((Tm.sz_map _ _).trans_le s2) (Nat.mul_le_mul_right _ (Nat.succ_le_succ s1))).trans (by norm_num)
  · have : ((S.last L.id + 1 : ℕ) : ℝ) ≤ 8 := by exact_mod_cast Nat.succ_le_succ s1
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
/-- **The miner.** out r r' is its output on success, idle otherwise. -/
theorem Types.mine (Θ : Types K B K' Yy J ℕ (List Bk) Z) (d0 : Data F) {G : Spec S} (hon : Θ.Honest') (L L' : Lp G) (ν : ℕ ↪ S.Cl)
    (sh : S.Rec → S.Rec → Θ.Sh) (met : ∀ r r', L.Gives r → L'.Gives r' → Θ.Met (sh r r') ∧ (GroupPlan.bits (Θ.ord (sh r r').1.1) 5).length ≤ 2 ^ 20)
    {O : Type} (out : S.Rec → S.Rec → O) (idle : O) : ∃ m, let c := Θ.closer' d0 G m; let W := Θ.wide' d0 G m
    ∃ p : Wp W.W W.A O, p.Costs (fun w => (W.flds w).length) (2 ^ 101) (2 ^ 102) ∧
      p.Outs (fun o => o = idle ∨ ∃ r r', L.Gives r ∧ L'.Gives r' ∧ o = out r r') ∧
      ∀ k : W.calls.Tab → O → Prop, (∀ tb r r', L.Gives r → L'.Gives r' → W.Asked tb r → W.Asked tb r' →
        (∀ y z, Θ.At (sh r r') y z → c.seals.V9 (tb ∘ c.call) y) → k tb (out r r')) →
      1 - 1 / 2 ^ 8 ≤ p.val (fun _ => W.μ) (fun tb o => ind (k tb o)) fun _ => none := by
  let M := fun (L : Lp G) (c : Fin 2) => {r | Made L.id L.hd L.nv (fun l n => (L.dg l, ν (2 * n + c))) (2 ^ (32 + 1 + 13)) r ∧ L.Gives r}
  have f : ∀ L c, (M L c).Finite := fun L c => (Made.finite L.id L.hd L.nv (fun l n => (L.dg l, ν (2 * n + c))) (2 ^ (32 + 1 + 13))).subset fun _ h => h.1
  obtain ⟨m, h⟩ := Θ.shut d0 G hon ((f L 0).image2 sh (f L' 1)) (by rintro _ ⟨r, a, r', b, rfl⟩; exact met r r' a.2 b.2)
  refine ⟨m, ?_⟩
  intro c W
  let Q := fun (tb : W.calls.Tab) (z : S.Rec × S.Rec) => L.Gives z.1 ∧ L'.Gives z.2 ∧ W.Asked tb z.1 ∧ W.Asked tb z.2 ∧
    ∀ y i, Θ.At (sh z.1 z.2) y i → c.seals.V9 (tb ∘ c.call) y
  have r : Wp.Reach (fun _ => W.μ) (fun w => (W.flds w).length ≤ 2) (fun _ => none) (2 ^ 101) (1 / 2 ^ 8) fun tb => ∃ z, Q tb z :=
    ((L.reach ν 0 _ m _ fun _ _ _ _ _ => rfl).bind (fun _ => And.left) (by positivity) fun t1 g1 ⟨r, a1, a2, a3⟩ =>
      (L'.reach ν 1 _ m t1 fun _ _ _ _ _ => g1.2 _ fun x => absurd (x.2.2 _ _ _ _ _ _ rfl) (by decide)).bind (fun _ => And.left) (by positivity)
        fun t2 g2 ⟨r', b1, b2, b3⟩ => (h _ ⟨r, ⟨a1, a2⟩, r', ⟨b1, b2⟩, rfl⟩ t2 fun l => (g2.2 _ fun x => x.2.1 l rfl).trans (g1.2 _ fun x => x.2.1 l rfl)).mono
          (by rintro _ ⟨_, rfl⟩; exact Nat.zero_le _) le_rfl le_rfl fun t3 g3 v => ⟨(r, r'), a2, b2, (a3.grow g2).grow g3, b3.grow g3, v⟩).le
      (by norm_num) (by norm_num)
  obtain ⟨p, a, b, e⟩ := r.run fun tb => (pick (Q tb)).elim idle fun z => out z.1 z.2
  have om : ∀ {A A' : O → Prop}, (∀ o, A o → A' o) → ∀ p : Wp W.W W.A O, p.Outs A → p.Outs A' := fun k p => by
    induction p with
    | done => exact k _
    | coin _ _ _ ih => exact fun h i => ih i (h i)
    | ask _ _ ih => exact fun h i => ih i (h i)
  refine ⟨p, a.costs (fun _ => id) (by norm_num), om ?_ _ b, fun k hk => e k fun tb _ q => ?_⟩
  · rintro _ ⟨tb, rfl⟩
    cases x : pick (Q tb) with
    | none => exact .inl rfl
    | some z => exact .inr ⟨_, _, (pick_mem x).1, (pick_mem x).2.1, rfl⟩
  · rw [pick, dif_pos q]
    obtain ⟨x1, x2, x3, x4, x5⟩ := q.choose_spec
    exact hk _ _ _ x1 x2 x3 x4 x5
end LoggedLedger
#print axioms LoggedLedger.Types.mine
