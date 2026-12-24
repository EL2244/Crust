import Vrf.Vole.Statement.EndingsAt
import Vrf.Vole.Endings.Complete
import Vrf.Vole.Endings.Hide
import Vrf.Vole.Sound.Main
import Vrf.Vole.Sound.Numbers
import Vrf.Vole.Proof.CompleteFigures
/-! # The endings of the references: the page's numbers -/
noncomputable section
namespace Vrf.Vole
open Classical Common Fintype

theorem wholeOneAt : WholeOneAt := fun F b g k e P hn hd hs hc hm gr bo => by
  intro ε
  have ok : (Ending.one (X := F.X) k e).Ok (S := F.S) F.R := by
    show 2 * max 2 (F.dm + 1) < card F.G.K
    rw [P.field]; omega
  have main : ∀ (St W K : Type) (U : Outer (S := F.S) F.R St W K) (D : F.R.Doom (2 ^ (-128 : ℤ))), U.Reads D → U.Carries →
      (F.systemAt (.one k e) U).Extracts Pt.law ε := fun St W K U D r c G α RG E X q n m f => by
    refine (wholeEndExtracts F _ St W K U _ (2 ^ 256) D ok P.inj gr bo r c (by positivity) hs (room_cast P.digest) (room_cast hc)
      G α RG E X q n m f).trans (add_le_add ?_ le_rfl)
    rw [cast_d]
    exact mul_le_mul_of_nonneg_left (roundErr_one (S := F.S) P.field P.lines P.bits (by rw [hn, hd, pow_add])) (by positivity)
  refine ⟨main, fun h a => main _ _ _ _ _ (fixed_reads (S := F.S) h a _) (fixed_carries (S := F.S) a), fun h N h0 => ?_⟩
  generalize F.toForm.d = d at h
  rw [boundOne, mul_comm 2.25, mul_div_assoc N]
  refine add_le_add_left (mul_le_mul_of_nonneg_left ?_ h0) _
  simp only [refSets, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> norm_num
theorem leanTwoAt : LeanTwoAt := fun F b hN h0 P hg hs hh gr y hy sh => by
  intro ε
  obtain ⟨x, hc, hτ, hn, hm, hp⟩ := sh.margin hy
  have main : ∀ (St W K : Type) (U : Outer (S := F.S) F.R St W K) (D : F.R.Doom (2 ^ (-128 : ℤ))), U.Dooms D → U.Carries →
      (F.systemAt .two U).SimSound Pt.law (fun q n m => ε (q + (n + m) * nv F.S F.R)) := fun St W K U D r c G α RG E X q n m f =>
    (leanEndSound F .two St W K U _ (2 ^ 256) D x ⟨hN, h0⟩ P.inj gr r c hh hc hτ hn hm (by positivity) hs (room_cast P.digest)
      G α RG E X q n m f).trans (add_le_add (terms_two (by positivity) (roundErr_two (S := F.S) P.field P.lines P.bits hg hp)) le_rfl)
  have one : ∀ (St W K : Type) (U : Outer (S := F.S) F.R St W K) (D : F.R.Doom (2 ^ (-128 : ℤ))), U.Dooms D → U.Carries →
      (F.systemAt .two U).Sound Pt.law fun q => ε (q + nv F.S F.R) := fun St W K U D r c => by
    simpa using (main St W K U D r c).sound fun _ => rfl
  exact ⟨fun St W K U D r c => ⟨main St W K U D r c, one St W K U D r c⟩,
    fun h bo a => ⟨main _ _ _ _ _ (fixed_dooms (S := F.S) h a _ bo) (fixed_carries (S := F.S) a),
      one _ _ _ _ _ (fixed_dooms (S := F.S) h a _ bo) (fixed_carries (S := F.S) a)⟩⟩
theorem leanTwoFigures : LeanTwoFigures := fun F b St W K U hN h0 hS hR hD hb hb' ch h1 h2 h3 => by
  have n : F.z.num ≤ F.z.den := by
    rw [h2, h3]; exact (Nat.div_le_self ..).trans (Nat.pow_le_pow_right two_pos (by omega))
  have v : portion ((Ending.two (X := F.X)).Valid fun _ => True) = valid F.G F.z fun _ => True := by
    rw [endValid _ _ _ _ n, valid, min_eq_left n, Nat.card_eq_fintype_card (α := F.G.Chal)]; rfl
  have fig q := leanFigure F.G F.z b 2 q hb hb' two_pos (by omega) (Nat.card_eq_fintype_card.trans ch) h1 h2 h3 hD
  refine ⟨fun a c G RG E B q f => (leanEndComplete F .two St W K U ⟨hN, h0⟩ hS hR a c G RG E B q f).trans (v ▸ fig q),
    fun x a r hU hc ht hs hC Q RQ E B q n hB => (leanEndHides F .two St W K U x a (2 ^ 256) ⟨hN, h0⟩ hU hS hR (hc ▸ trivial) (by omega)
      (by positivity) (hc ▸ hs) (by exact_mod_cast hD.ge) (by exact_mod_cast hC) Q RQ E B q n hB).trans ?_⟩
  have := fig 0
  rw [stall, min_eq_left (Nat.succ_le_of_lt card_pos), Nat.cast_succ, Nat.cast_zero, zero_add, one_mul, ← v, ← endStuck.1] at this
  have z : shared F.co n F.t = 0 := by rw [hc]; rfl
  simp only [z, zero_add]
  gcongr
  exact (mul_le_mul_of_nonneg_left this n.cast_nonneg).trans_eq (mul_one_div ..)
end Vrf.Vole
