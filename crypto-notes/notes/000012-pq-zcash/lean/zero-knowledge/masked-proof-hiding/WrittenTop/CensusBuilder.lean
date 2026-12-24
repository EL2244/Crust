import WrittenTop.TopViewProof
/-! A census gives a builder BdA over ANY table with entries in the symbol field. -/
open Finset Classical
set_option linter.unusedSectionVars false
set_option linter.constructorNameAsVariable false
namespace TowerProofs
open PT AV
open MkT (d1)
variable {K Msg Cell S : Type} [Field K] [Fintype K] [CharP K 2] [Fintype Cell]
namespace MkG
variable {P : Slot K} (Z : MkG K Cell P) (N : Core K Msg Cell S) (dX : S → T3 K) (Rel : S → (ℕ → T2 K) → Prop) (Y : Pre K Cell) (x : S) (p0 : ℕ) {ι : Type}
variable {Z N dX Rel Y x p0} {Fq Mc Ac Rc JR b u X bt rd} {val : Z.La N Y → ι → K}
theorem bdA_ex (z : Z.TZ N Y Fq Mc Ac Rc JR p0) (C : Z.Cen N dX Rel Y x p0 b u X bt rd val) {f} (H : ∀ i, (f : ℕ → K) i ∈ Fq) (m : ∀ i, 128 * N.L0.c.k ≤ i → f i = 0) :
    ∃ D, Z.BdA N dX Y x Fq p0 D ∧ ∀ α i, ∀ c < 32, N.cd (D α i) c = N.cd (f i) c ∨ ∃ w, ∃ k < 128, ∃ j < 2 ^ P.ln, P.pl j (b w) = some (i / 64) ∧ N.sp.ug (u w k) = i % 64 ∧ N.sp.uc (u w k) = c := by
  let hit := fun i c (y : ι × ℕ) => y.2 < 128 ∧ (∃ j < 2 ^ P.ln, P.pl j (b y.1) = some (i / 64)) ∧ N.sp.ug (u y.1 y.2) = i % 64 ∧ N.sp.uc (u y.1 y.2) = c
  let B := fun α i c => if h : ∃ y, hit i c y then bt (val α h.choose.1) h.choose.2 else N.cd (f i) c
  let D := fun α i => ∑ c ∈ range 32, N.TF c * B α i c
  have bB : ∀ α i c, Bit (B α i c) := fun α i c => by simp only [B]; split_ifs; exacts [C.bit.1 _ _, z.tf.2.1 _ _]
  have mD : ∀ α i, D α i ∈ Fq := fun α i => sum_mem fun c l => mul_mem (z.tf.2.2.2.1 c (mem_range.mp l)) (by rcases bB α i c with e | e <;> rw [e]; exacts [zero_mem _, one_mem _])
  have off : ∀ α i, (∀ w, ∀ j < 2 ^ P.ln, P.pl j (b w) ≠ some (i / 64)) → D α i = f i := fun α i n =>
    Eq.trans (sum_congr rfl fun c _ => congrArg _ (dif_neg fun ⟨y, _, ⟨j, l, e⟩, _⟩ => n _ j l e)) (z.tf.2.2.1 _ (H i)).symm
  have dv : ∀ a J, (N.sp.ug a + 64 * J) / 64 = J ∧ (N.sp.ug a + 64 * J) % 64 = N.sp.ug a := fun a J => by have := z.ug a; omega
  have we : ∀ α, N.Y.WE Z.fi N.nJ (N.bits (D α)) (N.bits f) := fun α l I => funext fun n => by
    unfold Sys.wv; cases e : N.Y.pl l _ _ _ _ with | none => rfl | some J => ?_
    simp only [TowerProofs.rd, Core.bits]
    rw [off α _ fun w j a y => by obtain ⟨_, -, k, -, -, -, t⟩ := C.pl w j a; rw [(dv _ _).1, k] at y; cases y; exact t _ _ _ e]
  have un : ∀ j < 2 ^ P.ln, ∀ c < 2 ^ P.no, ∀ a < 2 ^ 11, ∀ J, P.pl j c = some J → ∀ y, hit (N.sp.ug a + 64 * J) (N.sp.uc a) y → c = b y.1 ∧ a = u y.1 y.2 := fun j l c lc a la J e y ⟨y1, ⟨j', l', y2⟩, y3, y4⟩ => by
    obtain ⟨_, -, k, -, t, -⟩ := C.pl y.1 j' l'
    rw [(dv _ _).1, k] at y2; cases y2
    exact ⟨t j l c lc e, (C.sp a la).2 _ (C.inj _ _ y1).2.1 ((dv a J).2 ▸ y3.symm) y4.symm⟩
  have vl : ∀ α, ∀ j < 2 ^ P.ln, ∀ k q, P.val (P.env (dX x) N.nJ (N.bits (D α)) j) k q = (rd k q).elim (P.val (P.env (dX x) N.nJ (N.bits f) j) k q) (val α) := fun α j l k q => by
    rw [Slot.val_eq]
    cases e : rd k q with
    | none =>
      rw [Option.elim_none, Slot.val_eq]
      refine sum_congr rfl fun y n => ?_
      rw [mem_product, mem_range, mem_range] at n; obtain ⟨n1, n2⟩ := n
      unfold Slot.env; cases r : P.pl j y.2 with | none => rfl | some J => ?_
      by_cases h : ∃ v, hit (N.sp.ug y.1 + 64 * J) (N.sp.uc y.1) v
      · obtain ⟨v, h⟩ := h; obtain ⟨a, c⟩ := un j l _ n2 _ n1 J r v h; rw [show P.F k q y.2 y.1 = 0 by rw [a, c]; exact (C.fm k q).2 e _ _ h.1, mul_zero, mul_zero]
      · simp only [TowerProofs.rd, Core.bits, cd_eq z (mD α _) (bB α _) rfl _ (C.sp _ n1).1, B, dif_neg h]
    | some w =>
      obtain ⟨J, lJ, r, -, -, x0, -⟩ := C.pl w j l
      simp only [(C.fm k q).1 w e, mul_sum, Option.elim_some]
      rw [sum_comm, ← C.bit.2 (val α w)]
      refine sum_congr rfl fun i n => ?_
      have n := mem_range.mp n; have t := C.inj w i n
      have h : ∃ v, hit (N.sp.ug (u w i) + 64 * J) (N.sp.uc (u w i)) v := ⟨(w, i), n, ⟨j, l, (dv _ _).1.symm ▸ r⟩, (dv _ _).2.symm, rfl⟩
      have := un j l _ t.1 _ t.2.1 J r _ h.choose_spec
      have := t.2.2 _ _ h.choose_spec.1 this.1 this.2
      rw [sum_eq_single_of_mem (u w i, b w) (by rw [mem_product, mem_range, mem_range]; exact ⟨t.2.1, t.1⟩) fun y _ a => by rw [if_neg fun c => a (Prod.ext c.2 c.1), mul_zero], if_pos ⟨rfl, rfl⟩, mul_comm]
      simp only [Slot.env, r, x0, add_zero, TowerProofs.rd, if_pos lJ, Core.bits, cd_eq z (mD α _) (bB α _) rfl _ (C.sp _ t.2.1).1, B, dif_pos h, ← this.1, ← this.2]
  have gq : ∀ α β, ∀ j < 2 ^ P.ln, ∀ q < 2 ^ P.n, Slot.G (P.val (P.env (dX x) N.nJ (N.bits (D α)) j)) q = Slot.G (P.val (P.env (dX x) N.nJ (N.bits (D β)) j)) q := fun α β j l q lq => by
    simp only [Slot.G, vl _ j l]
    rcases C.row q lq with n | ⟨_, _, _, e0, e1, e2, e, -⟩
    · simp only [n 0 (by omega), n 1 (by omega), n 2 (by omega), Option.elim_none]
    · simp only [e0, e1, e2, Option.elim_some, e, CharTwo.add_self_eq_zero]
  have pd : ∀ α, ∀ j < 2 ^ P.ln, ∀ i : Fin (Z.I1 N Y).length, pa P.n Z.sw (P.val (P.env (dX x) N.nJ (N.bits (D α)) j) 3) (Z.I1 N Y)[i] = α.1 i := fun α j l i => by
    obtain ⟨a, w, e, t⟩ := C.pad i; rw [pa, trunc, if_pos a, vl α j l, e]; exact t α
  refine ⟨D, ⟨
    fun α i => ⟨mD α i, fun l => (off α i fun w j a y => by obtain ⟨_, -, k, t, -⟩ := C.pl w j a; rw [k] at y; cases y; omega).trans (m i l)⟩,
    fun α β => ⟨fun l I => (we α l I).trans (we β l I).symm, (C.rel _ _ fun j l q lq => ⟨gq α β j l q lq, fun e => by rw [vl α j l, vl β j l, e]; rfl⟩).1⟩,
    fun α => pd α 0 (by positivity), fun α δ j l i q lq => ?_⟩, fun α i c l => (Classical.em (∃ y, hit i c y)).symm.imp (fun n => (cd_eq z (mD α i) (bB α i) rfl c l).trans (dif_neg n))
      fun ⟨y, a, ⟨j, lj, e⟩, t⟩ => ⟨y.1, y.2, a, j, lj, e, t⟩⟩
  · have := C.rab α δ i q lq
    rw [vl _ j l, vl _ j l]; cases e : rd i q with
    | none => rw [e] at this; simp only [Option.elim_none, zero_add] at this ⊢; rw [← this, add_zero]
    | some w => rwa [e] at this
end MkG
end TowerProofs
