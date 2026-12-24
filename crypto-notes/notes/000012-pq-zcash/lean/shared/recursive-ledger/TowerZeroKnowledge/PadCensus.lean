import TowerZeroKnowledge.ListPhaseHiding
/-! The builder hypothesis Bd from a census of forms and places: an honest table with any pads can be rewritten with all pads. -/
open Finset Classical
set_option linter.unusedSectionVars false
set_option linter.constructorNameAsVariable false
namespace TowerProofs
open PT AV
open MkT (d1)
variable {K Msg Cell S : Type} [Field K] [Fintype K] [CharP K 2] [Fintype Cell]
namespace MkG
variable {P : Slot K} (Z : MkG K Cell P) (N : Core K Msg Cell S) (dX : S → T3 K) (Rel : S → (ℕ → T2 K) → Prop) (Y : Pre K Cell) (x : S) (p0 : ℕ) {ι : Type}
/-- free words w : ι; bit i of w sits at bit u w i of block b w in every client; rd k q = the free word that form k of slot q is, if any -/
structure Cen (b : ι → ℕ) (u : ι → ℕ → ℕ) (X : ℕ → K) (bt : K → ℕ → K) (rd : ℕ → ℕ → Option ι) (val : Z.La N Y → ι → K) : Prop where
  bit : (∀ a i, Bit (bt a i)) ∧ ∀ a, ∑ i ∈ range 128, X i * bt a i = a
  inj : ∀ w, ∀ i < 128, b w < 2 ^ P.no ∧ u w i < 2 ^ 11 ∧ ∀ w', ∀ i' < 128, b w = b w' → u w i = u w' i' → w = w' ∧ i = i'
  sp : ∀ a < 2 ^ 11, N.sp.uc a < 32 ∧ ∀ a' < 2 ^ 11, N.sp.ug a = N.sp.ug a' → N.sp.uc a = N.sp.uc a' → a = a'
  pl : ∀ w, ∀ j < 2 ^ P.ln, ∃ J < 2 ^ N.nJ, P.pl j (b w) = some J ∧ J < 2 * N.L0.c.k ∧ (∀ j' < 2 ^ P.ln, ∀ c < 2 ^ P.no, P.pl j' c = some J → c = b w) ∧ (∀ a, dX x j (b w) a = 0) ∧
    ∀ l I n, N.Y.pl l (Z.fi I).1 (Z.fi I).2.1 (Z.fi I).2.2 n ≠ some J
  /-- a form is one free word under the identity, or reads none -/
  fm : ∀ k q, (∀ w, rd k q = some w → ∀ c a, P.F k q c a = ∑ i ∈ range 128, if c = b w ∧ a = u w i then X i else 0) ∧ (rd k q = none → ∀ w, ∀ i < 128, P.F k q (b w) (u w i) = 0)
  /-- slots that read free words in a, b, c are product rows, true for the values written -/
  row : ∀ q < 2 ^ P.n, (∀ k < 3, rd k q = none) ∨ ∃ a b c, rd 0 q = some a ∧ rd 1 q = some b ∧ rd 2 q = some c ∧ (∀ α, val α c = val α a * val α b) ∧ ∃ q' < 2 ^ P.n, ∀ p < 2 ^ P.n, Z.Mx q' p = if p = q then 1 else 0
  pad : ∀ j : Fin (Z.I1 N Y).length, Z.sw (Z.I1 N Y)[j] < 2 ^ P.n ∧ ∃ w, rd 3 (Z.sw (Z.I1 N Y)[j]) = some w ∧ ∀ α, val α w = α.1 j
  rab : ∀ α δ, ∀ i : Fin 2, ∀ q < 2 ^ P.n, (rd i q).elim 0 (val (α + (0, δ))) = (rd i q).elim 0 (val α) + if q = p0 then δ i else 0
  /-- the list phase reads no free word -/
  rel : ∀ V V' : ℕ → T2 K, (∀ j < 2 ^ P.ln, ∀ q < 2 ^ P.n, Slot.G (V j) q = Slot.G (V' j) q ∧ (rd 3 q = none → V j 3 q = V' j 3 q)) → Y.E V V' ∧ (Rel x V → Rel x V')
variable {Z N dX Rel Y x p0} {Fq Mc Ac Rc JR b u X bt rd} {val : Z.La N Y → ι → K}
/-- the builder, with the value that each client reads in each free word -/
theorem bd_val (z : Z.TZ N Y Fq Mc Ac Rc JR p0) (C : Z.Cen N dX Rel Y x p0 b u X bt rd val) {f} (H : Z.Hon N dX Rel Y x f) (m : ∀ i, 128 * N.L0.c.k ≤ i → f i = 0) :
    ∃ D, Z.Bd N dX Rel Y x Fq p0 D ∧ (∀ α i, ∀ c < 32, N.cd (D α i) c = N.cd (f i) c ∨ ∃ w, ∃ k < 128, ∃ j < 2 ^ P.ln, P.pl j (b w) = some (i / 64) ∧ N.sp.ug (u w k) = i % 64 ∧ N.sp.uc (u w k) = c) ∧
      ∀ α, ∀ j < 2 ^ P.ln, ∀ k q w, rd k q = some w → P.val (P.env (dX x) N.nJ (N.bits (D α)) j) k q = val α w := by
  let hit := fun i c (y : ι × ℕ) => y.2 < 128 ∧ (∃ j < 2 ^ P.ln, P.pl j (b y.1) = some (i / 64)) ∧ N.sp.ug (u y.1 y.2) = i % 64 ∧ N.sp.uc (u y.1 y.2) = c
  let B := fun α i c => if h : ∃ y, hit i c y then bt (val α h.choose.1) h.choose.2 else N.cd (f i) c
  let D := fun α i => ∑ c ∈ range 32, N.TF c * B α i c
  have bB : ∀ α i c, Bit (B α i c) := fun α i c => by simp only [B]; split_ifs; exacts [C.bit.1 _ _, z.tf.2.1 _ _]
  have mD : ∀ α i, D α i ∈ Fq := fun α i => sum_mem fun c l => mul_mem (z.tf.2.2.2.1 c (mem_range.mp l)) (by rcases bB α i c with e | e <;> rw [e]; exacts [zero_mem _, one_mem _])
  have off : ∀ α i, (∀ w, ∀ j < 2 ^ P.ln, P.pl j (b w) ≠ some (i / 64)) → D α i = f i := fun α i n =>
    Eq.trans (sum_congr rfl fun c _ => congrArg _ (dif_neg fun ⟨y, _, ⟨j, l, e⟩, _⟩ => n _ j l e)) (H.sym i).symm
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
  have gq : ∀ α, ∀ j < 2 ^ P.ln, ∀ q < 2 ^ P.n, Slot.G (P.val (P.env (dX x) N.nJ (N.bits f) j)) q = Slot.G (P.val (P.env (dX x) N.nJ (N.bits (D α)) j)) q := fun α j l q lq => by
    simp only [Slot.G, vl α j l]
    rcases C.row q lq with n | ⟨_, _, _, e0, e1, e2, e, q', l', t⟩
    · simp only [n 0 (by omega), n 1 (by omega), n 2 (by omega), Option.elim_none]
    · have := H.top.1 j l q' l'
      rw [Slot.Rg, sum_congr rfl fun p a => by rw [t p (mem_range.mp a), ite_mul, one_mul, zero_mul], sum_ite_eq', if_pos (mem_range.mpr lq)] at this
      simp only [this, e0, e1, e2, Option.elim_some, e, CharTwo.add_self_eq_zero]
  have pd : ∀ α, ∀ j < 2 ^ P.ln, ∀ i : Fin (Z.I1 N Y).length, pa P.n Z.sw (P.val (P.env (dX x) N.nJ (N.bits (D α)) j) 3) (Z.I1 N Y)[i] = α.1 i := fun α j l i => by
    obtain ⟨a, w, e, t⟩ := C.pad i; rw [pa, trunc, if_pos a, vl α j l, e]; exact t α
  refine ⟨D, ⟨fun α => ⟨by simp only [Sys.low_eq (ni := Z.ni) (we α)]; exact H.lay, ⟨fun j l q lq => Eq.trans (sum_congr rfl fun p a => congrArg _ (gq α j l p (mem_range.mp a)).symm) (H.top.1 j l q lq),
      (C.rel _ _ fun j l q lq => ⟨gq α j l q lq, fun e => by rw [vl α j l, e]; rfl⟩).2 H.top.2⟩, fun j l i a => ?_, fun i => z.tf.2.2.1 _ (mD α i)⟩,
    fun α i => ⟨mD α i, fun l => (off α i fun w j a y => by obtain ⟨_, -, k, t, -⟩ := C.pl w j a; rw [k] at y; cases y; omega).trans (m i l)⟩,
    fun α β => ⟨fun l I => (we α l I).trans (we β l I).symm, (C.rel _ _ fun j l q lq => ⟨(gq α j l q lq).symm.trans (gq β j l q lq), fun e => by rw [vl α j l, vl β j l, e]; rfl⟩).1⟩,
    fun α => pd α 0 (by positivity), fun α δ j l i q lq => ?_⟩, fun α i c l => (Classical.em (∃ y, hit i c y)).symm.imp (fun n => (cd_eq z (mD α i) (bB α i) rfl c l).trans (dif_neg n))
      fun ⟨y, a, ⟨j, lj, e⟩, t⟩ => ⟨y.1, y.2, a, j, lj, e, t⟩, fun α j l k q w e => by rw [vl α j l, e]; rfl⟩
  · obtain ⟨k, lk, rfl⟩ := List.getElem_of_mem a; exact (pd α j l ⟨k, lk⟩).trans (pd α 0 (by positivity) ⟨k, lk⟩).symm
  · have := C.rab α δ i q lq
    rw [vl _ j l, vl _ j l]; cases e : rd i q with
    | none => rw [e] at this; simp only [Option.elim_none, zero_add] at this ⊢; rw [← this, add_zero]
    | some w => rwa [e] at this
theorem bd_ex (z : Z.TZ N Y Fq Mc Ac Rc JR p0) (C : Z.Cen N dX Rel Y x p0 b u X bt rd val) {f} (H : Z.Hon N dX Rel Y x f) (m : ∀ i, 128 * N.L0.c.k ≤ i → f i = 0) :
    ∃ D, Z.Bd N dX Rel Y x Fq p0 D ∧ ∀ α i, ∀ c < 32, N.cd (D α i) c = N.cd (f i) c ∨ ∃ w, ∃ k < 128, ∃ j < 2 ^ P.ln, P.pl j (b w) = some (i / 64) ∧ N.sp.ug (u w k) = i % 64 ∧ N.sp.uc (u w k) = c :=
  (bd_val z C H m).imp fun _ h => ⟨h.1, h.2.1⟩
end MkG
#print axioms MkG.bd_ex
end TowerProofs
