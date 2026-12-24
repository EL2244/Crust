import Reproof.AccumulationCheck
/-! Encoding keeps round-by-round errors; formal degree; total gates. -/
open Finset Classical
noncomputable section
namespace Reproofs
open Law

theorem encode_preserves_rbr {X W Msg C J A V : Type} [AddCommGroup A] [AddCommGroup V] [Finite C] [Nonempty C]
    {R : X → W → Prop} {Acc : X → List ((Msg × (J → A)) × C) → Prop} {Ext ε} (h : RBR R Acc Ext ε) :
    RBR (Mv := EncMove Msg J A V) R (fun x tr => Acc x (decode tr)) (fun x tr => Ext x (decode tr)) ε := by
  obtain ⟨Bad, h1, h2⟩ := h
  let dm : List (EncMove Msg J A V × C) → EncMove Msg J A V → Msg × (J → A) := fun tr mv =>
    (mv.1.2.2, fun j => (mv.2 j).1 - (tr.getLast?.elim mv.1.1 fun e => e.1.1.1) (mv.2 j).2 - mv.1.2.1)
  have e : ∀ e tr, decode (e :: tr) = (dm tr e.1, e.2) :: decode tr := fun e tr => by
    cases tr with
    | nil => rfl
    | cons a tr => simp [decode, dm, List.getLast?_eq_some_getLast]
  refine ⟨fun x tr mv => Bad x (decode tr) (dm tr mv), fun x tr mv => ?_, fun x tr a b => h2 x _ a ?_⟩
  · simpa [decode] using h1 x (decode tr) (dm tr mv)
  · clear a
    induction tr with
    | nil => trivial
    | cons f tr ih => rw [e]; exact ⟨b.1, ih b.2⟩

theorem multiAffine_of_degree {F : Type} [Field F] {n : ℕ} (p : MvPolynomial (Fin n) F)
    (h : ∀ i, p.degreeOf i ≤ 1) : MultiAffine fun ρ => MvPolynomial.eval ρ p := by
  intro ρ i t
  simp only [MvPolynomial.eval_eq', mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun m hm => ?_
  have e : ∀ s : F, ∏ j, Function.update ρ i s j ^ m j = s ^ m i * ∏ j ∈ univ.erase i, ρ j ^ m j :=
    fun s => by
      rw [← mul_prod_erase _ _ (mem_univ i), Function.update_self]
      congr 1
      exact prod_congr rfl fun j hj => by rw [Function.update_of_ne (ne_of_mem_erase hj)]
  have := (MvPolynomial.monomial_le_degreeOf i hm).trans (h i)
  simp only [e]
  interval_cases m i <;> ring

theorem rows_iff {F : Type} (inp : List F) : ∀ gs ws, RowsHold inp gs ws ↔ ws = wiresOf inp gs
  | [], _ => Iff.rfl
  | _ :: _, [] => by simp [RowsHold, wiresOf]
  | g :: gs, w :: ws => by
    simp only [RowsHold, wiresOf, g.total, rows_iff inp gs, List.cons.injEq]
    exact and_congr_left fun e => by rw [e]

theorem accV_iff {F : Type} [Field F] (G : List (F × F) → F) (y : F) : ∀ n U η ρ ms hist Γ,
    accV G y n U η ρ ms hist Γ ↔ (∀ i, ρ i = G (sofar ms i ++ hist) + η i) ∧ y * U ρ = gamEnd ρ ms Γ
  | 0, _, _, _, _, _, _ => by simp [accV, gamEnd]
  | n + 1, U, η, ρ, ms, hist, Γ => by
    simp only [accV, accV_iff G y n, Fin.forall_fin_succ, and_assoc, fix, Fin.cons_self_tail]
    simp [sofar, gamEnd, List.ofFn_succ, Fin.tail_def]

theorem Circuit.rstar_iff {F X P Dt CW D A' V' Z Sl Cl : Type} [Field F] [AddCommGroup A']
    [AddCommGroup V'] {n n'' : ℕ} (c : Circuit F X P Dt CW D A' V' Z Sl Cl n n'') (b : c.LastBlock)
    (st a ws) : c.Rstar b st (a, ws) ↔ ws = wiresOf (b.inp st a) b.gs ∧ c.Holds st a := by
  obtain ⟨h1, h2, h3⟩ := b.computes st a
  simp only [Circuit.Rstar, Circuit.Holds, rows_iff, accV_iff, List.append_nil]
  constructor
  · rintro ⟨p, q, rfl, r⟩; simp only [h1, h2, h3] at r; exact ⟨rfl, p, q, r⟩
  · rintro ⟨rfl, p, q, r⟩; simp only [h1, h2, h3]; exact ⟨p, q, trivial, r⟩
end Reproofs
