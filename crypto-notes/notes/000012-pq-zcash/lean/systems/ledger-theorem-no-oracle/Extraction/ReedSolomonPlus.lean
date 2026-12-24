import Extraction.ReedSolomon
import Extraction.LastFork
/-! The Reed–Solomon IOP has (CK+) with lead k. -/
open Finset BigOperators Classical Polynomial
namespace TapeTheorems.RS
variable {F Row Inst Chal : Type} [Field F] [Fintype Row] [Fintype Chal] (C : RS F Row Inst Chal)

/-- The rows P have degree below k and agree with k more of the columns than they disagree with. -/
def Leads (cols : List (ℕ × (Row → F))) (P : Row → F[X]) : Prop :=
  (∀ j, (P j).degree < C.k) ∧ C.k + cols.countP (fun e => ¬ e.2 = fun j => (P j).eval (C.z e.1)) ≤
    cols.countP fun e => e.2 = fun j => (P j).eval (C.z e.1)
/-- Unique decoding: the rows that lead, if there are any. -/
noncomputable def decPlus (cols : List (ℕ × (Row → F))) : Row → F[X] := if h : ∃ P, C.Leads cols P then h.choose else 0
theorem count_or {α : Type} {p q r : α → Bool} (h : ∀ e, p e → q e ∨ r e) (l : List α) :
    l.countP p ≤ l.countP q + l.countP r := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have := h a
    simp only [List.countP_cons]
    split_ifs <;> first | omega | simp_all
theorem leads_unique {cols : List (ℕ × (Row → F))} (nd : (cols.map (·.1)).Nodup) (sub : ∀ e ∈ cols, e.1 ∈ range C.ℓ) {P P'}
    (h : C.Leads cols P) (h' : C.Leads cols P') : P = P' := by
  let p := fun (P : Row → F[X]) (e : ℕ × (Row → F)) => e.2 = fun j => (P j).eval (C.z e.1)
  have big : C.k ≤ cols.countP fun e => p P e ∧ p P' e := by
    have a := h.2.trans (count_or (q := fun e => p P e ∧ p P' e) (r := fun e => ¬ e.2 = fun j => (P' j).eval (C.z e.1))
      (fun e => by simp only [p, decide_eq_true_eq]; tauto) cols)
    have a' := h'.2.trans (count_or (q := fun e => p P e ∧ p P' e) (r := fun e => ¬ e.2 = fun j => (P j).eval (C.z e.1))
      (fun e => by simp only [p, decide_eq_true_eq]; tauto) cols)
    omega
  let G := ((cols.filter fun e => p P e ∧ p P' e).map (·.1)).toFinset
  have card : C.k ≤ #G := by
    rw [List.toFinset_card_of_nodup (nd.sublist (List.filter_sublist.map _)), List.length_map, ← List.countP_eq_length_filter]
    exact big
  have mem : ∀ x ∈ G, x ∈ range C.ℓ ∧ ∀ j, (P j).eval (C.z x) = (P' j).eval (C.z x) := fun x hx => by
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
    obtain ⟨he, pp⟩ := List.mem_filter.mp he
    have pp := of_decide_eq_true pp
    exact ⟨sub e he, congrFun (pp.1.symm.trans pp.2)⟩
  exact funext fun j => eq_of_degrees_lt_of_eval_index_eq G (C.z_inj.mono fun x hx => mem_coe.mpr (mem x hx).1)
    (deg_lt (h.1 j) card) (deg_lt (h'.1 j) card) fun x hx => (mem x hx).2 j

/-- (CK+) with Δ = k, in the form of the field CK of Plus. -/
theorem ck_plus (X : Inst) (f : ℕ → Row → F) (c : List (Chal × F[X])) (hl : c.length = C.iop.last) (hg : Good (C.iop.B X f) c)
    (h : C.iop.ε C.iop.last < (C.iop.law C.iop.last).P fun ρ => C.iop.V X c ρ f) (cols : List (ℕ × (Row → F)))
    (nd : (cols.map (·.1)).Nodup) (adm : ∀ e ∈ cols, ∃ ρ g, C.iop.V X c ρ g ∧ e.1 ∈ C.iop.pos ρ ∧ g e.1 = e.2)
    (lead : C.k + cols.countP (fun e => ¬ e.2 = f e.1) ≤ cols.countP fun e => e.2 = f e.1) : C.iop.R X (C.decPlus cols) := by
  have enc := C.iop.CK X f c hl hg _ Subset.rfl (h.trans_le (Law.P_mono _ fun ρ v => ⟨C.pos_sub ρ, v⟩))
  obtain ⟨e', e, rfl⟩ := List.length_eq_two.mp hl
  change C.Enc X (C.Dec X [e', e] _) at enc
  simp only [Dec] at enc
  generalize hG : ({p ∈ range C.ℓ | ∃ col, (if p ∈ range C.iop.ℓ then some (f p) else none) = some col ∧
    C.Fits X e e' p col} : Finset ℕ) = G at enc
  have mem : ∀ p, p ∈ G ↔ p ∈ range C.ℓ ∧ C.Fits X e e' p (f p) := fun p => by
    rw [← hG, mem_filter]
    exact and_congr_right fun hp => by simp [show p ∈ range C.iop.ℓ from hp]
  obtain ⟨ρ, d2, -⟩ : ∃ ρ, C.V X [e', e] ρ f := by
    by_contra hn
    exact absurd ((Law.P_mono _ fun ρ h => hn ⟨ρ, h⟩).trans ((Law.P_false _).trans_le (C.ε0 2))) (not_le.mpr h)
  have big : C.a ≤ #G := by
    by_contra hs
    refine absurd ((Law.P_mono _ ?_).trans (C.cov G (fun p hp => ((mem p).mp hp).1) (not_le.mp hs))) (not_le.mpr h)
    exact fun ρ v p hp => (mem p).mpr ⟨C.pos_sub ρ hp, v.2.2.2 p hp⟩
  have ag : G ⊆ C.agree f e := fun p hp => mem_filter.mpr ⟨((mem p).mp hp).1, ((mem p).mp hp).2.1⟩
  have : ∀ j, ∃ g : F[X], g.degree < C.k ∧ ∀ p ∈ C.agree f e, g.eval (C.z p) = f p j := fun j => by
    by_contra hn
    exact hg.2.1 ⟨_, filter_subset _ _, big.trans (card_le_card ag), ⟨e.2, d2, fun p hp => (mem_filter.mp hp).2⟩, j, hn⟩
  choose P hP using this
  have sub : ∀ x ∈ cols, x.1 ∈ range C.ℓ := fun x hx => by obtain ⟨ρ, -, -, hp, -⟩ := adm x hx; exact C.pos_sub ρ hp
  have good : ∀ x ∈ cols, x.2 = f x.1 → x.2 = fun j => (P j).eval (C.z x.1) := fun x hx ex => by
    obtain ⟨ρ, g, v, hp, eg⟩ := adm x hx
    have fit := (v.2.2.2 _ hp).1
    rw [eg, ex] at fit
    exact ex.trans (funext fun j => ((hP j).2 _ (mem_filter.mpr ⟨sub x hx, fit⟩)).symm)
  have l : C.Leads cols P := ⟨fun j => (hP j).1, le_trans (add_le_add le_rfl (List.countP_mono_left fun x hx h => by
      simpa using fun ex => of_decide_eq_true h (good x hx ex))) (lead.trans (List.countP_mono_left fun x hx h => by
      simpa using good x hx (of_decide_eq_true h)))⟩
  have ex : ∃ P, C.Leads cols P := ⟨P, l⟩
  rw [decPlus, dif_pos ex, C.leads_unique nd sub ex.choose_spec l]
  refine (congrArg (C.Enc X) (funext fun j => ?_)).mpr enc
  obtain ⟨k1, k2⟩ := C.keep_spec G
  refine Lagrange.eq_interpolate_of_eval_eq _ (C.z_inj.mono fun p hp => mem_coe.mpr ((mem p).mp (k1 hp)).1)
    (deg_lt (hP j).1 (k2 (C.hk.trans (C.ha.trans big)))) fun p hp => ?_
  simp [show p ∈ range C.iop.ℓ from ((mem p).mp (k1 hp)).1, (hP j).2 p (ag (k1 hp))]
end TapeTheorems.RS
