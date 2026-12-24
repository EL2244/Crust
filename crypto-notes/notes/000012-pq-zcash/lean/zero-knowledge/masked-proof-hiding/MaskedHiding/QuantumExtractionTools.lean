import MaskedHiding.QuantumTreeTools
import MaskedHiding.ClassicalExtractionTools
import MaskedHiding.QuantumExtractorDefs
/-! Extraction beside simulated proofs: tools for quantum adversaries -/
open Finset Classical
noncomputable section
namespace MaskedHiding
open Reproofs Law
section
variable {B Pt Val α β Rq Rc Out σ : Type} [Fintype B]

theorem QAlg.mono {d T C : ℕ} {F : (Pt → Val) → (α → ℝ) → Vec B → ℝ} (h : QAlg d T C F) :
    ∀ d' T' C', d ≤ d' → T ≤ T' → C ≤ C' → QAlg d' T' C' F := by
  induction h with
  | done d T C a => intros; exact .done _ _ _ _
  | call d T C x k _ ih =>
    intro d' T' c' a b h
    obtain ⟨e, rfl⟩ : ∃ e, c' = e + 1 := ⟨c' - 1, by omega⟩
    exact .call _ _ _ _ _ fun y => ih y _ _ _ a b (by omega)
  | coin d T C μ k _ ih => intro d' T' c' a b h; exact .coin _ _ _ _ _ fun y => ih y _ _ _ a b h
  | query d T C Q k _ ih =>
    intro d' T' c' a b h
    obtain ⟨e, rfl⟩ : ∃ e, d' = e + 1 := ⟨d' - 1, by omega⟩
    obtain ⟨e', rfl⟩ : ∃ e, T' = e + Q.s := ⟨T' - Q.s, by omega⟩
    exact .query _ _ _ _ _ (ih _ _ _ (by omega) (by omega) h)
  | meas d T C n M hM k _ ih => intro d' T' c' a b h; exact .meas _ _ _ _ _ hM _ fun y => ih y _ _ _ a b h

theorem OAlg.seqQ {c d T C : ℕ} {F : (Pt → Val) → Law (β × List Pt)} (h : OAlg c F)
    {G : β → (Pt → Val) → (α → ℝ) → Vec B → ℝ} (hG : ∀ a, QAlg d T C (G a)) :
    QAlg d T (C + c) fun H f ψ => (F H).E fun r => G r.1 H f ψ := by
  induction h with
  | done c a => simp only [E_ret]; exact (hG a).mono _ _ _ le_rfl le_rfl (by omega)
  | call c x k _ ih => simp only [E_map]; exact QAlg.call d T (C + c) x _ ih
  | coin c μ k _ ih => simp only [E_bind]; exact QAlg.coin d T (C + c) μ _ ih

theorem Computes.seqQ {c d T C : ℕ} {g : (Pt → Val) → Law β} (h : ∃ F, Computes c F g)
    {G : β → (Pt → Val) → (α → ℝ) → Vec B → ℝ} (hG : ∀ a, QAlg d T C (G a)) :
    QAlg d T (C + c) fun H f ψ => (g H).E fun r => G r H f ψ := by
  obtain ⟨F, h⟩ := h
  simp only [← h.2, E_map]; exact h.1.seqQ hG

def Qry.via (lk : Pt → Val → Val) (Q : Qry B Pt Val) : Qry B Pt Val where
  s := Q.s
  pts := Q.pts
  act h := Q.act fun p => lk p (h p)
  len := Q.len
  loc h h' b e := Q.loc _ _ b fun x m => by rw [e x m]

theorem composeQ (lk : σ → Pt → Val → Val) (Sim : (Pt → Val) → σ → Rq → Law (Rc × σ)) {c c' : ℕ}
    (hS : ∀ s q, ∃ F, Computes c F fun H => Sim H s q) (fin : (Pt → Val) → Out → σ → α)
    (hV : ∀ o s, ∃ F, Computes c' F fun H => ret (fin H o s)) (A : QAdv B Pt Val Rq Rc Out) :
    ∀ d T C N s, A.Total d T C N → QAlg d T (C + N * c + c') fun H f ψ =>
      A.val (fun s p => lk s p (H p)) (fun s _ => s) (Sim H) (fun o s => f (fin H o s)) s ψ := by
  unfold QAdv.Total
  induction A with
  | done o =>
    intro d T C N s _
    have := Computes.seqQ (hV o s) fun a => QAlg.done (B := B) d T (C + N * c) a
    simpa only [E_ret, QAdv.val] using this
  | call x k ih =>
    intro d T C N s ⟨C', e, b⟩
    exact (QAlg.call _ _ _ x _ fun y => ih (lk s x y) d T C' N s (b _)).mono _ _ _ le_rfl le_rfl
      (by simp at e; omega)
  | req q k ih =>
    intro d T C N s ⟨N', e, b⟩
    refine (Computes.seqQ (hS s q) fun a => ih a.1 d T C N' a.2 (b _)).mono _ _ _ le_rfl le_rfl ?_
    have := Nat.mul_le_mul_right c e
    simp only [if_true, Nat.add_mul] at this; omega
  | query Q k ih =>
    intro d T C N s ⟨d', T', e1, e2, b⟩
    exact (QAlg.query _ _ _ (Q.via (lk s)) _ (ih d' T' C N s b)).mono _ _ _ (by simpa using e1)
      (by simpa [Qry.via] using e2) le_rfl
  | meas n M hM k ih =>
    intro d T C N s b
    exact QAlg.meas _ _ _ n M hM _ fun i => ih i d T C N s (b i)
end

variable {B X P0 Pf Id Val Nn Sn St Wd Rc : Type} [Fintype B] [LinearOrder Nn] {W Ω Msg J A V Z : X → Type}
  [∀ x, AddCommGroup (A x)] [∀ x, AddCommGroup (V x)] [∀ x, Fintype (J x)]
  {I : ∀ x, Iop (W x) (Ω x) (Msg x) Val Nn Sn St (J x) (A x) (V x)}
  {K : (P0 → Val) → ∀ x, Hsh (Msg x) Val Nn St Wd (J x) (A x) (V x) (Z x) Rc}
  {Vf : (P0 → Val) → X → Pf → Ver Val Nn Wd}
  {nxt : Val → St} {ι : (P0 → Val) → X → Id} {fst : (P0 → Val) → X → Wd → Prop}

theorem rdH_lk (H : Pts P0 St Wd Sn Nn → Val) (L) : rdH H L = fun p => rdH (fun _ => H p) L p := by
  funext p
  rcases p with p | ⟨x, ν⟩
  · rfl
  · simp only [rdH, vw]; cases L x <;> simp [Function.update_apply]

theorem accept_HQ [Finite Val] (hc : Chains I K Vf nxt ι fst)
    {Pe Ans : Type} (𝒜 : QAdv B Pe Ans X Rc (X × Pf)) (H) (rd) (ψ) :
    𝒜.val rd (fun s _ => s) (simL I K H) (fun o s =>
      if (Acc I K Vf (rdH H s.1.1) o ∧ o.1 ∉ s.2) ∧ ¬ Acc I K Vf H o then 1 else 0) ((fun _ => none, []), []) ψ
    ≤ 𝒜.val rd (fun s _ => s) (simL I K H) (fun o s =>
      if Col I K Vf nxt ι H o s then 1 else 0) ((fun _ => none, []), []) ψ := by
  refine le_trans (le_of_eq ?_) (QAdv.val_mono _ _ _ (f := fun o s => if ((Acc I K Vf (rdH H s.1.1) o ∧ o.1 ∉ s.2)
    ∧ ¬ Acc I K Vf H o) ∧ Col I K Vf nxt ι H o s then 1 else 0) (fun o s => ?_) _ _ _)
  · refine QAdv.val_sim (fun s : Log X Val Nn Sn St Wd => s) (fun s => ∀ Q S, ¬ CQ nxt ι H Q S →
      (∀ p ∈ s.1.2, Q p) → (∀ x ∈ s.2, x ∈ S) → Wr I K nxt fst H Q s.2 s.1.1) (fun _ _ => ?_)
      (fun _ _ i => ⟨?_, ?_⟩) (fun s q i => ⟨?_, fun a m Q S nc => ?_⟩) (fun o s i => ?_) 𝒜
      ((fun _ => none, []), []) ψ fun _ _ _ _ _ p h => (h rfl).elim
    · rfl
    · rfl
    · exact i
    · exact map_id' _
    · exact simL_inv hc nc s q a (i Q S nc) m
    · refine if_congr ⟨fun h => ⟨h, ?_⟩, And.left⟩ rfl rfl
      by_contra nc
      have w := i _ _ nc (fun p h => Or.inl h) fun x h => List.mem_cons_of_mem _ h
      have := (ver_same hc nc (fun x h => List.mem_cons_of_mem _ h) w o (by simp) h.1.2
        (fun j h => Or.inr ⟨j, h, rfl⟩) _ le_rfl).1
      apply h.2; have acc := h.1.1; unfold Acc at acc ⊢; rw [← this]; exact acc
  · split_ifs with a b
    · exact le_rfl
    · exact (b a.2).elim
    · norm_num
    · exact le_rfl
end MaskedHiding
