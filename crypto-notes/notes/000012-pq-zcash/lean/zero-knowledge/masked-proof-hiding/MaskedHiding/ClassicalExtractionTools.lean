import MaskedHiding.SeedHops
import MaskedHiding.OracleAlgorithmDefs
/-! Extraction beside simulated proofs: tools for classical adversaries -/
open Finset Classical
noncomputable section
namespace MaskedHiding
open Reproofs Law Adv

section alg
variable {Pt Val α β Rq Rc Out σ σ' : Type}
theorem OAlg.mono {c : ℕ} {F : (Pt → Val) → Law (α × List Pt)} (h : OAlg c F) : ∀ c', c ≤ c' → OAlg c' F := by
  induction h with
  | done c a => intro c' _; exact .done _ _
  | call c x k _ ih =>
    intro c' h
    obtain ⟨e, rfl⟩ : ∃ e, c' = e + 1 := ⟨c' - 1, by omega⟩
    exact .call _ _ _ fun y => ih y _ (by omega)
  | coin c μ k _ ih => intro c' h; exact .coin _ _ _ fun b => ih b _ h

theorem OAlg.seq {c c' : ℕ} {F : (Pt → Val) → Law (α × List Pt)} (h : OAlg c F)
    {G : α → (Pt → Val) → Law (β × List Pt)} (hG : ∀ a, OAlg c' (G a)) :
    OAlg (c' + c) fun H => (F H).bind fun r => (G r.1 H).map fun r' => (r'.1, r.2 ++ r'.2) := by
  induction h with
  | done c a =>
    convert (hG a).mono (c' + c) (by omega) using 2 with H
    exact ext_E fun f => by simp
  | call c x k _ ih =>
    convert OAlg.call (c' + c) x _ ih using 2 with H
    exact ext_E fun f => by simp
  | coin c μ k _ ih =>
    convert OAlg.coin (c' + c) μ _ ih using 2 with H
    exact ext_E fun f => by simp

theorem OAlg.out {c : ℕ} {F : (Pt → Val) → Law (α × List Pt)} (h : OAlg c F) (g : α → β) :
    OAlg c fun H => (F H).map fun r => (g r.1, r.2) := by
  convert h.seq (c' := 0) fun a => OAlg.done 0 (g a) using 2 with H
  · simp
  · exact ext_E fun f => by simp

theorem compose (rd : (Pt → Val) → σ → Pt → Val) (lk : σ → Pt → Val → Val)
    (hrd : ∀ H s p, rd H s p = lk s p (H p)) (Sim : (Pt → Val) → σ → Rq → Law (Rc × σ)) {c : ℕ}
    (hS : ∀ s q, ∃ F, Computes c F fun H => Sim H s q) (A : Adv Pt Val Rq Rc Out) :
    ∀ C N s, A.Calls C → A.Reqs N → ∃ F, Computes (C + N * c) F fun H => A.playS (rd H) (Sim H) s := by
  induction A with
  | done o => intro C N s _ _; exact ⟨_, .done _ (o, s), fun H => ext_E fun f => by simp [playS]⟩
  | call x k ih =>
    intro C N s hC hN
    choose F hF using fun y => ih (lk s x y) _ N s (hC.2 _) (hN _)
    refine ⟨_, (OAlg.call _ x F fun y => (hF y).1).mono _ (by have := hC.1; omega), fun H => ?_⟩
    simp only [playS, hrd, Reproofs.map_map]
    exact (hF (H x)).2 H
  | req q k ih =>
    intro C N s hC hN
    obtain ⟨F0, h0⟩ := hS s q
    choose F hF using fun a : Rc × σ => ih a.1 C _ a.2 (hC _) (hN.2 _)
    refine ⟨_, (h0.1.seq fun a => (hF a).1).mono _ ?_, fun H => ext_E fun f => ?_⟩
    · obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by have := hN.1; omega⟩
      simp only [Nat.add_sub_cancel, Nat.add_mul]; omega
    · have a := h0.2 H
      have b := fun a => (hF a).2 H
      simp only [] at a b
      simp only [playS, ← a, ← b, E_bind, E_map]

theorem playS_inv (rd : σ → Pt → Val) (O : σ → Rq → Law (Rc × σ)) (Inv : σ → Prop)
    (h : ∀ s q a, Inv s → (O s q).w a ≠ 0 → Inv a.2) (A : Adv Pt Val Rq Rc Out) :
    ∀ s r, Inv s → (A.playS rd O s).w r ≠ 0 → Inv r.2 := by
  induction A with
  | done o => intro s r i m; rw [← supp_ret m]; exact i
  | call x k ih => intro s r i m; exact ih _ s r i m
  | req q k ih =>
    intro s r i m
    obtain ⟨a, m1, m2⟩ := supp_bind m
    exact ih _ _ r (h s q a i m1) m2

theorem playS_proj (π : σ' → σ) (rd : σ → Pt → Val) (O : σ → Rq → Law (Rc × σ))
    (O' : σ' → Rq → Law (Rc × σ')) (h : ∀ s q, (O' s q).map (fun a => (a.1, π a.2)) = O (π s) q)
    (A : Adv Pt Val Rq Rc Out) : ∀ s,
    (A.playS (fun s => rd (π s)) O' s).map (fun r => (r.1, π r.2)) = A.playS rd O (π s) := by
  induction A with
  | done o => intro s; exact ext_E fun f => by simp [playS]
  | call x k ih => intro s; exact ih _ s
  | req q k ih => intro s; exact ext_E fun f => by simp only [playS, ← h, ← ih, E_bind, E_map]

theorem w_map_ne {μ : Law α} (g : α → β) {a : α} (h : μ.w a ≠ 0) : (μ.map g).w (g a) ≠ 0 := by
  rw [w_map]
  have := μ.w_le_E a (f := fun b => if g b = g a then (1:ℝ) else 0) fun b => by split_ifs <;> norm_num
  have p := μ.w_pos h
  simp only [if_true, mul_one] at this
  refine ne_of_gt (lt_of_lt_of_le p ?_)
  exact this.trans (le_of_eq (E_congr _ fun b => by congr))

variable {τ τ' An : Type}
theorem loop_invS (F : τ → List An → τ × Option An) (ok : List An → Prop) (n : ℕ)
    (Pd : τ → List An → Prop) (Fn : τ → Prop) (h1 : ∀ t as, Pd t as → Fn t)
    (st : ∀ t as, as.length < n → Pd t as →
      Fn (F t as).1 ∧ ∀ a, (F t as).2 = some a → Pd (F t as).1 (a :: as)) :
    ∀ k t as, as.length + k = n → Pd t as → Fn (loop F ok k t as).1
  | 0, t, as, _, h => h1 t as h
  | k + 1, t, as, e, h => by
    have := st t as (by omega) h
    simp only [loop]
    cases c : (F t as).2 with
    | none => exact this.1
    | some a =>
      simp only [Option.elim_some]
      split_ifs
      · exact loop_invS F ok n Pd Fn h1 st k _ _ (by simp; omega) (this.2 a c)
      · exact this.1

theorem loop_proj (π : τ' → τ) (F : τ → List An → τ × Option An) (F' : τ' → List An → τ' × Option An)
    (ok : List An → Prop) (h : ∀ t as, F (π t) as = (π (F' t as).1, (F' t as).2)) :
    ∀ k t as, loop F ok k (π t) as = (π (loop F' ok k t as).1, (loop F' ok k t as).2)
  | 0, t, as => rfl
  | k + 1, t, as => by
    simp only [loop, h]
    cases c : (F' t as).2 with
    | none => rfl
    | some a =>
      simp only [Option.elim_some]
      split_ifs
      · exact loop_proj π F F' ok h k _ _
      · rfl
end alg

variable {X P0 Pf Id Val Nn Sn St Wd Rc : Type} [LinearOrder Nn] {W Ω Msg J A V Z : X → Type}
  [∀ x, AddCommGroup (A x)] [∀ x, AddCommGroup (V x)] [∀ x, Fintype (J x)]
  (I : ∀ x, Iop (W x) (Ω x) (Msg x) Val Nn Sn St (J x) (A x) (V x))
  (K : (P0 → Val) → ∀ x, Hsh (Msg x) Val Nn St Wd (J x) (A x) (V x) (Z x) Rc)
  (Vf : (P0 → Val) → X → Pf → Ver Val Nn Wd)

theorem simL_proj [Finite Val] (H : Pts P0 St Wd Sn Nn → Val) (s : Log X Val Nn Sn St Wd) (x : X) :
    (simL I K H s x).map (fun a => (a.1, a.2.1.1)) = simO I K H s.1.1 x := by
  refine ext_E fun f => ?_
  simp only [simL, simO, sim, attempt, E_bind, E_map]
  refine E_congr _ fun y => E_congr _ fun T => E_congr _ fun ω => E_congr _ fun sl => ?_
  simp only [det, exe]
  rw [loop_proj Prod.fst _ _ _ _ _ s.1 []]
  intro t as; rfl

variable (nxt : Val → St) (ι : (P0 → Val) → X → Id) (fst : (P0 → Val) → X → Wd → Prop)
  (H : Pts P0 St Wd Sn Nn → Val) (Q : (St × Wd × Sn) × Nn → Prop) (S : List X)

def Pure (x : X) : ℕ → St × Wd × Sn → Prop
  | 0, p => p.1 = (K (fun p => H (.inl p)) x).init ∧ fst (fun p => H (.inl p)) x p.2.1
  | j + 1, p' => ∃ p ν, Pure x j p ∧ Q (p, ν) ∧ p'.1 = nxt (H (.inr (p, ν)))

def CQ : Prop := (∃ p p', Q p ∧ Q p' ∧ p ≠ p' ∧ nxt (H (.inr p)) = nxt (H (.inr p'))) ∨
  ∃ x ∈ S, ∃ x' ∈ S, x ≠ x' ∧ ι (fun p => H (.inl p)) x = ι (fun p => H (.inl p)) x'

def Wr (l : List X) (L : St × Wd × Sn → Option (Nn × Val)) : Prop := ∀ p, L p ≠ none →
  ∃ x ∈ l, (I x).s < (I x).n ∧ Pure K nxt fst H Q x (I x).s p ∧ p.2.2 = (I x).num (I x).s

variable {I K Vf nxt ι fst H Q S}
theorem meet (hc : Chains I K Vf nxt ι fst) (nc : ¬ CQ nxt ι H Q S) {x x'} (m : x ∈ S) (m' : x' ∈ S) :
    ∀ j p, Pure K nxt fst H Q x j p → Pure K nxt fst H Q x' j p → x = x'
  | 0, p, a, b => by
    by_contra n
    exact nc (Or.inr ⟨x, m, x', m', n, hc.start _ _ _ _ (a.1.symm.trans b.1) a.2 b.2⟩)
  | j + 1, p, ⟨p1, ν1, a1, q1, e1⟩, ⟨p2, ν2, a2, q2, e2⟩ => by
    have : (p1, ν1) = (p2, ν2) := by
      by_contra n; exact nc (Or.inl ⟨_, _, q1, q2, n, e1.symm.trans e2⟩)
    cases this
    exact meet hc nc m m' j _ a1 a2

theorem unwritten (hc : Chains I K Vf nxt ι fst) (nc : ¬ CQ nxt ι H Q S) {l L} (hl : ∀ x ∈ l, x ∈ S)
    (w : Wr I K nxt fst H Q l L) {x j p} (m : x ∈ S) (hj : j < (I x).n) (pu : Pure K nxt fst H Q x j p)
    (e : p.2.2 = (I x).num j) (h : x ∈ l → j ≠ (I x).s) : L p = none := by
  by_contra n
  obtain ⟨x', m', lt, pu', e'⟩ := w p n
  have ej := hc.num x x' j hj _ lt (e.symm.trans e')
  rw [← ej] at pu'
  have := meet hc nc m (hl _ m') j p pu pu'
  subst this
  exact h m' ej

theorem simL_inv [Finite Val] (hc : Chains I K Vf nxt ι fst) (nc : ¬ CQ nxt ι H Q S)
    (s : Log X Val Nn Sn St Wd) (x : X) (a)
    (h : (∀ p ∈ s.1.2, Q p) → (∀ x ∈ s.2, x ∈ S) → Wr I K nxt fst H Q s.2 s.1.1)
    (m : (simL I K H s x).w a ≠ 0) :
    (∀ p ∈ a.2.1.2, Q p) → (∀ x ∈ a.2.2, x ∈ S) → Wr I K nxt fst H Q a.2.2 a.2.1.1 := by
  obtain ⟨y, -, m1⟩ := supp_bind m
  obtain ⟨b, m2, rfl⟩ := supp_map m1
  obtain ⟨T, -, m3⟩ := supp_bind m2
  obtain ⟨ω, -, m4⟩ := supp_bind m3
  obtain ⟨sl, -, rfl⟩ := supp_map m4
  clear m m1 m2 m3 m4
  intro hq hS
  revert hq
  simp only [det, exe]
  generalize (fun j => (K (fun p => H (.inl p)) x).h j (((I x).Ps y).col ω j + T (sl j), sl j)) = d
  generalize (fun ms j => ((I x).opens ms j).map fun _ => sl j) = sh
  refine loop_invS (τ := (St × Wd × Sn → Option (Nn × Val)) × List ((St × Wd × Sn) × Nn))
    (An := Nn × Val) _ _ (I x).n (fun t as => (∀ p ∈ t.2, Q p) → Wr I K nxt fst H Q (x :: s.2) t.1 ∧
      (as.length ≤ (I x).s → Pure K nxt fst H Q x as.length
        (pt (I x) (K (fun p => H (.inl p)) x) T d sh (((I x).Ps y).view ω (as.map Prod.snd)) as)))
    (fun t => (∀ p ∈ t.2, Q p) → Wr I K nxt fst H Q (x :: s.2) t.1) (fun t as h q => (h q).1)
    (fun t as lt h => ?_) (I x).n s.1 [] (by simp) fun q => ⟨fun p n => ?_, fun _ => ⟨rfl, hc.prv _ _ _ _ _ _⟩⟩
  · generalize hp : pt (I x) (K (fun p => H (.inl p)) x) T d sh (((I x).Ps y).view ω (as.map Prod.snd)) as = p at h
    have e : p.2.2 = (I x).num as.length := by rw [← hp]; rfl
    have w : (∀ p ∈ t.2, Q p) → Wr I K nxt fst H Q (x :: s.2)
        ((I x).simG y t.1 as p fun ν => H (.inr (p, ν))).1 := by
      intro q
      unfold Iop.simG
      split_ifs with c
      · intro p' n
        by_cases z : p' = p
        · subst z; exact ⟨x, by simp, c ▸ lt, c ▸ (h q).2 c.le, c ▸ e⟩
        · exact (h q).1 p' (by simpa [z] using n)
      · exact (h q).1
    refine ⟨fun q => w fun p m => q p (by simp [m]), fun a ha q => ⟨w fun p m => q p (by simp [m]), fun le => ?_⟩⟩
    simp only [List.length_cons] at le ⊢
    have hh := h fun p m => q p (by simp [m])
    have pu := hh.2 (by omega)
    simp only [] at ha
    refine ⟨p, a.1, pu, q _ (by simp [ha]), ?_⟩
    have un := unwritten hc nc hS hh.1 (hS x (by simp)) lt pu e fun _ => by omega
    unfold Iop.simG at ha
    rw [if_neg (by omega), un] at ha
    simp only [Iop.search, vw, Option.elim_none, Option.map_eq_some_iff] at ha
    obtain ⟨ν, -, rfl⟩ := ha
    simp [pt, hc.nxt]
  · obtain ⟨x', m', r⟩ := h q (fun x m => hS x (by simp [m])) p n
    exact ⟨x', by simp [m'], r⟩

theorem vans_len (H : Pts P0 St Wd Sn Nn → Val) (o : X × Pf) : ∀ j, (vans I K Vf H o j).length = j
  | 0 => rfl
  | j + 1 => by simp [vans, vans_len H o j]

theorem ver_same (hc : Chains I K Vf nxt ι fst) (nc : ¬ CQ nxt ι H Q S) {l L} (hl : ∀ x ∈ l, x ∈ S)
    (w : Wr I K nxt fst H Q l L) (o : X × Pf) (m : o.1 ∈ S) (nw : o.1 ∉ l)
    (hq : ∀ j < (I o.1).n, Q (vpt I K Vf (fun p => H (.inl p)) o (vans I K Vf H o j))) :
    ∀ j ≤ (I o.1).n, vans I K Vf (rdH H L) o j = vans I K Vf H o j ∧
      Pure K nxt fst H Q o.1 j (vpt I K Vf (fun p => H (.inl p)) o (vans I K Vf H o j)).1
  | 0, _ => ⟨rfl, rfl, hc.ver _ _ _⟩
  | j + 1, le => by
    obtain ⟨a, b⟩ := ver_same hc nc hl w o m nw hq j (by omega)
    have un := unwritten hc nc hl w m (by omega : j < _) b (by simp [vpt, vans_len]) fun c => (nw c).elim
    refine ⟨?_, _, _, b, hq j (by omega), by simp [vpt, vans, hc.nxt]⟩
    simp only [vans, a]
    congr 1
    show vw (L (vpt I K Vf (fun p => H (.inl p)) o (vans I K Vf H o j)).1) _ _ = _
    rw [un]; rfl

theorem accept_H [Finite Val] (hc : Chains I K Vf nxt ι fst) (𝒜 : Adv (Pts P0 St Wd Sn Nn) Val X Rc (X × Pf))
    (H) (r) (m : (𝒜.playS (fun s => rdH H s.1.1) (simL I K H) ((fun _ => none, []), [])).w r ≠ 0)
    (nw : r.1.1 ∉ r.2.2) (acc : Acc I K Vf (rdH H r.2.1.1) r.1) :
    Acc I K Vf H r.1 ∨ Col I K Vf nxt ι H r.1 r.2 := by
  by_contra n
  obtain ⟨n1, nc⟩ := not_or.mp n
  have w := playS_inv _ _ _ (fun s q a => simL_inv hc nc s q a) 𝒜 _ r (fun _ _ p h => (h rfl).elim) m
    (fun p h => Or.inl h) fun x h => List.mem_cons_of_mem _ h
  have := (ver_same hc nc (fun x h => List.mem_cons_of_mem _ h) w r.1 (by simp) nw
    (fun j h => Or.inr ⟨j, h, rfl⟩) _ le_rfl).1
  apply n1; unfold Acc at acc ⊢; rw [← this]; exact acc
end MaskedHiding
