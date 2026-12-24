import FeeChannel.NodeKernel
import FeeChannel.DayDials
/-! The reader on heads on THE byte node's chain (kernel): a Restore with any digest, Λ and baton mark holds the thin payment. -/
namespace LedgerRules.Safe.Node
open LedgerRules.ChainCircuits LedgerRules.ChainCircuits.FeePay LedgerRules.Safe.Demo List Fam
set_option maxRecDepth 100000
theorem head_ex (dg bt Λ) : ∃ w, (X oQ).day oQ P0 H0 (aB oQ).1 (aB oQ).2.1 1 dg bt Λ 0 ((rows sc.bl).length + 1) 0 ((X oQ).indexH oQ P0 1 dg 1 sc.bl.length (rows sc.bl) []) {} = some w ∧
    ∃ A g, .rcv 4 A g ∈ w.S ∧ g.fat = false ∧ g.v = 10 := by
  obtain ⟨h, _, b, _, t, _, g, f, v, m, _⟩ := node_ex
  obtain ⟨w, e, _, _, p, _⟩ := day_exact (k := 1) (c := 0) (tr := 0) (dg := dg) (bt := bt) (Λ := Λ) P0_ok.on (by decide +kernel) Nat.one_pos (fun _ => by simp) (node_gives h).2.1.td
    (.born (h := 0) (l := []) nofun) (by omega) (Nat.le_refl _) nofun
  exact ⟨w, e, _, g, t ▸ show Ft.rcv b.1 (b.2.A oQ) g ∈ w.S from p _ m (.head _), f, v⟩
/-- The chain meets Lit and TdV for the payee. The short payment is among its receipts, and some receipt is hit. -/
theorem lit_ex : Lit oQ P0 H0 (X oQ) [] (sc.ar oQ FF) sc.bl (aB oQ).1 (aB oQ).2.1 ∧ TdV oQ P0 H0 (X oQ) (ikB oQ) (pkB oQ) sc.bl.length (rows sc.bl) ∧
    ∃ b g, g.fat = false ∧ g.v = 10 ∧ Rc oQ P0 H0 (X oQ) (aB oQ).1 (aB oQ).2.1 (rows sc.bl) [] (.rcv b g) ∧
      let l := (X oQ).walk oQ P0 H0 ((X oQ).incoming oQ P0 (ikB oQ) (pkB oQ)) (rows sc.bl)
      (b, g) ∈ l ∧ ∃ x ∈ l, ∃ c ∈ rows sc.bl, (X oQ).hits oQ P0 H0 x c = true := by
  obtain ⟨h, _, b, _, _, _, g, f, v, m, r⟩ := node_ex
  rw [got, pub_pk P0_ok.on] at m
  have T := (node_gives h).2.2.2
  refine ⟨(node_gives h).2.1, T, b, g, f, v, r, m, ?_⟩
  have k := walk_ind (Q := fun y => y ∈ (X oQ).walk oQ P0 H0 ((X oQ).incoming oQ P0 (ikB oQ) (pkB oQ)) (rows sc.bl) ∧ (y.2.fat = true ∨
      ∃ x ∈ (X oQ).walk oQ P0 H0 ((X oQ).incoming oQ P0 (ikB oQ) (pkB oQ)) (rows sc.bl), ∃ c ∈ rows sc.bl, (X oQ).hits oQ P0 H0 x c = true))
    (fun _ mb _ e => ⟨walk_fat mb e, .inl (by
      obtain ⟨_, _, e⟩ := mem_flatMap.1 e
      obtain ⟨_, _, e⟩ := mem_filterMap.1 e
      simp only [recv, Option.bind_eq_bind, Option.bind_eq_some_iff] at e
      obtain ⟨_, _, _, _, e⟩ := e
      exact (read_some P0_ok.on e).2.2.1)⟩)
    (fun y q c mc u _ e => ⟨walk_next T.so q.1 mc (T.one y q.1 c mc u).1 u e, .inr ⟨y, q.1, c, mc, u⟩⟩) _ m
  exact k.2.resolve_left (by rw [show (b, g).2.fat = false from f]; nofun)
/-- The premises of topH hold together: an approved, mined bundle shows a payment of 10 under the payee's fingerprint, and the payee's session from nothing is exact and holds it. -/
theorem top_ex (dg) : let n := sc.bl.length; let y := aB oQ; let up := fun _ => n / P0.E + 1; let w := (X oQ).backH oQ P0 H0 y.1 y.2.1 1 0 {}
    ∃ z ys ss r b w', let dp := r.1.1.1; let ls := r.1.1.2.1
      (false, z, ys, ss) ∈ sc.lg ∧ pr oQ FF false z ys = some r ∧ b ∈ rows sc.bl ∧ z.q.hd.m oQ P0 = b.2.m oQ P0 ∧
      Found oQ P0 H0 (X oQ) (sc.ar oQ FF) sc.bl [] (au oQ) (z.c.view oQ z.sd) b dp ls [y] ∧ 0 < (X oQ).q ((X oQ).ik oQ y.2.1) ∧ y.2.2 < 2 ^ 128 ∧
      (X oQ).SyncH oQ P0 H0 y.1 y.2.1 1 dg (fun _ => n) (fun _ _ => false) up n ((X oQ).indexH oQ P0 1 dg 1 n (rows sc.bl) []) w w' ∧
      Exact oQ P0 H0 (X oQ) y.1 y.2.1 1 (fun _ => n) (rows sc.bl) [] (fun _ _ => false) up n w w' ∧
      ∃ x ∈ dp.outs.zip ls, x.1.v = 10 ∧ x.2.fp ≠ zero oQ ∧ x.2.fp = (X oQ).fp oQ (full oQ P0 (X oQ) y).pk (FeePay.dg oQ (full oQ P0 (X oQ) y)) ∧
        .hld b.1 ((X oQ).pub oQ y.1 y.2.1 y.2.2, x.1) ∈ w'.S := by
  intro n y up w
  have g : ∀ H e, last _ (FK H e) = true → last oQ FF = true := fun _ e => by subst e; exact id
  have k := g _ tb_ok last_ok
  obtain ⟨f, lt, _⟩ := node_gives node_ex.1
  simp only [last, Bool.and_eq_true, any_eq_true, Option.any_eq_true, beq_iff_eq, bne_iff_ne, Bool.not_eq_true'] at k
  obtain ⟨_, ⟨_, z, ys, ss⟩, ml, rfl, r, p, b, mb, ⟨⟨e, _⟩, _⟩, x, mx, ⟨⟨v, _⟩, nz⟩, ef⟩ := k
  obtain ⟨w', ew, q⟩ := exactH (k := 1) (tr := 0) (dg := dg) (cap := fun _ => n) (lazy := fun _ _ => false) (up := up) (h := n) P0_ok.on (by decide +kernel) Nat.one_pos
    (fun _ => by simp) lt.td (.born (h := 0) (l := []) nofun) nofun fun x t a c => Nat.lt_succ_of_le (Nat.div_le_div_right (by
      cases e : x.rx; have := c e; omega; have := a e; omega))
  have q := q.resolve_right fun ⟨_, _, a, _⟩ => nomatch a
  have F := f z ys ss r ml p b mb e
  have q0 : 0 < (X oQ).q ((X oQ).ik oQ y.2.1) := show 0 < 4 by decide
  have jl : y.2.2 < 2 ^ 128 := show 2 ^ 127 + 77 < 2 ^ 128 by decide
  obtain ⟨_, _, _, _, u⟩ := (topH F (.head _) q0 jl q x mx nz ef).resolve_right fun ⟨_, _, bad⟩ => kem_ok _ _ bad
  exact ⟨z, ys, ss, r, b, w', ml, p, mb, e, F, q0, jl, .of ew, q, x, mx, v, nz, ef, u⟩
end LedgerRules.Safe.Node
#print axioms LedgerRules.Safe.Node.head_ex
#print axioms LedgerRules.Safe.Node.lit_ex
#print axioms LedgerRules.Safe.Node.top_ex
