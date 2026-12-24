import SeedRecovery.FeeNoteRecord
/-! The balance is the unspent credits and passes Accept ('spendable'); a parent in Rec passes the device. -/
set_option linter.unusedSectionVars false
namespace LedgerRules.Safe.SeedWalletLaws
open LedgerRules.ChainCircuits LedgerRules.ChainCircuits.SeedWallet LedgerRules.ChainCircuits.SeedWallet.Ver List
variable {W β γ : Type} [DecidableEq W] {o : Ops W} {P : Par} {Hs : Hist} {X : Ver W} {B : Bs W β γ} {D : List (Call W)} {bc : BC W β γ}
  {nfC : W → U → List (Call W)} {Sg : W × W → Prop} {ch : List (List (Body W))} {ins : Nat → Nat → List (Note W)} {au vr : W} {x : Cr W}
def bal (s : List (ChainCircuits.SeedWallet.Ev W)) : List (Cr W) := (crs s).filter fun x => !s.any fun | .sp _ _ n => n == x.nt | _ => false
theorem mem_bal {s} : x ∈ bal s ↔ .cr x ∈ s ∧ ∀ t i, .sp t i x.nt ∉ s := by
  simp only [bal, mem_filter, mem_crs, Bool.not_eq_true', any_eq_false]
  exact and_congr_right fun _ => ⟨fun h t i m => by simpa using h _ m, fun h e m => by cases e <;> simp; exact fun q => h _ _ (q ▸ m)⟩
theorem At.take {t i b h} (a : At (ch.take h) t i b) : t < h ∧ At ch t i b := by
  obtain ⟨l, a, e⟩ := a; rw [getElem?_take] at a; split at a; exact ⟨‹_›, l, a, e⟩; cases a
variable (c : Cx o P D) (L : Law o P X) (F : Facts o P Hs D Sg nfC ch ins)
include L
theorem out_sound {z} (h : .out z ∈ X.Rec o P Hs au vr ch) : z.nt = X.note o z.nt.pk (X.fp o z.nt.pk z.hr) z.ch z.nt.psi z.nt.v (X.ht o z.text) ∧ X.v0 ≤ z.nt.v ∧
    ∃ b, At ch z.t z.i b ∧ z.nt.cm o ∈ fsts b := by
  obtain ⟨_, m, u, _, e⟩ := (run_src h).resolve_left nofun
  obtain ⟨t, i, b, r, a, _, _, rfl⟩ := mem_rows.1 m
  have e : z ∈ X.reads o vr u (X.row o t i b r) := by unfold Ver.evs at e; split at e <;> simpa [Ver.own, own1] using e
  obtain ⟨k, _, e⟩ := mem_flatMap.1 (mem_eraseDups.1 e); obtain ⟨n, e2, rfl⟩ := mem_map.1 e; obtain ⟨g, mg, e⟩ := mem_filterMap.1 e2
  obtain ⟨p, rfl, v⟩ := opn_some L e
  exact ⟨by rw [show n.1.pk = k.1 from congrArg Note.pk p]; exact p, v, b, a, mem_map_of_mem (f := Prod.fst) (mem_of_mem_drop (mem_of_mem_take mg))⟩
include F
/-- full: true climbs to R exist below h. A parent in the record of the first h blocks passes Check for every request that ends within Lam of it:
    no count, no state, no other plan enters. -/
theorem thin_live {R h z} (full : ∀ t < h, ∀ i b x y, At ch t i b → x ∈ fsts b → y ∈ fsts b → ∃ g, B.shows g R x y = some t)
    (m : z ∈ parents (X.Rec o P Hs au vr (ch.take h))) : ∃ y : Pa W γ, ∀ q, ends P q (z.t + X.Lam) = true →
      X.parent o P Hs B au vr q R z.nt.pk (X.fp o z.nt.pk z.hr) z.ch y = true := by
  obtain ⟨n, s⟩ := parent_sp m; obtain ⟨e, _, b, a, k⟩ := out_sound L (mem_outs.1 (mem_filter.1 m).1)
  obtain ⟨b', x, a', _, _, f, _⟩ := spent_true L F ((Rec_mono (take_prefix ..)).subset s)
  cases a.take.2.uniq a'
  obtain ⟨g, eg⟩ := full _ a.take.1 _ _ _ _ a' k f
  exact ⟨⟨z.nt.psi, X.ht o z.text, z.nt.v, x.j, n.rcm, n.psi, b.x, g⟩, fun q w => by
    simp only [parent, ← e]; erw [eg]; simp [w]⟩
include c
/-- history is true: what the payer reads in a pressed bundle is a line of the press (with parent_pressed: every parent is an approved line) -/
theorem out_line {z q ev ls b} (v : 0 < X.v0) (h : .out z ∈ X.Rec o P Hs au vr ch) (m : Mn o P Hs X B D bc nfC ch au vr q ev ls z.t z.i b)
    (k : lnkC o X z.nt.pk (X.fp o z.nt.pk z.hr) z.ch z.nt.psi z.nt.v (X.ht o z.text) ⊆ D) :
    ∃ a ∈ ls, a.nt = z.nt ∧ lfp o X a = X.fp o z.nt.pk z.hr ∧ a.ch = z.ch ∧ X.ht o a.text = X.ht o z.text := by
  obtain ⟨e, w, _, a, f⟩ := out_sound L h; cases a.uniq m.at'
  obtain ⟨l, ml, el⟩ := m.lined c L F (F.all a m.pr.run (m.hd c L F) (m.chk c L F).lo (m.len c L F) (e ▸ (append_subset.1 k).1) f)
    (by simp only [isVoid, Bool.and_eq_false_iff, beq_eq_false_iff_ne]; exact .inr fun y => absurd (UInt64.lt_of_lt_of_le v w) (by simp [y]))
  obtain ⟨_, p, g⟩ := m.line c L F ml
  exact ⟨l, ml, el, lnk_inj c L g.cs.2 k (g.ok.nt.symm.trans (el.trans e))⟩
variable (G : H1 o P Hs X B D bc nfC Sg au vr) (k : ∀ x, .cr x ∈ X.Rec o P Hs au vr ch → crC o X au vr x ⊆ D ∧ ∀ t i b, At ch t i b → nfC ((pakV o au vr x.j).mkk o P x.nt) b.x ⊆ D)
include G k
/-- the balance is exactly the credits that no mined bundle spends -/
theorem bal_iff : x ∈ bal (X.Rec o P Hs au vr ch) ↔ .cr x ∈ X.Rec o P Hs au vr ch ∧ ∀ t i b, At ch t i b → x.nt ∉ ins t i := by
  refine mem_bal.trans (and_congr_right fun h => ⟨fun n t i b a m => n t i ((Rec_mono (take_prefix ..)).subset (seen c L F G h (k x h).1 a m)), fun n t i m => ?_⟩)
  obtain ⟨b, y, a, my, e, _, g⟩ := spent_true L F m
  exact n t i b a (g (k y my).1 (e ▸ (k y my).2 t i b a))
/-- and each passes Accept under keys from (avk, vr) -/
theorem bal_accept {Z} {a : Arch W Z} (lv : ∀ t i b, At ch t i b → ∃ l ∈ a.leaves, b.leaves ⊆ l)
    (vs : ∀ v ∈ a.views, ∀ g ∈ v.pairs, ∃ t i b, At ch t i b ∧ g.1 = b.x.toNat ∧ g.2 ∈ b.pairs) (h : x ∈ bal (X.Rec o P Hs au vr ch)) :
    accept o P Hs a (pakV o au vr x.j) x.nt = true := by
  obtain ⟨h, n⟩ := (bal_iff c L F G k).1 h
  obtain ⟨p, _, _, _, a', f⟩ := Rec_sound L h; obtain ⟨l, ml, sl⟩ := lv _ _ _ a'
  simp only [accept, c.ok.on, Bool.false_or, Bool.and_eq_true, beq_iff_eq, any_eq_true, contains_iff_mem, Arch.live, all_eq_true, bne_iff_ne]
  refine ⟨⟨p.pk, l, ml, sl f.leaf.2⟩, fun v mv g mg e => ?_⟩
  obtain ⟨t, i, b, u, e1, e2⟩ := vs v mv g mg
  simp only [getElem?_map, Option.map_eq_some_iff] at e
  obtain ⟨j, ej, e⟩ := e; obtain ⟨_, ej⟩ := List.getElem?_eq_some_iff.1 ej
  rw [← ej, getElem_range, e1, UInt64.ofNat_toNat] at e
  exact n t i b u (F.burn u a' (crC_open (k x h).1).1 p.pk f.leaf.2 ((k x h).2 t i b u) (e ▸ mem_map_of_mem e2))
end LedgerRules.Safe.SeedWalletLaws
#print axioms LedgerRules.Safe.SeedWalletLaws.thin_live
#print axioms LedgerRules.Safe.SeedWalletLaws.bal_accept
#print axioms LedgerRules.Safe.SeedWalletLaws.out_line
