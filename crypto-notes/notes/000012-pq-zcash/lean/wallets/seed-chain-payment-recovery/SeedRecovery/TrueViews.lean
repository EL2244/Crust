import SeedRecovery.ReaderSync
import SeedRecovery.MemoCodec
/-! True views. -/
namespace LedgerRules.ChainCircuits.SeedWallet.Rdr
open List Ver LedgerRules.Safe LedgerRules.Safe.SeedWalletLaws
variable {W κ φ α β γ : Type} [DecidableEq W] [DecidableEq κ] {o : Ops W} {P : Par} {Hs : Hist} {X : Ver W} {au vr : W} {I : Rdr W κ φ α}
  {ch : List (List (Body W))} {rt : Nat → W} {cut : Nat → Rw W → κ} {okF : φ → Prop} {okA : φ → α → Prop} {B : Bs W β γ} {D : List (Call W)} {bc : BC W β γ}
  {nfC : W → U → List (Call W)} {Sg : W × W → Prop} {ins : Nat → Nat → List (Note W)}
variable (o P Hs X au vr I ch rt okF okA B D bc nfC) in
/-- an honest plan: pressed on X = a root that some snapshot keeps for b = k u blocks; its view is the snapshot's log below b -/
def Plan (q : SReq W) (b : Nat) (view : List (Ev W)) : Prop := ∃ k0 R0 s k ev ls, (I.On rt k0 R0 ∨ k ≠ k0) ∧ X.Rec o P Hs au vr (ch.take (k0 * I.u)) = [] ∧
  I.Reach o P Hs X au vr okF okA k0 R0 s ∧ (k, ev.X) ∈ (s.k, s.R) :: s.old ∧ b = k * I.u ∧ view = cutTo b s.log ∧ Press o P Hs X B D bc nfC au vr q ev ls
variable (I okF) in
/-- the birthday: the chain's start, or a root whose feed passed the test -/
def Born (k0 : Nat) (R0 : W) : Prop := k0 = 0 ∨ ∃ k R f, okF f ∧ I.test k R f = true ∧ k0 = k + 1 ∧ R0 = I.root f
theorem Born.on (J : I.Index o X vr ch rt cut okF okA) {k0 R0} (b : I.Born okF k0 R0) : I.On rt k0 R0 := by
  obtain rfl | ⟨k, R, f, a, t, rfl, rfl⟩ := b
  · exact fun _ _ => by omega
  · exact fun h e => (J.test k R f h a t e).1
variable (o P Hs X au vr I ch okF okA B D bc nfC) in
/-- the same with a tested birthday; of the chain only 'nothing below the birthday' is asked -/
def PlanB (q : SReq W) (b : Nat) (view : List (Ev W)) : Prop := ∃ k0 R0 s k ev ls, I.Born okF k0 R0 ∧ X.Rec o P Hs au vr (ch.take (k0 * I.u)) = [] ∧
  I.Reach o P Hs X au vr okF okA k0 R0 s ∧ (k, ev.X) ∈ (s.k, s.R) :: s.old ∧ b = k * I.u ∧ view = cutTo b s.log ∧ Press o P Hs X B D bc nfC au vr q ev ls
theorem PlanB.plan (J : I.Index o X vr ch rt cut okF okA) {q b view} (p : PlanB o P Hs X au vr I ch okF okA B D bc nfC q b view) : Plan o P Hs X au vr I ch rt okF okA B D bc nfC q b view :=
  let ⟨k0, R0, s, k, ev, ls, a, r⟩ := p; ⟨k0, R0, s, k, ev, ls, .inl (a.on J), r⟩
variable (L : Safe.SeedWalletLaws.Law o P X) (num : Safe.NumInj o) (J : I.Index o X vr ch rt cut okF okA) (F : Facts o P Hs D Sg nfC ch ins) (A : Base o B D bc ch rt)
include L num J F A
theorem true_view {q b view t i y} (p : Plan o P Hs X au vr I ch rt okF okA B D bc nfC q b view) (a : Safe.SeedWalletLaws.At ch t i y) (e : q.hd.m o P = y.m o P) :
    view = X.Rec o P Hs au vr (ch.take b) ∧ b ≤ t ∧ t ≤ q.hd.till.toNat ∧ q.acts true = ins t i := by
  obtain ⟨_, _, s, k, ev, ls, b0, z, r, m, rfl, rfl, p⟩ := p
  have c := check_ok L num p.chk; have hd := F.hd a p.run e; have n : q.cells.length = y.As.length := by rw [c.c, hd]
  obtain ⟨h, l, x⟩ := A.bind a p.run hd c.lo n c.opn (append_subset.1 p.calls).1
  obtain ⟨u, v⟩ := true_any J z r m x (Nat.le_refl _)
  replace u := u.elim (fun g => by cases g; exact b0.resolve_right (· rfl) h x) id
  exact ⟨v, Nat.le_trans u l, F.life a p.run hd (by simp [ends, c.till]), F.inp a p.run hd c.lo n⟩
/-- two mined plans share no input, and are ordered (one lies below the other's b) or concurrent -/
theorem ordered {q b view t i y q' b' view' t' i' y'} (p : Plan o P Hs X au vr I ch rt okF okA B D bc nfC q b view) (a : Safe.SeedWalletLaws.At ch t i y) (e : q.hd.m o P = y.m o P)
    (p' : Plan o P Hs X au vr I ch rt okF okA B D bc nfC q' b' view') (a' : Safe.SeedWalletLaws.At ch t' i' y') (e' : q'.hd.m o P = y'.m o P) (ne : ¬ (t = t' ∧ i = i')) :
    (∀ n ∈ q.acts true, n ∉ q'.acts true) ∧ (X.Rec o P Hs au vr (ch.take (t + 1)) <+: view' ∨ X.Rec o P Hs au vr (ch.take (t' + 1)) <+: view ∨
      (b' ≤ t ∧ t ≤ q.hd.till.toNat) ∧ b ≤ t' ∧ t' ≤ q'.hd.till.toNat) := by
  obtain ⟨rfl, _, l, n⟩ := true_view L num J F A p a e; obtain ⟨rfl, _, l', n'⟩ := true_view L num J F A p' a' e'
  have g : ∀ {t b}, t < b → X.Rec o P Hs au vr (ch.take (t + 1)) <+: X.Rec o P Hs au vr (ch.take b) := fun h => by rw [Rec_span h]; exact Ver.run_pre
  exact ⟨fun x u v => ne (F.spend a a' (n ▸ u) (n' ▸ v)), (Nat.lt_or_ge t b').imp g fun h => (Nat.lt_or_ge t' b).imp g fun h' => ⟨⟨h, l⟩, h', l'⟩⟩
/-- a plan whose expiry lies below b is, if mined at all, inside this view -/
theorem settled {q b view t i y q' b' view' t' i' y'} (p : Plan o P Hs X au vr I ch rt okF okA B D bc nfC q b view) (a : Safe.SeedWalletLaws.At ch t i y) (e : q.hd.m o P = y.m o P)
    (p' : Plan o P Hs X au vr I ch rt okF okA B D bc nfC q' b' view') (a' : Safe.SeedWalletLaws.At ch t' i' y') (e' : q'.hd.m o P = y'.m o P) (x : q'.hd.till.toNat < b) :
    X.Rec o P Hs au vr (ch.take (t' + 1)) <+: view := by
  obtain ⟨rfl, _⟩ := true_view L num J F A p a e; obtain ⟨_, _, l', _⟩ := true_view L num J F A p' a' e'
  rw [Rec_span (show t' + 1 ≤ b by omega)]; exact Ver.run_pre
end LedgerRules.ChainCircuits.SeedWallet.Rdr
#print axioms LedgerRules.ChainCircuits.SeedWallet.Rdr.ordered
