import SeedRecovery.SpendableBalance
import SeedRecovery.FloorRowTree
/-! The two main theorems of the wallet in one statement, from accepted blocks and witnesses; a collision or a preimage of 0 is the finder's output. -/
namespace LedgerRules.Safe.SeedWalletLaws
open LedgerRules.ChainCircuits LedgerRules.ChainCircuits.SeedWallet LedgerRules.ChainCircuits.SeedWallet.Ver List Fam
variable {W β γ : Type} [DecidableEq W] (o : Ops W) (P : Par) (Hs : Hist) (X : Ver W) (B : Bs W β γ) (D : List (Call W)) (bc : BC W β γ)
  (nfC : W → U → List (Call W)) (Sg : W × W → Prop) (ch : List (List (Body W))) (ins : Nat → Nat → List (Note W))
/-- the reader's openings of its credits are listed calls -/
def Kept (au vr : W) : Prop := ∀ x, .cr x ∈ X.Rec o P Hs au vr ch → crC o X au vr x ⊆ D ∧ ∀ t i b, At ch t i b → nfC ((pakV o au vr x.j).mkk o P x.nt) b.x ⊆ D
/-- Decaps errs on the ciphertext of an approved fat payment, mined at or below t, that opened a's channel -/
def ErrsOpen (au vr vr' : W) (j : Nat) (a : Line W) (t : Nat) : Prop := ∃ t' ≤ t, ∃ q ev ls i b, Mn o P Hs X B D bc nfC ch au vr q ev ls t' i b ∧
  ∃ a' ∈ ls, a'.fat = true ∧ lfp o X a' = lfp o X a ∧ a'.ch = a.ch ∧ ErrsAt o X vr vr' j a' a'.nt.psi
structure Funds : Prop where
  line : ∀ {au vr q ev ls t i b a au' vr' j}, Mn o P Hs X B D bc nfC ch au vr q ev ls t i b → a ∈ ls → a.fat = true ∨ H1 o P Hs X B D bc nfC Sg au vr →
    X.shw o P au' vr' j = some (lfp o X a) → shwC o P X au' vr' j ⊆ D → .cr (lcr o X a j t) ∈ X.Rec o P Hs au' vr' (ch.take (t + 1)) ∨ ErrsOpen o P Hs X B D bc nfC ch au vr vr' j a t
  outs : ∀ {au vr q ev ls t i b n}, Mn o P Hs X B D bc nfC ch au vr q ev ls t i b → noteC o n ⊆ D → n.cm o ∈ fsts b → isVoid o n = true ∨ ∃ a ∈ ls, a.nt = n
  fee : ∀ {au vr q ev ls t i b}, Mn o P Hs X B D bc nfC ch au vr q ev ls t i b → q.acts true = ins t i ∧ ∃ n, q.chg o P = some n ∧
    .cr ⟨atFee n b.fee.toNat, X.jF o (X.chg o vr) ev.z, zero o, [], none, t⟩ ∈ X.Rec o P Hs au vr (ch.take (t + 1))
  spent : ∀ {au vr q ev ls t i b x}, Mn o P Hs X B D bc nfC ch au vr q ev ls t i b → Kept o P Hs X D nfC ch au vr → .cr x ∈ X.Rec o P Hs au vr ch → x.nt ∈ q.acts true →
    .sp t i x.nt ∈ X.Rec o P Hs au vr (ch.take (t + 1))
  pre : ∀ au vr h, X.Rec o P Hs au vr (ch.take h) <+: X.Rec o P Hs au vr ch
  mine : ∀ {au vr x}, .cr x ∈ X.Rec o P Hs au vr ch → Mine o P X au vr x ∧ ∃ i b, At ch x.t i b ∧ x.nt.cm o ∈ b.leaves
  one : ∀ {au vr}, Kept o P Hs X D nfC ch au vr → ((crs (X.Rec o P Hs au vr ch)).map (·.nt.cm o)).Nodup
  fix : ∀ {au vr au' vr' x y k k'}, Mine o P X au vr x → Mine o P X au' vr' y → crC o X au vr x ⊆ D → crC o X au' vr' y ⊆ D →
    x.nt.cm o = y.nt.cm o → x.nt = y.nt ∧ vr = vr' ∧ x.j = y.j ∧ (x.ch = some k → y.ch = some k' → x.fp = y.fp ∧ k = k' ∧ x.text = y.text)
  bal : ∀ {au vr x}, H1 o P Hs X B D bc nfC Sg au vr → Kept o P Hs X D nfC ch au vr →
    (x ∈ bal (X.Rec o P Hs au vr ch) ↔ .cr x ∈ X.Rec o P Hs au vr ch ∧ ∀ t i b, At ch t i b → x.nt ∉ ins t i)
variable {o P Hs X B D bc nfC Sg ch ins}
theorem found_fat' {au vr q ev ls t i b a au' vr' j} (c : Cx o P D) (L : Law o P X) (F : Facts o P Hs D Sg nfC ch ins) (m : Mn o P Hs X B D bc nfC ch au vr q ev ls t i b)
    (h : a ∈ ls) (f : a.fat = true) (sh : X.shw o P au' vr' j = some (lfp o X a)) (sc : shwC o P X au' vr' j ⊆ D) :
    .cr (lcr o X a j t) ∈ X.Rec o P Hs au' vr' (ch.take (t + 1)) ∨ ErrsOpen o P Hs X B D bc nfC ch au vr vr' j a t := by
  obtain ⟨l, p, k⟩ := m.line c L F h; obtain ⟨S, s⟩ := inside (P := P) (Hs := Hs) (au := au') (vr := vr') m.at' (m.shp c L F)
  cases p with
  | thin => rw [k.fat, k.e] at f; cases f
  | fat =>
    exact (k.recv' c L sh sc).imp (fun g => s.hi _ l (s.ev _ (mem_append_left _ (mem_map_of_mem (mem_append_left _ g)))))
      fun g => ⟨t, Nat.le_refl _, _, _, _, _, _, m, a, h, f, rfl, rfl, g⟩
theorem funds {rt} (c : Cx o P D) (L : Law o P X) (F : Facts o P Hs D Sg nfC ch ins) (A : Base o B D bc ch rt) : Funds o P Hs X B D bc nfC Sg ch ins :=
  have inp := fun {au vr q ev ls t i b} (m : Mn o P Hs X B D bc nfC ch au vr q ev ls t i b) => F.inp m.at' m.pr.run (m.hd c L F) (m.chk c L F).lo (m.len c L F)
  ⟨fun m h g => g.elim (found_fat' c L F m h) (found' c L F · A m h), fun m k h => (Bool.eq_false_or_eq_true _).imp_right
      (m.lined c L F (F.all m.at' m.pr.run (m.hd c L F) (m.chk c L F).lo (m.len c L F) k h)),
    fun m => ⟨inp m, let ⟨n, a, b, _⟩ := found_fee c L F m; ⟨n, a, b⟩⟩, fun m k h n => found_spent c L F m h (k _ h).1 (inp m ▸ n), fun _ _ _ => Rec_mono (take_prefix ..),
    fun h => let ⟨a, i, b, _, u, v⟩ := Rec_sound L h; ⟨a, i, b, u, v.leaf.2⟩, fun k => Rec_distinct c L F fun x h => (k x h).1,
    one_reading c L, bal_iff c L F⟩
variable {F : Fam o P Hs} {u ix ln bk} {nd : List (Blk W × List (Mt W))} {Ux : Type} {C : List (Call W)} {us : List Ux} {f : Ux → List (Call W)}
  (hP : P.Ok) (num : NumInj o) (L : Law o P X) (n : NodeIX F (C ++ us.flatMap f) u ix ln bk nd)
include hP num L n
/-- on the ledger with extra leaves: the pin rule and the leaf -/
theorem funds_pin {back} (cv : ∀ l r, l :: r <:+ nd → ∀ y ∈ l.1.flatten, ∀ g ∈ y.1.facts o (F.at' r.length) y.2.2,
      ∃ w, True1 o (F.at' r.length) (upH Hs (F.h r.length)) (F.Au r.length) Sg (g, w) ∧ witC (F.N r.length).sc (g, w) ⊆ C ++ us.flatMap f)
    (pin : ∀ z : WB W, (∃ i, At (blocks nd) z.t i z.b) → Pin o P (C ++ us.flatMap f) back (lvX F u ix ln bk nd) z) : OrBad o.H (zero o) C us f
    (∃ ins, Facts o P Hs (C ++ us.flatMap f) Sg (F.N 0).nfC (blocks nd) ins ∧ Funds o P Hs X (bsP o P X.off u) (C ++ us.flatMap f) (bcP o P) (F.N 0).nfC Sg (blocks nd) ins) :=
  orBad fun nc => let c : Cx o P _ := ⟨nc, num, hP⟩; let ⟨i, a, b⟩ := n.endP c L.on cv pin; ⟨i, a, funds c L a b⟩
/-- the floor rule and the leaf -/
theorem funds_floor {k} (cv : ∀ l r, l :: r <:+ nd → ∀ y ∈ l.1.flatten, ∀ g ∈ y.1.facts o (F.at' r.length) y.2.2,
      ∃ w, True1 o (F.at' r.length) (upH Hs (F.h r.length)) (F.Au r.length) Sg (g, w) ∧ witC (F.N r.length).sc (g, w) ⊆ C ++ us.flatMap f ∧
        FlrW o (C ++ us.flatMap f) (F.at' r.length) k g w) : OrBad o.H (zero o) C us f
    (∃ ins, Facts o P Hs (C ++ us.flatMap f) Sg (F.N 0).nfC (blocks nd) ins ∧ Funds o P Hs X (bsF o P X.off u) (C ++ us.flatMap f) (bcF o) (F.N 0).nfC Sg (blocks nd) ins) :=
  orBad fun nc => let c : Cx o P _ := ⟨nc, num, hP⟩; let ⟨i, a, b⟩ := n.endF c L.on cv; ⟨i, a, funds c L a b⟩
omit n in
/-- on the ledger with the txid tree: that tree and the floor rule -/
theorem funds_T {j1 j2 : Nat → Nat} {dB as s g} {wt : WT W} (h : ChainF F dB j2 nd as s) (cD : clearF F dB nd as ⊆ C ++ us.flatMap f)
    (w : ∀ l r, l :: r <:+ nd → ∀ y ∈ l.1.flatten, ∀ k < y.1.As.length, let x := wt r.length y k; let t := r.length
      (cellOk o (F.at' t) (upH Hs (F.h t)) (F.Au t) dB (j1 t) (j2 t) y k x = true ∧ cellCT dB (F.N t).sc (lvOf o (bsOf o nd)) y k x ⊆ C ++ us.flatMap f ∧
        Sg (x.s.au, x.s.msg (val o) (F.at' t) (y.1.spub o (F.at' t) k))) ∧ FlrW o (C ++ us.flatMap f) (F.at' t) g (.v (y.1.vpub o (F.at' t) y.2.2 k)) (.v x.ls (x.v o P dB)))
    (fr : Fresh nd) (mi : ∀ m ∈ mints nd, m.2.2 ≤ P.MAX ∧ m.1 < 2 ^ 256) (nl : ∀ t h e r, ((F.at' t).vt.leaf (val o) h e r).1 = false) : OrBad o.H (zero o) C us f
    (∃ ins, Facts o P Hs (C ++ us.flatMap f) Sg (F.N 0).nfC (blocks nd) ins ∧ Funds o P Hs X (bsT o P dB) (C ++ us.flatMap f) (bcT o) (F.N 0).nfC Sg (blocks nd) ins) :=
  orBad fun nc => let c : Cx o P _ := ⟨nc, num, hP⟩; let ⟨i, a, b⟩ := endT c h cD w fr mi nl; ⟨i, a, funds c L a b⟩
end LedgerRules.Safe.SeedWalletLaws
#print axioms LedgerRules.Safe.SeedWalletLaws.funds_T
#print axioms LedgerRules.Safe.SeedWalletLaws.funds_pin
#print axioms LedgerRules.Safe.SeedWalletLaws.funds_floor
