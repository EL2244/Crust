import FeeChannel.ViewerFold
/-! The viewer on bytes, and joined to finalS. -/
set_option linter.unusedSectionVars false
namespace LedgerRules.ChainCircuits.FeePay
open List Safe Safe.Fam PS
section
variable {W : Type} [DecidableEq W] {o : Ops W} {P : Par} {Hs : Hist} {X : FeePay W} {a : Arch W (Hs.S W)} {ch : List (Blk W)}
variable (o X) in
/-- pk of address j from ivk = (au, H_nk(nk), ik) -/
def pkI (au nh ik : W) (j : Nat) : W := o.H DomainTagNumber.pk [owOf (val o) au (X.key o ik 7 j), nh]
theorem pub_pk (on : ∀ c, P.off c = false) (au vr) : (fun j => (X.pub o au vr j).pk o P) = pkI o X au (o.H DomainTagNumber.nk [X.nk o vr]) (X.ik o vr) :=
  funext fun _ => by rw [PK.pk, Safe.u_on on]; rfl
/-- THE JOIN for ivk: Found (finalS) and TdV (bytes_view) on one chain. After sessions on any blocks, one true session holds each payment shown under the address's fingerprint, or decryption fails on a mined pair, or a list once served differs from the true one with the same digest. -/
theorem topV (on : ∀ c, P.off c = false) {dg b dp ls as ms ms0 au vr y w} (f : Found o P Hs X a ch ms0 au vr b dp ls as) (my : y ∈ as) (q0 : 0 < X.q (X.ik o y.2.1)) (jl : y.2.2 < 2 ^ 128) :
    let ik := X.ik o y.2.1; let pk := pkI o X y.1 (o.H DomainTagNumber.nk [X.nk o y.2.1]) ik
    TdV o P Hs X ik pk ch.length (rows ch) → StoredV o P Hs X ik pk dg (rows ch) w →
    (∀ x ∈ dp.outs.zip ls, x.2.fp ≠ zero o → x.2.fp = X.fp o (full o P X y).pk (FeePay.dg o (full o P X y)) →
      (∃ g, (b, g) ∈ (X.syncV o P Hs ik pk dg (X.indexL o P 1 dg ch.length (rows ch) ms) w).flatMap (·.got) ∧ X.note o g = x.1 ∧ o.H DomainTagNumber.stx g.bx.2 = x.2.text ∧ g.j = y.2.2) ∨
      ∃ u ∈ (Safe.bodies ch).flatMap (·.pairs), X.Fails (X.dk o ik y.2.2) (o.H DomainTagNumber.sm [X.ovk o vr, x.2.fp, u.1])) ∨
    ∃ e r, e :: r <:+ w ∧ e.lst ≠ X.lists o P 1 (rows ch) r.length ∧ dg e.lst = dg (X.lists o P 1 (rows ch) r.length) := fun T k =>
  (exactV (ms := ms) on k T).imp_left fun r x m n ef => by
    obtain ⟨t, _⟩ | ⟨g, t1, _, t2, _, t⟩ := f.2.2 x m; exact (n t).elim
    refine (t y my q0 jl ef).imp_left fun ⟨⟨l, s, el, v⟩, _⟩ => ⟨{ g with j := y.2.2 }, (r _).2 ?_, t2.symm, by rw [t1]; rfl, rfl⟩
    rw [← pub_pk on, el, append_cons]; exact walk_mono v
theorem view_wit {ch : List (Blk W × List (Mt W))} {Fm : Fam o P Hs} {Sg D D2 ik pkOf} (k : viewC o P Hs X ik pkOf (Fm.N 0).nfC (ch.map (·.1)) ⊆ D) (w : WitClean Fm Sg ch D D2) :
    TdV o P Hs X ik pkOf (ch.map (·.1)).length (rows (ch.map (·.1))) := let ⟨_, c, _, zb, H, _⟩ := w; tdV c H (rows_eq H zb) k
theorem viewC_tg {N ik pkOf} (t : ∀ k j, Tg (N k j)) : Tg (viewC o P Hs X ik pkOf N ch) := Tg_flat fun _ => Tg_pair (Tg_flat fun _ => t _ _)
end
variable {net : UInt64} {chid pk : W4} {Kp : List U → W4} {P : Par} {ad : Nat} {v : Nat → Dial} (k : DialOk P v) {ch : List (Blk W4 × List (Mt W4))}
local notation "oK" => opsQuadK net chid pk Kp
local notation "H0" => Dial.h (v 0) P
local notation "FF" => famQ net chid pk Kp ad k
/-- ON BYTES, for any ik and pkOf: the premise of exactV -/
theorem bytes_view {Ver Xs} (tr : Safe.AllTrue FF Ver Xs) {B} (hB : Tg B) {L} {Lb : LaneB W4} {Check xs} {s : St W4 (Win W4 × Ch W4) × Lb.S}
    (h : AcceptedN oK P H0 (FF).sch L Lb Check xs ch s) (X : FeePay W4) (ik : W4) (pkOf : Nat → W4) :
    let C := clear1 FF ch ++ (stmtC (o := oK) (FF).at' L ch ++ (B ++ viewC oK P H0 X ik pkOf ((FF).N 0).nfC (ch.map (·.1))))
    (NC (oK).H (zero oK) B → LaneRun oK P Lb (xs.map (·.2.1)) ch s.2 → Safe.Fresh ch) →
    (NC (oK).H (zero oK) (C ++ Xs.flatMap (cl1 ad FF)) → Safe.Knows oK (FF).at' L Check (xs.map (·.2.2)) ch (Ans oK Xs L)) →
    OrBreak Kp (fun c => lanesQuad pk c.1 c.2) (oK).H (zero oK) (clear2 FF ch) Xs (cl2 FF) (OrBreak ByteBridge.hash (b3in net chid) (oK).H (zero oK) C Xs (cl1 ad FF)
      (TdV oK P H0 X ik pkOf (ch.map (·.1)).length (rows (ch.map (·.1))))) := fun fr kn =>
  (bytesQuad k tr (Tg_app.2 ⟨hB, viewC_tg (N := ((FF).N 0).nfC) (scQuad (a := ad) k 0).nf⟩) h.split.1 fun nc =>
    ⟨fr (nc.mono fun _ m => mem_append_left _ (mem_append_right _ (mem_append_right _ (mem_append_left _ m)))) h.split.2,
      (kn nc).imp fun t y ⟨e, m, it⟩ => hasQuad k tr nc m (by cases e <;> exact it)⟩).imp (·.imp (view_wit
    fun _ u => mem_append_left _ (mem_append_right _ (mem_append_right _ (mem_append_right _ u)))))
end LedgerRules.ChainCircuits.FeePay
#print axioms LedgerRules.ChainCircuits.FeePay.topV
#print axioms LedgerRules.ChainCircuits.FeePay.bytes_view
