import NextBlock.Code.HostParts
import NextBlock.Proofs.LedgerInterface
import NextBlock.Proofs.ListSites
import NextBlock.Proofs.FailedNonces
import NextBlock.Proofs.SealsAnyList
/-! What groups and presses give (pay_sure proves PayS). -/
namespace ByteValidator
/-- V derives the items of the form on all logs above h, and they are held. -/
def HX.Done (c : Cfg) (b R : ℕ) (z : HX × List (List Str)) (h : Log) : Prop := let fl := z.1.fl; let n := z.1.d.O.C; let l := (List.range n).map (HX.st z)
  (∀ g < n, (z.1.u g).1.length = 420 ∧ (z.1.u g).1 = (z.1.u (8 * (g / 8))).1 ∧ (HX.as z g).length = if g < R then 180 else 0) ∧ ∃ ac : ℕ → Str,
    (∀ g < n, HeldAs fl (HX.it z ac g) (HX.held z g) ∧ if g < R then ∀ k, h.Le k → acOf k fl.aty (HX.st z g) = some (ac g) else ac g = []) ∧ ∀ k, h.Le k →
      (∃ os w, octets k l = some os ∧ os.mapM (itemsOf c fl k b) = some w ∧ w.length = (n + 7) / 8 ∧ w.flatMap (·.2) = (List.range n).map (HX.it z ac)) ∧
      ∃ ap, (l.filter fun x => x.g < x.R).mapM (apx k fl.aty) = some ap
def PayS : Prop := ∀ c (nf : Nets Lib) b (d : Deal) (k : List (Wd 32 × Wd 32)) L g ms, let fl := nf.kit b; let s := (d.x 0).step; let R := d.O.R c d.ch; let A := fl.x.ap
  b < 2 ^ 16 → fl.fixedCan → (s ≤ fl.x.two.toNat ∧ (fl.on s).Full ∧ (fl.at s).tb.full A.hm ∧ (fl.at s).tb.blind) → (0 < k.length ∧ k.length ≤ R ∧ R ≤ min d.O.C 16 ∧ d.O.C ≤ 512) →
  (∀ j < d.O.C, d.Has c nf A.hm b (k.map (·.1)) j) → ((hostAt c fl k.length d).bind fun x => (x.2.zip k).foldr
    (fun (q, z, tn) e l => press A.dev 0 A.hm z tn (vk z) L q fun y => e (l ++ [y])) (fun l => .done (x.1, l)) []).Sure Dry
      (fun z h _ => z.1.fl = fl ∧ z.1.d = d ∧ HX.Done c b R z h) (2 ^ 45) g ms
/-- The closer, on held items. -/
def ShutS : Prop := ∀ (fl : Files Lib) (its : Array Item) (ix : List ℕ) (hd : Item → Held) rs g, fl.coversBoth → fl.aty.length = 32 → ix.length ≤ 512 → (List.flatten rs).length < 2 ^ 32 →
  (∀ j ∈ ix, its[j]!.st.recs = rs ∧ HeldAs fl its[j]! (hd its[j]!)) → (shutP fl its (fun i => (hd i).lay fl i) ix).Ends
    (fun s h => DeadP h ∨ s.length ≤ 172000 ∧ ∃ z, sealV theM fl h its (ix, s) = .ok z) (2 ^ 45) g
end ByteValidator
