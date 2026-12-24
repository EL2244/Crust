import Join.SealGroupApproval
/-! What the join takes from the ledger side. -/
open Classical
namespace PayingToy
open TapeTheorems LoggedLedger LoggedLedger.Frame WitnessLedger WitnessLedger.Par WitnessLedger.Real
variable {L : Type} [Field L] (V : Side L)
/-- A mint in block 0, 100 empty blocks, one form of two actions in block 101. -/
structure Led where
  δ : ℕ
  mint : List (Wd 64 × Wd 12 × ℕ)
  f : V.par.Form
  x : V.par.Stmt
  w : V.par.Wit
  q : Ports (Wd 64)
  (k z : Wd 32)
  lg : Log V.par
  (claims named : List V.par.Opening)
  two : f.sd.n = 2
  xf : x.f = {f with parts := []}
  rel : Rel x 0 q (V.par.Lk k (V.Fk z)) w
  rng : w.Rng f
  tie : Tie f 0 q
  logok : ∀ y ∈ lg, y.2.Ok
  trail : ∀ e0 e1 e : List V.par.Stmt → Bool, e0 [] = true → e1 [] = true →
    let t := trail δ (.apply [] mint e0 :: List.replicate 100 (.apply [] [] e1) ++ [.apply [f] [] e])
    (t.1.len, t.2) = if e [x] = true then (102, [(⟨101, f⟩, x)], minted 0 mint) else (101, [], minted 0 mint)
  wide0 : NoColl (fun c => V.par.cut (V.par.h c)) (V.fm.only (View.all ⟨101, [], minted 0 mint, lg, claims ++ named, []⟩ []))
  short0 : NoColl (fun c => V.par.bits (V.par.h c)) (V.fm.only (View.short ⟨101, [], minted 0 mint, lg, claims ++ named, []⟩))
  wide1 : NoColl (fun c => V.par.cut (V.par.h c)) (V.fm.only (View.all ⟨102, [(⟨101, f⟩, fun _ => q)], minted 0 mint, lg, claims ++ named, []⟩
    [fun _ => (0, w)]))
  short1 : NoColl (fun c => V.par.bits (V.par.h c)) (V.fm.only (View.short ⟨102, [(⟨101, f⟩, fun _ => q)], minted 0 mint, lg, claims ++ named, []⟩))
variable {V}
/-- The chain is a real payment: a counting run; the mint is spent by a real input with a seat and an approval; the claims are live and sum to the pool. -/
structure Led.Real (D : Led V) : Prop where
  tr : Tr [(⟨101, D.f⟩ : V.par.Mined)]
  rng : View.Rng V.fm ⟨102, [(⟨101, D.f⟩, fun _ => D.q)], minted 0 D.mint, D.lg, D.claims ++ D.named, []⟩
  spent : ∃ j < 2, (D.w.ins j).real = true ∧ 0 < (D.w.ins j).v ∧ (minted (P := V.par) 0 D.mint).map (·.cm) = [(D.w.op j).cm] ∧ Shows D.f j (D.w.op j)
  seat : D.w.seat.on = true ∧ 0 < D.f.sd.R ∧ 0 < D.f.fee
  outs : D.claims.map (·.cm) = D.f.cms ∧ D.claims.Nodup ∧ ∀ o ∈ D.claims, 0 < o.v ∧ Live 102 [⟨101, D.f⟩] (minted 0 D.mint) o
  pool : pool [(⟨101, D.f⟩ : V.par.Mined)] (minted 0 D.mint) = ((D.claims.map (·.v)).sum : ℕ)
end PayingToy
