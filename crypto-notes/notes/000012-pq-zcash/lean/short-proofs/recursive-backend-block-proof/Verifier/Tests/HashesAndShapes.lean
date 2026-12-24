import Verifier.Tests.Common
/-! The verifier's hashes on reference vectors, and its tests on two shipped shapes. -/
namespace TerminalVerifier.Tests
def blk : W64 := let b : ByteArray := ⟨(Array.range 128).map (·.toUInt8)⟩; let e := fun i => u64 b (8 * i)
  ⟨e 0, e 1, e 2, e 3, e 4, e 5, e 6, e 7, e 8, e 9, e 10, e 11, e 12, e 13, e 14, e 15⟩
-- BLAKE2b-512 of the bytes 0..127 with the personal string pq/terminal/G, from Python's hashlib
#guard (let o := g2 blk; hexB ([o.a0, o.a1, o.a2, o.a3, o.a4, o.a5, o.a6, o.a7].foldl p64 .empty)) =
  "3be8a866e4a5863a2608308c414728fc77447dc4fa182110ff088c24db192c83063fbca01557fb74b596e840a1eece4af508daffdf38ceec9df93190a717edb1"
-- BLAKE3 of the empty string and of "abc"
#guard hexB ((b3c iv3 .empty 0 0 11).extract 0 32) = "af1349b9f5f9a1a6a0404dea36dcc9499bcb25c9adc112b7cc9a93cae41f3262"
#guard hexB ((b3c iv3 "abc".toUTF8 0 3 11).extract 0 32) = "6437b3ac38465133ffb63b75273a8db548c558465d79db03fd359c6cd5bd9d85"
-- a cell of real is BLAKE2b of tag, chain value and data; output 1 opens the further coins
def zz0 : In := let b : ByteArray := ⟨(Array.range 128).map (·.toUInt8)⟩; ⟨tgNode 0 2 0 0 17 0, .rd b 8, .rd b 40⟩
#guard hexB (p64 (real zz0).d.bytes (real zz0).test) = "bddaaca76cc7e820ac4feef8e3db88669c0b1f139de1082995a9df0a910d709473be1dcaf757b07e"
#guard hexB (((real zz0).co.half 0).extract 0 8) = "57893418fd72c677"
/-- a last layer of the shape t over a system of that many calls -/
def st (t : String) (calls nf L kap : Nat) : Next × Ch := let p := parsePar t
  (⟨.empty, .replicate calls { bits := 0, ob := 0, tg := 0 }, nf, L, kap, #[], 0⟩, { img := .empty, list := .empty, table := .empty, ep := .empty, fmt := 0, par := p, ly := p.ly.size - 1 })
/-- the class test and the conditions that it leaves to the run -/
def rep (a : Next × Ch) (v : List Nat) := let p := a.2.par.ly[a.2.ly]!; let X := Ext.init (p.i "L") (p.i "D") (p.i "k" / p.i "k2")
  (clsB v a, parOk a.2.par, certOk a.2.par, decide (KeccakLayerWeights.Good p true a.1.jobs a.1.extra (KeccakLayerWeights.shape p a.1.jobs)),
    irrL (p.i "L") (p.i "t") (tapN (0 :: p.v "m0").toArray), X.ok, (GF.init (p.i "s")).ok)
/-- shapes/tower-fast-512.txt and shapes/cycle-three-layers.txt -/
def tower : String := "lam=132 V=12 R=24 nb=14214 nw=148 ai=4,10,13 ab=9,11,12,12 deg=258642 kc=1 lag=1 spg=0 room=512\nlayer mp=1 s=126 L=21 D=6 k=858 k2=13 eta=2 q=11 a=1201 t=930 m0=7,5,4 t0=338 sig0=2 lw0=118.0941 thrgam=140737488355328 thrpin=140737488355328 thrq=60618517218888 dep=8x4 iid=1 nodes=73 gx=44 ns=1 ra=18,7 jsid=0 zk=1 jc=3 js=3 jw=63 jra=12,11 jq=26 jnp=8 jd=1529 jD=6671 ja0=765590 jk=42700 jnodes=206 jgx=2 ja=3,3,3 jdep=9x7 thrjp=35184372088832 thrjf=35184372088832 thrjq=959383180452\nlayer sch=4,8,4,8 s=120 L=23 D=5 k=450 k2=15 eta=2 q=8 a=708 t=348 m0=8,7,4 sp=1 sig0=6 l0=114.4941 l2=114.1263 thrgam=31994531967617 thrpin=140737488355328 thrq=1297340296030 ua=2 up=2 m31=187 iid=1 dep=21x4 gx=4 maxpath=38656\n"
def cycle : String := "lam=132 V=12 R=24 nb=2020 nw=136 ai=22,22 ab=12,13,13 deg=29351 kc=1 lag=1 spg=0\nlayer mp=1 s=120 L=20 D=6 k=1574 k2=26 eta=2 q=13 a=2100 t=1482 m0=9,4,2 t0=527 sig0=2 lw0=118.0941 thrgam=140737488355328 thrpin=140737488355328 thrq=8666956741871 dep=8x2 iid=1 nodes=88 gx=1 zk=1 ns=1 dz=16 ra=60,2\nlayer mp=1 s=120 L=24 D=5 k=900 k2=20 eta=2 q=9 a=1311 t=565 m0=9 sp=1 sig0=6 l0=114.4941 l2=114.7786 thrgam=140737488355328 thrpin=140737488355328 thrq=2337806505961 dep=9x3 iid=1 nodes=73 gx=1 ht=1 ns=1 dz=16 sch=1,2,1,2,1,2,1,2,1,2,1,2,1,2,1,2 ua=8 up=8 fa=11,11 ra=11,11 pa=10,6,6,6/10,6,6,6 tail=3 m31=47\nlayer sch=4,8,4,8 s=116 L=24 D=5 k=240 k2=12 eta=2 q=7 a=395 t=221 m0=8,6,2 sp=1 sig0=6 l0=114.4941 l2=114.8458 thrgam=140737488355328 thrpin=140737488355328 thrq=850103371588 ua=1 up=1 m31=0 iid=1 dep=22x4 gx=3 maxpath=34547 gst=1 jb=4 gw=20 gv=10\n"
#guard rep (st tower 534 22 21 126) shapeT = (true, true, true, true, true, true, true)
#guard rep (st cycle 203 18 24 120) shapeR = (true, true, true, true, true, true, true)
#guard !clsB shapeR (st tower 534 22 21 126) && !clsB shapeT (st cycle 203 18 24 120)
end TerminalVerifier.Tests
