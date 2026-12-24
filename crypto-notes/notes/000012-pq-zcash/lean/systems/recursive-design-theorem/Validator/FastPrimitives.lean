import Statement.ValidatorShape
import RecursiveGate.FastCompression
/-! The read primitives, compiled through equal fast code. -/
set_option maxRecDepth 100000
set_option linter.deprecated false
namespace ReadStatement
open LedgerRules.ChainCircuits LedgerRules.ChainCircuits.ByteBridge
def toW (x : W) : W4 := ⟨x.a, x.b, x.c, x.d⟩
def ofW (x : W4) : W := ⟨x.a, x.b, x.c, x.d⟩
def realF : Cf := fun u => (RecursiveGate.cmp2 u.t u.lf (toW u.k) (toW u.p) (toW u.q)).map ofW ofW
def ar (s : S) : Array UInt32 := #[s.v0, s.v1, s.v2, s.v3, s.v4, s.v5, s.v6, s.v7, s.v8, s.v9, s.v10, s.v11, s.v12, s.v13, s.v14, s.v15]
theorem pk_bit (a b i) : (pk a b).toBitVec.getLsbD i = if i < 32 then a.toBitVec.getLsbD i else b.toBitVec.getLsbD (i - 32) := by
  show (a.toBitVec.setWidth 64 ||| b.toBitVec.setWidth 64 <<< 32).getLsbD i = _
  rw [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_setWidth]
  split; · simp [*]; omega
  rw [BitVec.getLsbD_of_ge a.toBitVec i (by omega)]; by_cases i < 64
  · simp [*]; omega
  · simp [*, BitVec.getLsbD_of_ge b.toBitVec (i - 32) (by omega)]
theorem pk_xor (a b c d) : pk (a ^^^ c) (b ^^^ d) = pk a b ^^^ pk c d := UInt64.toBitVec_inj.1 (BitVec.eq_of_getLsbD_eq fun i _ => by
  simp only [UInt64.toBitVec_xor, BitVec.getLsbD_xor, pk_bit, UInt32.toBitVec_xor]; split <;> rfl)
theorem pk_un (x) : pk (lo x) (hi x) = x := UInt64.toBitVec_inj.1 (BitVec.eq_of_getLsbD_eq fun i _ => by
  rw [pk_bit]; show (if _ then (x.toBitVec.setWidth 32).getLsbD i else ((x.toBitVec >>> 32).setWidth 32).getLsbD _) = _
  rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight]; split; simp [*]
  rw [decide_eq_true (by omega), show 32 + (i - 32) = i by omega]; rfl)
theorem mix_eq : (∀ s x y, mix (mix (ar s) 0 4 8 12 x 16 12) 0 4 8 12 y 8 7 = let g := gU s.v0 s.v4 s.v8 s.v12 x y; ar { s with v0 := g.1, v4 := g.2.1, v8 := g.2.2.1, v12 := g.2.2.2 }) ∧
    (∀ s x y, mix (mix (ar s) 1 5 9 13 x 16 12) 1 5 9 13 y 8 7 = let g := gU s.v1 s.v5 s.v9 s.v13 x y; ar { s with v1 := g.1, v5 := g.2.1, v9 := g.2.2.1, v13 := g.2.2.2 }) ∧
    (∀ s x y, mix (mix (ar s) 2 6 10 14 x 16 12) 2 6 10 14 y 8 7 = let g := gU s.v2 s.v6 s.v10 s.v14 x y; ar { s with v2 := g.1, v6 := g.2.1, v10 := g.2.2.1, v14 := g.2.2.2 }) ∧
    (∀ s x y, mix (mix (ar s) 3 7 11 15 x 16 12) 3 7 11 15 y 8 7 = let g := gU s.v3 s.v7 s.v11 s.v15 x y; ar { s with v3 := g.1, v7 := g.2.1, v11 := g.2.2.1, v15 := g.2.2.2 }) ∧
    (∀ s x y, mix (mix (ar s) 0 5 10 15 x 16 12) 0 5 10 15 y 8 7 = let g := gU s.v0 s.v5 s.v10 s.v15 x y; ar { s with v0 := g.1, v5 := g.2.1, v10 := g.2.2.1, v15 := g.2.2.2 }) ∧
    (∀ s x y, mix (mix (ar s) 1 6 11 12 x 16 12) 1 6 11 12 y 8 7 = let g := gU s.v1 s.v6 s.v11 s.v12 x y; ar { s with v1 := g.1, v6 := g.2.1, v11 := g.2.2.1, v12 := g.2.2.2 }) ∧
    (∀ s x y, mix (mix (ar s) 2 7 8 13 x 16 12) 2 7 8 13 y 8 7 = let g := gU s.v2 s.v7 s.v8 s.v13 x y; ar { s with v2 := g.1, v7 := g.2.1, v8 := g.2.2.1, v13 := g.2.2.2 }) ∧
    (∀ s x y, mix (mix (ar s) 3 4 9 14 x 16 12) 3 4 9 14 y 8 7 = let g := gU s.v3 s.v4 s.v9 s.v14 x y; ar { s with v3 := g.1, v4 := g.2.1, v9 := g.2.2.1, v14 := g.2.2.2 }) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> exact fun _ _ _ => by simp [mix, ar, gU, ror]
theorem rounds_eq (m s : Blk) : rounds m s = let v := rnds 7 (ByteBridge.un (toW s.1) (toW s.2)) (ByteBridge.un (toW m.1) (toW m.2))
    (⟨pk v.v0 v.v1, pk v.v2 v.v3, pk v.v4 v.v5, pk v.v6 v.v7⟩, ⟨pk v.v8 v.v9, pk v.v10 v.v11, pk v.v12 v.v13, pk v.v14 v.v15⟩) := by
  have r : ∀ (f : _ → _), (∀ s m, f (ar s, ar m) = (ar (rnd s m), ar (prm m))) → ∀ s m, ((7).repeat f (ar s, ar m)).1 = ar (rnds 7 s m) := fun f h s m => by simp only [Nat.repeat, h, rnds]
  unfold rounds; dsimp only
  rw [show un s = ar (ByteBridge.un (toW s.1) (toW s.2)) from rfl, show un m = ar (ByteBridge.un (toW m.1) (toW m.2)) from rfl, r _ fun s m => Prod.ext (by
    simp only [show List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] from rfl, List.foldl, Nat.reduceMod, Nat.reduceDiv, Nat.reduceAdd, Nat.reduceMul, mix_eq]; rfl) (by simp [ar, prm])]; rfl
@[csimp] theorem real_F : @real = @realF := by
  funext u; simp only [real, ReadStatement.cmp, rounds_eq, realF, RecursiveGate.cmp2, rnds, pk_xor, ByteBridge.un, pk_un]; rfl
def limbsF : Str → List U
  | a :: b :: c :: d :: e :: f :: g :: h :: r => .ofNat (val [a, b, c, d, e, f, g, h]) :: limbsF r
  | [] => []
  | s => [.ofNat (val s)]
@[csimp] theorem limbs_F : @limbs = @limbsF := by
  funext s; fun_induction limbsF s with
  | case1 a b c d e f g h r ih => rw [← ih, limbs, limbs, show ((a :: b :: c :: d :: e :: f :: g :: h :: r).length + 7) / 8 = (r.length + 7) / 8 + 1 by simp; omega, List.range_succ_eq_map, List.map_cons, List.map_map]; rfl
  | case2 => rfl
  | case3 s n m => rcases s with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, _ | ⟨f, _ | ⟨g, _ | ⟨h, r⟩⟩⟩⟩⟩⟩⟩⟩ <;> first | exact (n _ _ _ _ _ _ _ _ _ rfl).elim | exact (m rfl).elim | simp [limbs]
def b3F (g : Nat) (k : W) (s : Str) (e := 10) (t := 0) : W := (chunk real g e (.ofNat t) ((s.length - 1) / 64) s.length 1 k (limbs s)).2
@[csimp] theorem b3_F : @b3 = @b3F := rfl
def longF (b : ByteArray) : Nat → Nat → Nat → W
  | 0, t, r => b3 0 IV (b.extract (1024 * t) (1024 * t + 1024)).toList (2 + r) t
  | h + 1, t, r => if b.size ≤ 1024 * (t + 2 ^ h) then longF b h t r else
    (real ⟨0, .ofNat (64 + 2 ^ 32 * (4 + r)), IV, longF b h t 0, longF b h (t + 2 ^ h) 0⟩).1
@[csimp] theorem long_F : @long = @longF := by funext b h; induction h with | zero => rfl | succ h ih => funext t r; rw [long, longF, ih]
def keyF (fl : List ByteArray) : W := keyOf ((fl.map fun b => Task.spawn fun _ => if b.size ≤ 64 then b else ⟨(long b 54 0 8).bytes.toArray⟩).map (·.get))
@[csimp] theorem key_F : @keyOf = @keyF := by
  funext fl; unfold keyF keyOf
  have e : ∀ f g : ByteArray → Str, (∀ b, f b = g b) → fl.flatMap f = fl.flatMap g := fun _ _ h => congrArg (fl.flatMap ·) (funext h)
  rw [List.map_map, List.flatMap_map, e]; intro b; show _ = if (if _ then b else _ : ByteArray).size ≤ 64 then (if _ then b else _ : ByteArray).toList else _
  split; rfl
  erw [if_pos (show 32 ≤ 64 by decide)]; generalize long b 54 0 8 = x; simp [ByteArray.toList, ByteArray.toList.loop, W.bytes, W.l, List.range, List.range.loop, ByteArray.get!, ByteArray.size]
def chidF (c : Cfg) : W := b3 0 IV ([tag c 2 0, 0, num 0 c.lgE 25 32, num 2100000000000000].flatMap W.bytes)
@[csimp] theorem chid_F : @Cfg.chid = @chidF := rfl
def runF (c : Cfg) (m : Msg) : List Call × W := chunk real 0 10 0 ((m.2.length + 1) / 2) (64 + 32 * m.2.length) 1 IV ((tag c 0 m.1 :: c.chid :: m.2).flatMap W.l)
@[csimp] theorem run_F : @Msg.run = @runF := rfl
end ReadStatement
