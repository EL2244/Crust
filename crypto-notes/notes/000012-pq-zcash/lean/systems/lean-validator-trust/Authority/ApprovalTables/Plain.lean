import Authority.ApprovalTables.Validator
/-! Files as a list of byte arrays, six items a branch. -/
namespace ByteValidator
/-- m = pid 31 | steps 1 | hm 144 | bd 32 | ty 64 | aty 32 | fd 32 | digest of ap 32 | K 2, 2 | 38 rules of 8 | digests of heads | entries. -/
def Br0.of (m t a b c d : ByteArray) : Br0 := let s := toS m; let n := val (sl s 31 1)
  ⟨⟨⟨t, [(a, b), (c, d)].take n, sl s 676 (512 * n), sl s 336 32, s.drop (676 + 512 * n)⟩, s.take 31, sl s 32 144, sl s 176 32, sl s 208 64, sl s 272 32⟩,
    sl s 304 32, ([368, 370].take n).map (val <| sl s · 2), (List.range 38).map fun i => val (sl s (372 + 8 * i) 8)⟩
def Br0.all : List ByteArray → List Br0
  | m :: t :: a :: b :: c :: d :: l => .of m t a b c d :: all l
  | _ => []
def Raws.of (l : List ByteArray) : Raws := let e := ByteArray.empty; let b := Br0.all l
  ⟨b.headD (.of e e e e e e), b.tail⟩
/-- W on files that f reads. -/
def Warden.via (W : Warden) {Y : Type} (f : Y → W.Files) : Warden := {W with
  Files := Y
  run := fun c x => W.run c (f x)
  keep := fun x => W.keep (f x)
  hm := fun x => W.hm (f x)
  ready := fun c x => W.ready c (f x)
  pay := fun c x => W.pay c (f x)}
def plainZ (Y : Payer) : Warden := (mkZ Y).via Raws.of
end ByteValidator
