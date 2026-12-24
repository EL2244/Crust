import PaymentGames.IdealLedger
/-! The channel box: keys, address, records, readers.
    Multi-word outputs of one call on bytes are one tag each here; a word's role fixes its length. -/
namespace Pay.ChannelBox
variable {W : Type} [Box W]

structure Cfg where
  ver  : Nat := 1
/-- the names of the fields are labels for the reader; only the words are hashed -/
def Cfg.h (_ : Cfg) (t : String) (fs : List (String × W)) : W :=
  H ("ch." ++ t) (fs.map (·.2))
def Cfg.par (c : Cfg) : W := num c.ver
def par0 : W := num 0

structure Keys (W : Type) where
  (au nk ik ovk ck vr : W)
def askOf (seed path : W) : W := H "ch.ask" [seed, path]
def vrOf (seed path : W) : W := H "ch.vr" [seed, path]
def keyK (k : W) (r : Nat) (j : W) : W := H "key" [k, num r, j]
def keys (au vr : W) : Keys W := let pr := keyK vr 0 (num 0); ⟨au, H "ch.nk" [pr], H "ch.ik" [pr], H "ch.ovk" [pr], H "ch.ck" [pr], vr⟩
def keysOf (seed path : W) : Keys W := keys (vk (askOf seed path)) (vrOf seed path)
structure Ivk (W : Type) where
  (au nh ik : W)
def Keys.ivk (k : Keys W) : Ivk W := ⟨k.au, H "nk" [k.nk], k.ik⟩
def pkOf (au bl nh : W) : W := H "pk" [handle au bl, nh]

/-- aux: a function of ik and j; key: the KEM key -/
structure Full (W : Type) where
  (pk aux key : W)
structure Short (W : Type) where
  (pk hr : W)
  deriving BEq
def Full.toW (a : Full W) : W := tup [a.pk, a.aux, a.key]
def Full.of? (w : W) : Option (Full W) := do
  let [pk, aux, e] ← tup? w | none
  pure ⟨pk, aux, e⟩
def Short.toW (a : Short W) : W := tup [a.pk, a.hr]
def Short.of? (w : W) : Option (Short W) := do
  let [pk, hr] ← tup? w | none
  pure ⟨pk, hr⟩
variable (c : Cfg)
def bl (i : Ivk W) (j : W) : W := c.h "bl" [("ik", i.ik), ("par", c.par), ("j", j)]
def dk (i : Ivk W) (j : W) : W := c.h "kd" [("ik", i.ik), ("par", c.par), ("j", j)]
def issue (i : Ivk W) (j aux : W) : Full W := ⟨pkOf i.au (bl c i j) i.nh, aux, ek (dk c i j)⟩
def bd (a : Full W) : W := c.h "bd" [("par", c.par), ("aux", a.aux), ("ek", a.key)]
def short (a : Full W) : Short W := ⟨a.pk, bd c a⟩
def fp (s : Short W) : W := c.h "h" [("par", c.par), ("pk", s.pk), ("hr", s.hr)]

def kap (ovk f : W) : W := c.h "ka" [("ovk", ovk), ("fp", f)]
def chan (f ka : W) : W := c.h "K" [("fp", f), ("kap", ka)]
def chanOf (ovk : W) (s : Short W) : W := chan c (fp c s) (kap c ovk (fp c s))
def tk (K : W) : W := c.h "t" [("K", K)]
def nkey (K pad : W) : W := c.h "n" [("K", K), ("pad", pad)]
def rcm (k f w text : W) : W := c.h "o" [("k", k), ("fp", f), ("word", w), ("text", H "ch.tx" [text])]
def eKey (k cm : W) (t : String) : W := H ("ch.e" ++ t) [c.h "e" [("k", k), ("cm", cm)]]

/-- three words of a long entry: channel secret and compact address, both masked, and the ciphertext -/
structure Rec (W : Type) where
  (u o y : W)
def oKey (ovk cm : W) : W := c.h "ou" [("ovk", ovk), ("cm", cm)]
def uKey (cm k cs : W) : W :=
  c.h "u" [("cm", cm), ("mu", k), ("ct", cs)]
/-- the shared key of the KEM, and the three words -/
def wrap (ovk ka : W) (a : Full W) (cm : W) : Option (W × W × W × W) := do
  let k := a.key
  guard (isEk k)
  let s := short c a
  let m := c.h "m" [("ovk", ovk), ("fp", fp c s), ("cm", cm)]
  let cs : W := ct k m
  pure (ss k m, mask (uKey c cm (ss k m) cs) ka, mask (oKey c ovk cm) s.toW, cs)

def accKey (i : Ivk W) (j : W) (a : Full W) (r : Rec W) (cm : W) : W :=
  chan c (fp c (short c a)) (unmask (uKey c cm (decap (dk c i j) r.y) r.y) r.u)
def unout (ovk : W) (r : Rec W) (cm : W) : Option (Short W) := Short.of? (unmask (oKey c ovk cm) r.o)

/-! words; the first argument is the role -/
def wT (K : W) (x : List W) : W := H "ch.wT" (tk c K :: x)
def wI (ik : W) (x : List W) : W := H "ch.wI" (ik :: c.par :: x)
def wO (ck : W) (x : List W) : W := H "ch.wO" (ck :: par0 :: x)

end Pay.ChannelBox
