import EKEM.Background.Parameters
import EKEM.Hashing.Headers
import EKEM.Hashing.Oracle

/-! # A page of the oracle for each message

All that the scheme reads from the hash function about a pair `(id, K)` is its coins, its tag, and a shared key for each
digest. We call this the *page* of the pair. A random oracle is the same as a random oracle with an independent uniform
page written in for every pair. The rest of the proof speaks of pages and no longer of bytes. -/

noncomputable section
namespace EKEM
open Function

/-- An identifier and an encoded message. -/
abbrev Pair : Type := Chunk 256 × Chunk 528

def Pair.toList (p : Pair) : List Bool := p.1.toList ++ p.2.toList

@[simp] theorem Pair.length_toList (p : Pair) : p.toList.length = 784 := by simp [Pair.toList]

theorem Pair.toList_injective : Injective Pair.toList := fun p q h => by
  simpa only [Chunk.toList_inj, Prod.ext_iff] using List.append_inj h (by simp)

/-- The pair that a hash input contains. -/
def pairAt (x : List Bool) : Pair := (.of fun k => padded x (136 + k), .of fun k => padded x (392 + k))

theorem toList_pairAt (x : List Bool) : (pairAt x).toList = pairIn x := by
  rw [Pair.toList, pairAt, Chunk.toList_of, Chunk.toList_of]
  exact (slice_add (a := 136) (k := 256) (j := 528)).symm

/-- The integers that are sorted to obtain a half. -/
abbrev SortKeys : Type := Chunk (8 * 46 * n)

abbrev Coins : Type := SortKeys × SortKeys

/-- The first 206 bytes of a tag and the last 66. -/
abbrev Tag : Type := Chunk 1648 × Chunk 528

def Tag.toList (t : Tag) : List Bool := t.1.toList ++ t.2.toList

abbrev Page : Type := Coins × Tag × (Chunk 2176 → Chunk 512)

abbrev Page.coins (P : Page) : Coins := P.1
abbrev Page.tag (P : Page) : Tag := P.2.1
abbrev Page.key (P : Page) : Chunk 2176 → Chunk 512 := P.2.2

/-! ## Where the bits of a page are -/

inductive Slot
  | J (i : Fin (8 * 46 * n)) | I (i : Fin (8 * 46 * n))
  | head (i : Fin 1648) | tail (i : Fin 528)
  | key (digest : Chunk 2176) (i : Fin 512)

def Page.bits : Page ≃ (Slot → Bool) where
  toFun P
    | .J i => P.1.1 i | .I i => P.1.2 i | .head i => P.2.1.1 i | .tail i => P.2.1.2 i | .key d i => P.2.2 d i
  invFun v := ((v ∘ .J, v ∘ .I), (v ∘ .head, v ∘ .tail), fun d => v ∘ .key d)
  left_inv _ := rfl
  right_inv v := funext fun s => by cases s <;> rfl

instance : Finite Slot := by
  classical
  exact .of_injective (fun s => Page.bits.symm fun s' => s' = s) fun s s' h => by
    simpa using congrFun (Page.bits.symm.injective h) s

def Slot.position (p : Pair) : Slot → List Bool × ℕ
  | .J i => (header 3 (p.toList ++ binary 64 (i / (8 * 136))), i % (8 * 136))
  | .I i => (header 3 (p.toList ++ binary 64 ((8 * 46 * n + i) / (8 * 136))), (8 * 46 * n + i) % (8 * 136))
  | .head i => (header 12 p.toList, i)
  | .tail i => (header 12 p.toList, 1648 + i)
  | .key d i => (header 4 p.toList ++ d.toList, i)

theorem pairAt_header (j : ℕ) (p : Pair) (y z : List Bool) : pairAt (header j (p.toList ++ y) ++ z) = p :=
  Pair.toList_injective (by rw [toList_pairAt, pairIn_header, slice_append_left p.length_toList])

theorem Slot.pairAt_position (p : Pair) (s : Slot) : pairAt (s.position p).1 = p := by
  have long (j y) := pairAt_header j p y []
  have short (j z) := pairAt_header j p [] z
  have bare (j) := pairAt_header j p [] []
  simp only [List.append_nil] at long short bare
  cases s <;> simp only [position, long, short, bare]

theorem Slot.domain_position (p : Pair) (s : Slot) : domain (s.position p).1 ∈ [3, 12, 4] := by
  cases s <;> simp [position]

theorem Slot.position_injective : Injective fun q : Pair × Slot => q.2.position q.1 := by
  rintro ⟨p, s⟩ ⟨p', s'⟩ (h : s.position p = s'.position p')
  obtain rfl : p = p' := by rw [← s.pairAt_position p, h, pairAt_position]
  have counter {a b : ℕ} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64)
      (h : (header 3 (p.toList ++ binary 64 (a / (8 * 136))), a % (8 * 136)) =
        (header 3 (p.toList ++ binary 64 (b / (8 * 136))), b % (8 * 136))) : a = b := by
    have same := congrArg (fun q => slice (136 + 784) 64 (q.1 ++ [])) h
    simp only [slice_header (show 784 + 64 ≤ 888 by omega), slice_append_right p.length_toList,
      slice_all length_binary] at same
    have := binary_inj (by omega) (by omega) same
    have : a % (8 * 136) = b % (8 * 136) := congrArg Prod.snd h
    omega
  have hn := n_eq
  have kinds := congrArg (domain ·.1) h
  have outputs := congrArg Prod.snd h
  refine congrArg _ ?_
  cases s <;> cases s' <;> simp only [position, domain_header, domain_header_append] at kinds outputs <;> try omega
  case key.key => rw [Fin.ext outputs, Chunk.toList_inj.1 (List.append_cancel_left (congrArg Prod.fst h))]
  case head.head | tail.tail => exact congrArg _ (by omega)
  case J.J | I.I => exact congrArg _ (by have := counter (by omega) (by omega) h; omega)
  case J.I | I.J => have := counter (by omega) (by omega) h; omega

/-! ## The hash function with given pages -/

def withPages (base : Hash) (T : Pair → Page) : Hash :=
  base.patch (fun q : Pair × Slot => q.2.position q.1) fun q => Page.bits (T q.1) q.2

theorem ex_withPages (φ : Hash → ℝ) : (randomOracle maxQuery).ex φ =
    (randomOracle maxQuery).ex fun base => (unif (Pair → Page)).ex fun T => φ (withPages base T) := by
  rw [ex_patch Slot.position_injective]
  · exact Law.ex_congr _ fun base =>
      (ex_unif_equiv ((Equiv.piCongrRight fun _ => Page.bits).trans (Equiv.curry Pair Slot Bool).symm) _).symm
  · rintro ⟨p, s⟩
    have hn := n_eq
    cases s <;> simp only [Slot.position, List.length_append, length_header, Chunk.length_toList,
      maxQuery_def] <;> omega

variable (base : Hash) (T : Pair → Page) {x : List Bool}

theorem withPages_position (p : Pair) (s : Slot) :
    withPages base T (s.position p).1 (s.position p).2 = Page.bits (T p) s :=
  base.patch_apply Slot.position_injective _ (p, s)

theorem withPages_of_domain (h : domain x ∉ [3, 12, 4]) : withPages base T x = base x :=
  funext fun _ => base.patch_of_ne _ fun ⟨q, hq⟩ => h (by simpa only [hq] using q.2.domain_position q.1)

/-- A bit of the hash function is a bit of a page, or else it does not depend on the pages. -/
theorem withPages_cases (x : List Bool) (i : ℕ) :
    (∃ (p : Pair) (s : Slot), (s.position p).1 = x ∧ (s.position p).2 = i) ∨ ∀ T, withPages base T x i = base x i :=
  (em _).imp_right fun h _ => base.patch_of_ne _ fun ⟨q, hq⟩ => h ⟨q.1, q.2, Prod.ext_iff.1 hq⟩

/-- An input reads only the page of the pair that it contains. -/
theorem withPages_congr {T T' : Pair → Page} (h : T (pairAt x) = T' (pairAt x)) :
    withPages base T x = withPages base T' x := by
  funext i
  obtain ⟨p, s, rfl, rfl⟩ | outside := withPages_cases base x i
  · rw [Slot.pairAt_position] at h
    rw [withPages_position, withPages_position, h]
  · rw [outside, outside]

@[simp] theorem expand_withPages : expand (withPages base T) = expand base :=
  expand_congr fun _ h => withPages_of_domain base T (by simp [h])

@[simp] theorem keyId_withPages : keyId (withPages base T) = keyId base :=
  keyId_congr fun _ h => withPages_of_domain base T (by simp at h ⊢; omega)

@[simp] theorem digest_withPages : digest (withPages base T) = digest base :=
  digest_congr fun _ h => withPages_of_domain base T (by simp at h ⊢; omega)

@[simp] theorem keyGenWith_withPages : keyGenWith (withPages base T) = keyGenWith base := by
  funext seed g
  rw [keyGenWith, expand_withPages, keyGenWith]

end EKEM
