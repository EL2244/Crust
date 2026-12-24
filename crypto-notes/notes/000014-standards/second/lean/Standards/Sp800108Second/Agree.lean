import Standards.Sp800108.Lemmas
import Standards.Sp800108Second.Lemmas

/-!
The two texts of SP 800-108 agree. The first takes the limits of a PRF as preconditions, any string as `[L]_2` and
any one-to-one function as the order of a counter's bits. The second is therefore compared with it through translations.
-/
namespace Standards.Sp800108Second
set_option exponentiation.threshold 2040

/-! ## Translations -/

abbrev Counter.first (r : Counter) : Sp800108.Counter :=
  ⟨r.length, r.range, fun x => .ofFn fun j => x[r.weight j], fun x y e => BitVec.eq_of_getElem_eq fun k hk => by
    obtain ⟨j, hj⟩ := r.onto ⟨k, hk⟩
    simpa [hj] using congrArg (·[j]) e⟩

def Field.first : Field → Sp800108.Field
  | chain => .value | counter => .counter | label => .Label | separator => .separator | context => .Context
  | length => .L₂

def Format.first (f : Format) : Sp800108.Order where
  fields := f.order.map Field.first
  once := ⟨List.pairwise_map.2 (f.valid.1.imp fun {a b} => by cases a <;> cases b <;> simp [Field.first]),
    List.mem_map_of_mem f.valid.2.1, List.mem_map_of_mem f.valid.2.2⟩

def Format.fixed (f : Format) (Label Context : Bits) (L : Nat) : Sp800108.Fixed := ⟨Label, Context, f.L₂.digits L⟩

def Variant.first : Variant → Sp800108.Variant
  | KMAC128 => .KMAC128 | KMAC256 => .KMAC256

/-- `G` is `PRF(K_IN, ·)` wherever the first text defines it. -/
def Extends (F : Sp800108.Family) (K_IN : F.S) (G : Bits → Option (Vector Bool F.h)) : Prop :=
  ∀ x h, G x = some (F.PRF K_IN x h)

/-- The template and the fields give the same input data. -/
def Fills (t : Template) (o : Sp800108.Order) (D : Sp800108.Fixed) : Prop := ∀ v c, t.fill v c = o.input v c D

namespace Agree

theorem hmac {B L : Nat} (H sizes K) : Extends (Sp800108.HMAC (B := B) (L := L) bitsMsb (@H) sizes) K (PRF.hmac (@H) K) :=
  fun _ h => dif_yes ⟨⟨sizes.2.1, K.2⟩, h, sizes.2.2⟩ ..

theorem hmac_none {B L : Nat} (H : Fips198.HashFunction B L) (K x : Bits) (h : ¬x.length < 2 ^ B - 8 * B) :
    PRF.hmac (@H) K x = none := dif_no (fun d => h d.2.1) ..

theorem cmac {w b : Nat} [Sp80038b.BlockSize b] (CIPH max K) :
    Extends (Sp800108.CMAC (w := w) (b := b) CIPH max) K (PRF.cmac CIPH K) := fun x _ => by
  have : first w K.toList (by simp) = K := by ext; simp
  simp [PRF.cmac, this]

theorem digits (r : Counter) (i : Nat) : r.digits i = r.first.binary i := by
  ext j hj
  simp [Binary.digits, Sp800108.Counter.binary, ← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_ofNat]

theorem bigEndian (r h) : Counter.first ⟨.bigEndian r, h⟩ = {r := r, range := h} := by
  unfold Counter.first; congr 1; funext x
  ext j hj
  refine .trans ?_ (getElem_bitsMsb (n := r) x j hj).symm
  simp [Binary.bigEndian, Nat.sub_sub, Nat.add_comm]; rfl

theorem optional (r : Option Counter) (i : Nat) :
    optional r i = (Sp800108.optional (r.map Counter.first) i).toList := by
  cases r with
  | none => rfl
  | some r => exact congrArg Vector.toList (digits r i)

theorem printed (e : Binary) : Format.first {L₂ := e} = Sp800108.printed := rfl

/-- A template exists unless `L` is to be encoded and does not fit. -/
theorem template (f : Format) (Label Context L) (fits : .length ∈ f.order → L < 2 ^ f.L₂.length) :
    ∃ t, f.template Label Context L = .ok t ∧ Fills t f.first (f.fixed Label Context L) := by
  simp only [Format.template, Fills, Template.fill, Sp800108.Order.input, Format.first]
  generalize f.order = l at fits
  induction l with
  | nil => exact ⟨[], rfl, fun _ _ => rfl⟩
  | cons a l ih =>
    obtain ⟨t, e, ht⟩ := ih fun m => fits (List.mem_cons_of_mem _ m)
    cases a <;> simp only [List.mapM_cons, e, List.mem_cons, true_or, forall_const] at fits ⊢ <;>
      try simp only [fits, ↓reduceIte]
    all_goals exact ⟨_ :: t, rfl, fun v c => by simp [ht, Field.first, Sp800108.Field.data, Format.fixed]⟩

theorem derive {h L most : Nat} [NeZero h] {K : Sequence h} {B} (e : K.Has (ceilDiv L h) B) {X : Option (Vector Bool L)}
    (hX : X.map (·.toList) = if L ≤ most * h then some ((concat B (ceilDiv L h)).take L) else none) :
    (derive L most K).toOption = X := by
  obtain ⟨v, e, hv⟩ := Option.map_eq_some_iff.1 (leftmost_of_has e)
  simp only [← Sp800108.ceilDiv_le_iff (m := L), ← hv] at hX
  unfold Sp800108Second.derive
  split <;> split at hX <;> try omega
  · exact (Option.map_eq_none_iff.1 hX).symm
  · obtain ⟨w, rfl, hw⟩ := Option.map_eq_some_iff.1 hX
    rw [e, Vector.toList_inj.1 hw]; rfl

variable {F : Sp800108.Family} {K_IN : F.S} {G} (ext : Extends F K_IN G) {t o D} (fills : Fills t o D) (L : Nat)
include ext

section
include fills

theorem counterMode (r : Counter) (h) :
    (counterMode G t r L).toOption = Sp800108.CounterMode.KDF F o r.first K_IN D L h :=
  derive (B := fun i => F.PRF K_IN (o.input [] (r.first.binary i) D))
    (fun i _ _ => by rw [fills, digits, ext]; rfl) (Sp800108.CounterMode.KDF_eq ..)

theorem feedbackMode (r : Option Counter) (IV h) :
    (feedbackMode G t r IV L).toOption = Sp800108.FeedbackMode.KDF F o (r.map Counter.first) K_IN D IV L h := by
  let B : Nat → Bits
    | 0 => IV
    | i + 1 => if c : i < ceilDiv L F.h then Sp800108.FeedbackMode.K F o K_IN D _ IV (i + 1) ⟨h.1, by omega⟩ else []
  have (i) (hi : i ≤ ceilDiv L F.h) (h) : B i = Sp800108.FeedbackMode.K F o K_IN D (r.map Counter.first) IV i h := by
    cases i with
    | zero => rfl
    | succ i => exact dif_yes hi ..
  refine derive (B := B) ((orbit_has _ _ B).2 fun i pos hi => ?_) ((Sp800108.FeedbackMode.KDF_eq ..).trans ?_)
  · obtain ⟨i, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
    have length := (Sp800108.FeedbackMode.for F o (r.map Counter.first) K_IN D IV i (by omega)).1.2
    rw [this _ hi (by omega), Nat.add_sub_cancel, this i (by omega) (by omega), fills, optional,
      ext _ (by simp [Sp800108.FeedbackMode.K, length]; split <;> omega)]; rfl
  · rw [concat, ← Sp800108.flatMap_finRange]
    simp only [B, Fin.is_lt, ↓reduceDIte]

theorem doublePipelineMode (r : Option Counter) (h) :
    (doublePipelineMode G t r L).toOption = Sp800108.DoublePipelineMode.KDF F o (r.map Counter.first) K_IN D L h := by
  refine derive (B := fun i => Sp800108.DoublePipelineMode.K F o K_IN D _ h (i - 1)) (fun i pos hi => ?_)
    (Sp800108.DoublePipelineMode.KDF_eq ..)
  have A := (orbit_has (fun _ => G) _ fun i => Sp800108.DoublePipelineMode.A F o K_IN D _ h i).2 (fun i pos _ => by
    obtain ⟨i, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
    rw [ext _ (Sp800108.DoublePipelineMode.A ..).2]; rfl) i pos hi
  obtain ⟨v, e, hv⟩ := Option.map_eq_some_iff.1 A
  obtain ⟨i, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
  simp only [Template.fixed, fills [] [], show orbit (fun _ => G) (o.input [] [] D) _ pos = some v from e,
    Option.bind_some, hv]
  rw [fills, optional, ext]; rfl

theorem feedbackMode.guarded (r : Counter) (h) :
    (feedbackMode.guarded G t r L).toOption = Sp800108.FeedbackMode.guarded F o r.first K_IN D L h := by
  rw [Sp800108Second.feedbackMode.guarded, Template.fixed, fills, ext (o.input [] [] D) (show (o.fixed D).length < _ by omega)]
  exact feedbackMode ext fills L (some r) ..

theorem doublePipelineMode.guarded (r : Counter) (h) :
    (doublePipelineMode.guarded G t r L).toOption = Sp800108.DoublePipelineMode.KDF F o (some r.first) K_IN D L h :=
  doublePipelineMode ext fills L (some r) h

end

theorem counterMode.guarded (fills : Fills t Sp800108.printed D) (r : Counter) (h) :
    (counterMode.guarded G t r L).toOption = Sp800108.CounterMode.guarded F r.first K_IN D L h := by
  rw [Sp800108Second.counterMode.guarded, Template.fixed, fills,
    ext (Sp800108.printed.input [] [] D) (show (Sp800108.printed.fixed D).length < _ by omega)]
  refine counterMode ext (fun v c => ?_) ..
  have := fills v c
  simp only [Template.fill, Sp800108.input_printed] at this
  simp [Template.fill, this, Sp800108.input_printed, Sp800108.fixed_printed]

omit ext

theorem KMAC (v : Variant) (K X L S h) :
    v.KMAC K X L S = some (turn (v.first.KMAC (turn' K) (turn' X) L (turn' S) h)) := by
  cases v <;> exact dif_yes h ..

/-- The first text has its strings in the order of SP 800-185. -/
theorem kmacKDF (v : Variant) (K_IN Context L Label h) : (kmacKDF v K_IN Context L Label).toOption =
    (Sp800108.KMAC.KDF v.first (turn' K_IN) (turn' Context) L (turn' Label) h).map turn := by
  unfold Sp800108Second.kmacKDF Sp800108.KMAC.KDF
  split
  · rfl
  · rw [KMAC v _ _ _ _ ⟨h.1, by omega, h.2⟩]; rfl

end Agree
end Standards.Sp800108Second
