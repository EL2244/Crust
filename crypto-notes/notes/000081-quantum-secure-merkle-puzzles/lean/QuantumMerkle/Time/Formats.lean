import QuantumMerkle.Time.Local
import QuantumMerkle.Time.Targets

/-!
# Writing queries and messages in bits

Pairs and arrays are written one part after another. Every other type is first turned into pairs and arrays.
-/

noncomputable section
namespace QuantumMerkle.Time
open Complexity Complexity.WordRAM Cryptography

/-! ## Positions and points -/

namespace Size
variable (p : Size)

abbrev Position : Type := p.setup.Position (depth p.ℓ)
abbrev Tuple : Type := p.setup.Tuple (depth p.ℓ)
abbrev Candidate : Type := p.setup.Candidate (depth p.ℓ)

/-- The positions are numbered from `0` to `k m - 1`. -/
def nthPosition : Fin (leaves p.ℓ * 2 ^ p.ℓ) ≃ p.Position := finProdFinEquiv.symm.trans (.prodCongr (.refl _) p.nthLabel)

/-- Two bits for the kind of a point, and its arguments. -/
abbrev PointFields : Type := F2 × F2 × Option p.Position × p.Position × p.Candidate

def fieldsOf : p.setup.Point → p.PointFields
  | .table i q => (0, 0, some i, q, fun _ => (0, 0))
  | .tag i C => (1, 0, i, (⟨0, Nat.two_pow_pos _⟩, 0), C)
  | .key i C => (1, 1, i, (⟨0, Nat.two_pow_pos _⟩, 0), C)

def pointWith : p.PointFields → p.setup.Point := fun (hash, key, i, q, C) =>
  if hash = 0 then .table (i.getD q) q else if key = 0 then .tag i C else .key i C

instance : Probe p.setup.Point := .comap p.fieldsOf

end Size

namespace Known
variable {Γ : Type} [Stored Γ] {p : Γ → Size} (hp : Known p) {β : Γ → Type} [∀ a, Probe (β a)]
  {i : ∀ a, Option (p a).Position} {C : ∀ a, (p a).Candidate}
include hp

theorem toArray {F : ∀ a, (p a).Position → β a} (hF : Accessible F) : Accessible fun a i => F a ((p a).nthPosition i) :=
  .lam (hp.k.quick.mulNat hp.m) (hF.weaken.app₂ (.pair (.scalar (Fast.var.finVal.divNat hp.weaken.m).finMk)
    (.scalar (quick_nthLabel (Fast.var.finVal.modNat hp.weaken.m).finMk))))

theorem ofArray {F : ∀ a, Fin (leaves (p a).ℓ * 2 ^ (p a).ℓ) → β a} (hF : Accessible F) :
    Accessible fun a q => F a ((p a).nthPosition.symm q) :=
  have index : Quick fun z : Σ a, (p a).Position => Scalar.toNat z.2.2 + 2 ^ (p z.1).ℓ * z.2.1 :=
    Fast.var.snd.toNat.addNat (hp.weaken.m.mulNat Fast.var.fst.finVal)
  hp.table hp.k.quick (hF.weaken.app (index.ofToNat fun _ => rfl))

theorem zeros : Accessible fun a => (0 : Entry (p a).ℓ) := .lam hp.entryBits.quick (.scalar (.const 0))

theorem tablePoint {i q : ∀ a, (p a).Position} (hi : Accessible i) (hq : Accessible q) :
    Accessible fun a => Setup.Point.table (i a) (q a) :=
  Accessible.same (x := fun a => (p a).fieldsOf (.table (i a) (q a))) <|
    .pair (.scalar (.const 0)) (.pair (.scalar (.const 0)) (hi.some.pair (hq.pair
      (.lam hp.k.quick (.pair (.scalar hp.weaken.zero) hp.weaken.zeros)))))

theorem tagPoint (hi : Accessible i) (hC : Accessible C) : Accessible fun a => Setup.Point.tag (i a) (C a) :=
  Accessible.same (x := fun a => (p a).fieldsOf (.tag (i a) (C a))) <|
    .pair (.scalar (.const 1)) (.pair (.scalar (.const 0))
      (hi.pair (.pair (.pair (.scalar (Fast.const 0).finMk) (.scalar hp.zero)) hC)))

theorem keyPoint (hi : Accessible i) (hC : Accessible C) : Accessible fun a => Setup.Point.key (i a) (C a) :=
  Accessible.same (x := fun a => (p a).fieldsOf (.key (i a) (C a))) <|
    .pair (.scalar (.const 1)) (.pair (.scalar (.const 1))
      (hi.pair (.pair (.pair (.scalar (Fast.const 0).finMk) (.scalar hp.zero)) hC)))

end Known

/-! ## Formats -/

/-- The elements of `α` are written in `n` bits and read back, by local functions. -/
structure Writable (α : Size → Type) [∀ p, Probe (α p)] (n : Size → ℕ) : Prop where
  quick : Quick n
  exists_format : ∃ F : ∀ p, Format (α p) (Str (n p)), Local (fun p => (F p).write) ∧ Local fun p => (F p).read

theorem Accessible.append {Γ : Type} [Stored Γ] {m n : Γ → ℕ} {s : ∀ a, Str (m a)} {s' : ∀ a, Str (n a)} (h : Accessible s)
    (h' : Accessible s') (hm : Quick m) (hn : Quick n) : Accessible fun a => Fin.append (s a) (s' a) := by
  refine .lam (hm.addNat hn) (.scalar (Fast.congr (f := fun z : Σ a, Fin (m a + n a) =>
    if lt : z.2.val < m z.1 then s z.1 ⟨z.2, lt⟩ else s' z.1 ⟨z.2 - m z.1, by omega⟩) ?_ ?_))
  · exact .dite (by fast) ((h.weaken.comp Fast.self.subtypeVal).app (by fast)).quick
      ((h'.weaken.comp Fast.self.subtypeVal).app (by fast)).quick
  · rintro ⟨a, i⟩
    induction i using Fin.addCases <;> simp

variable {α β : Size → Type} [∀ p, Probe (α p)] [∀ p, Probe (β p)] {m n : Size → ℕ}

theorem Local.append {f : ∀ p, α p → Str (m p)} {g : ∀ p, β p → Str (n p)} (hf : Local f) (hg : Local g) (hm : Quick m)
    (hn : Quick n) : Local fun p (x : α p × β p) => Fin.append (f p x.1) (g p x.2) :=
  ⟨fun hp hx => (hf.run hp hx.fst).append (hg.run hp hx.snd) (quick_comp hm hp.quick) (quick_comp hn hp.quick)⟩

namespace Writable

theorem str (hn : Quick n) : Writable (fun p => Str (n p)) n :=
  ⟨hn, fun _ => ⟨id, id, fun _ => rfl⟩, ⟨fun _ h => h⟩, ⟨fun _ h => h⟩⟩

/-- Write `x` as `f x`, if `g` gets it back. -/
theorem via (h : Writable β n) (f : ∀ p, α p → β p) (g : ∀ p, β p → α p) (back : ∀ p x, g p (f p x) = x) (hf : Local f)
    (hg : Local g) : Writable α n :=
  let ⟨F, write, read⟩ := h.exists_format
  ⟨h.quick, fun p => ⟨fun x => (F p).write (f p x), fun s => g p ((F p).read s), fun x => by rw [(F p).read_write, back]⟩,
    ⟨fun hp hx => write.run hp (hf.run hp hx)⟩, ⟨fun hp hs => hg.run hp (read.run hp hs)⟩⟩

theorem prod (h : Writable α m) (h' : Writable β n) : Writable (fun p => α p × β p) fun p => m p + n p := by
  obtain ⟨hm, F, write, read⟩ := h
  obtain ⟨hn, G, write', read'⟩ := h'
  refine ⟨hm.addNat hn, fun p => ⟨fun x => Fin.append ((F p).write x.1) ((G p).write x.2),
    fun s => ((F p).read fun i => s (i.castAdd _), (G p).read fun i => s (i.natAdd _)), by simp [Format.read_write]⟩,
    write.append write' hm hn, ⟨fun hp hs => ?_⟩⟩
  exact .pair (read.run hp (.lam (quick_comp hm hp.quick) (hs.weaken.app Fast.var.finVal.finMk)))
    (read'.run hp (.lam (quick_comp hn hp.quick)
      (hs.weaken.app ((quick_comp hm hp.quick).weaken.addNat Fast.var.finVal).finMk)))

theorem array (h : Writable α n) (hm : Quick m) : Writable (fun p => Fin (m p) → α p) fun p => m p * n p := by
  obtain ⟨hn, F, write, read⟩ := h
  refine ⟨hm.mulNat hn, fun p => ⟨fun x i => (F p).write (x i.divNat) i.modNat,
    fun s i => (F p).read fun j => s (Fin.mkDivMod i j), by simp [Format.read_write]⟩, ⟨fun hp hx => ?_⟩, ⟨fun hp hs => ?_⟩⟩
  all_goals replace hm := quick_comp hm hp.quick; replace hn := quick_comp hn hp.quick
  · exact .flatten hm hn (write.map hp hm hx)
  · exact read.map hp hm (.rows hm hn hs)

theorem bit : Writable (fun _ => F2) fun _ => 1 :=
  (str (.const 1)).via (fun _ c _ => c) (fun _ s => s 0) (fun _ _ => rfl) ⟨fun _ h => .lam (.const 1) h.weaken⟩
    ⟨fun _ h => h.app (.const 0)⟩

theorem option (h : Writable α n) : Writable (fun p => Option (α p)) fun p => 1 + n p := by
  classical
  obtain ⟨F, -, read⟩ := h.exists_format
  refine (bit.prod h).via (fun p o => (if o = none then 0 else 1, o.getD ((F p).read fun _ => 0)))
    (fun _ x => if x.1 = 0 then none else some x.2) (fun _ o => by cases o <;> simp) ⟨fun hp ho => ?_⟩
    ⟨fun _ hx => .ite (.eq hx.fst.quick (.const 0)) .none hx.snd.some⟩
  exact .pair (.scalar (.ite ho.eq_none (.const 0) (.const 1)))
    (ho.getD (read.run hp (.lam (quick_comp h.quick hp.quick) (.scalar (.const 0)))))

/-- An index is written in binary. -/
theorem fin (hm : Quick m) (pos : ∀ p, 0 < m p) : Writable (fun p => Fin (m p)) fun p => (m p).log2 + 1 := by
  have length := hm.log2.addNat (.const 1)
  refine (str length).via (fun _ i => bin _ i) (fun p s => ⟨num s % m p, Nat.mod_lt _ (pos p)⟩)
    (fun p i => Fin.ext (by simp only [num_bin (i.2.trans Nat.lt_log2_self), Nat.mod_eq_of_lt i.2])) ⟨fun hp hi => ?_⟩
    ⟨fun hp hs => ?_⟩
  · exact .lam (quick_comp length hp.quick) (.scalar (fast_binDigit hi.quick.finVal.weaken Fast.var.finVal))
  · replace hm := quick_comp hm hp.quick
    exact .scalar (.finMk (.modNat (quick_num ((quick_two_pow_log2 hm).mulNat (.const 2)) hs.entry.quick) hm))

theorem entry : Writable (fun p => Entry p.ℓ) fun p => entryBits p.ℓ := str Known.self.entryBits.quick

theorem label : Writable (fun p => p.setup.Label) fun p => p.ℓ :=
  (str Known.self.ℓ.quick).via (fun p => p.ofDigits.symm) (fun p => p.ofDigits) (by simp)
    ⟨fun hp hx => .ofArray hp.ℓ.quick (hp.digits hx.quick)⟩ ⟨fun hp hs => .scalar (hp.ofDigits (hp.ℓ.array hs.entry.quick))⟩

theorem table (h : Writable α n) : Writable (fun p => p.Position → α p) fun p => leaves p.ℓ * 2 ^ p.ℓ * n p :=
  (h.array (Known.self.k.quick.mulNat Known.self.m)).via (fun p F i => F (p.nthPosition i))
    (fun p F q => F (p.nthPosition.symm q)) (by simp) ⟨fun hp => hp.toArray⟩ ⟨fun hp => hp.ofArray⟩

theorem targets : Writable (fun p => Targets p.setup.Label (depth p.ℓ)) fun p => depth p.ℓ * (leaves p.ℓ * p.ℓ) :=
  ((label.array Known.self.k.quick).array Known.self.d.quick).via (fun _ => targetArray)
    (fun _ A => targetsBelow (lookUp A) _ 0) (fun _ => targetsBelow_targetArray) ⟨fun _ hs => hs.targetArray⟩
    ⟨fun hp hA => hp.targetsBelow (hp.weaken.weaken.lookUp hA.weaken.weaken (by fast) (by fast))⟩

/-- A puzzle has polylogarithmically many bits. -/
theorem puzzle : ∃ n, Writable (fun p => p.setup.Puzzle) n ∧ Few n :=
  ⟨_, targets.prod entry, (Known.self.d.mul (Known.self.k.mul Known.self.ℓ)).add Known.self.entryBits⟩

/-- So has a point of the oracle's domain. -/
theorem point : ∃ n, Writable (fun p => p.setup.Point) n ∧ Few n ∧ ∀ p, 0 < n p := by
  have hp := Known.self
  have position := (fin hp.k.quick fun _ => Nat.two_pow_pos _).prod label
  have short := ((Few.log2 hp.k.quick).add (.const 1)).add hp.ℓ
  have fields := bit.prod (bit.prod (position.option.prod (position.prod ((label.prod entry).array hp.k.quick))))
  refine ⟨_, fields.via Size.fieldsOf Size.pointWith (fun _ x => by cases x <;> rfl)
    ⟨fun _ hx => hx.same⟩ ⟨fun hp hx => ?_⟩,
    (Few.const 1).add ((Few.const 1).add (((Few.const 1).add short).add (short.add (hp.k.mul (hp.ℓ.add hp.entryBits))))),
    fun _ => by omega⟩
  have index := hx.snd.snd.fst
  have position := hx.snd.snd.snd.fst
  have candidate := hx.snd.snd.snd.snd
  exact .ite (.eq hx.fst.quick (.const 0)) (hp.tablePoint (index.getD position) position)
    (.ite (.eq hx.snd.fst.quick (.const 0)) (hp.tagPoint index candidate) (hp.keyPoint index candidate))

end Writable
end QuantumMerkle.Time
